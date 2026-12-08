#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Regression controls for the POSIX awk lock parser. No network used.
# Usage: bash tests/workflows/check_lock_sync_test.sh
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# LOCK_SYNC_CENSUS=1 keeps going after a failure and counts them, so the same
# suite can be pointed (CHECK_LOCK_SYNC=<path>) at an older script to measure
# which fixtures fire on it. Unset, the first failure is fatal as before.
checker="${CHECK_LOCK_SYNC:-$repo/scripts/check-lock-sync.sh}"
census_fails=0
fail() {
  echo "FAIL: $*" >&2; cat "$work/out" >&2
  if [[ -n "${LOCK_SYNC_CENSUS:-}" ]]; then census_fails=$((census_fails + 1)); return 0; fi
  exit 1
}
command -v mawk >/dev/null || { echo 'FAIL: mawk is required for portability regression' >&2; exit 1; }
# The production script prefers gawk. Hide it so this catches the original
# Ubuntu/mawk interval-regex failure even when gawk is installed on the host.
mkdir -p "$work/bin" "$work/base"
for tool in bash mawk sort; do ln -s "$(command -v "$tool")" "$work/bin/$tool"; done
cat > "$work/base/ci.yml" <<'YML'
name: Test
on: pull_request
jobs:
  reusable:
    uses: Owner/Repo/.github/workflows/check.yml@v1
  local:
    runs-on: ubuntu-latest
    steps:
      - uses: ./local-action
      - uses: 'OWNER/REPO/subdir@v1' # same repository pin
YML
cat > "$work/base/actions.lock" <<'LOCK'
version: 'v0.0.3'
workflows:
    '.github/workflows/ci.yml':
        - 'owner/repo@v1'
dependencies:
    'owner/repo@v1':
        ref: 'v1'
        commit: 'sha1-1111111111111111111111111111111111111111'
        owner_id: 1
        repo_id: 2
LOCK
fresh() { rm -rf "$work/current"; cp -R "$work/base" "$work/current"; }
set_key() {
  local key_ref=$1 target line
  for target in "$work/current/ci.yml" "$work/current/actions.lock"; do
    while IFS= read -r line; do
      printf '%s\n' "${line//"@v1"/"@$key_ref"}"
    done < "$target" > "$work/key-file"
    mv "$work/key-file" "$target"
  done
}
sha_key() { set_key '1111111111111111111111111111111111111111'; }
expect() { # <exit> <diagnostic> <label>
  local want=$1 pattern=$2 label=$3 got=0
  BASH_ENV=/dev/null PATH="$work/bin" bash "$checker" "$work/current" > "$work/out" 2>&1 || got=$?
  [[ "$got" -eq "$want" ]] || { fail "$label: expected $want, got $got"; return 0; }
  if [[ "$want" -eq 0 ]]; then pattern='is in sync and transitively closed'; fi
  grep -qF -- "$pattern" "$work/out" || { fail "$label: missing diagnostic '$pattern'"; return 0; }
  echo "PASS: $label"
}

fresh
expect 0 'OK' 'mawk reads job and step uses, subpaths, comments, and owner/repo case'
fresh
sha_key
sed -i "s/ref: 'v1'/ref: '0123456789abcdef0123456789abcdef012345'/" "$work/current/actions.lock"
expect 0 'OK' 'a 38-character hexadecimal tag is not a full SHA'
fresh
sed -i "s/ref: 'v1'/ref: '0123456789abcdef0123456789abcdef01234567'/" "$work/current/actions.lock"
expect 1 'SELF-SHA REFS' 'mawk detects exactly 40 hexadecimal characters in dependency ref'
for ref in abcdef0123456789abcdef0123456789abcdef01 ABCDEF0123456789ABCDEF0123456789ABCDEF01 aBcDeF0123456789aBcDeF0123456789aBcDeF01; do
  [[ "${#ref}" -eq 40 ]]
  fresh
  sed -i "s/ref: 'v1'/ref: '$ref'/" "$work/current/actions.lock"
  expect 1 'SELF-SHA REFS' "mawk rejects self-SHA refs regardless of hexadecimal case: $ref"
done
fresh
sha_key
sed -i "s/ref: 'v1'/ref: '0123456789abcdef0123456789abcdef0123456789'/" "$work/current/actions.lock"
expect 0 'OK' 'a 42-character tag is not misclassified as a full SHA'
fresh
sed -i 's/@v1/@V1/g' "$work/current/ci.yml"
expect 1 'refs missing from the lockfile' 'refs remain case sensitive'
fresh
sed -i '/commit:/a\        uses:\n            - '\''other/action@v2'\''' "$work/current/actions.lock"
expect 1 'DANGLING EDGES' 'nested dependency edge must resolve to a record'
cat >> "$work/current/actions.lock" <<'LOCK'
    'other/action@v2':
        ref: 'v2'
        commit: 'sha1-2222222222222222222222222222222222222222'
        owner_id: 3
        repo_id: 4
LOCK
expect 0 'OK' 'a transitively closed lock is accepted'
fresh
sed -i 's/^dependencies:/unused:/' "$work/current/actions.lock"
expect 1 'DANGLING EDGES' 'workflow lock pin needs a top-level dependency record'
fresh
sed -i "s/        - 'owner\/repo@v1'/        - 'owner\/repo@v2'/" "$work/current/actions.lock"
expect 1 'stale lockfile entries' 'orphan pins fail in the reverse direction'
fresh
printf 'name: Inline\non: pull_request\njobs: {}\n' > "$work/current/empty.yaml"
expect 1 'UNLISTED WORKFLOWS' 'zero-uses yaml workflow still needs a lock key'
sed -i "/^dependencies:/i\    '.github/workflows/empty.yaml': []" "$work/current/actions.lock"
expect 0 'OK' 'empty-list onboarding covers zero-uses workflows'
fresh
sed -i 's#./local-action#$/local-action#' "$work/current/ci.yml"
expect 1 'invalid local-action rewrite' 'corrupt dollar-slash local action fails'
fresh
sed -i 's#Owner/Repo/.github/workflows/check.yml@v1#$/.github/workflows/check.yml#' "$work/current/ci.yml"
expect 0 'OK' 'job-level same-commit reusable workflow is local'
sed -i 's#check.yml$#check.yml@v1#' "$work/current/ci.yml"
expect 1 'invalid local-action rewrite' 'same-commit workflow cannot also select a ref'
fresh
sed -i 's#./local-action#$/.github/workflows/check.yml#' "$work/current/ci.yml"
expect 1 'invalid local-action rewrite' 'a workflow-shaped step is still a step'
fresh
sed -i "s/'v0.0.3'/'v0.0.2'/" "$work/current/actions.lock"
expect 1 'INVALID VERSION' 'old lock format is refused'
fresh
rm "$work/current/actions.lock"
expect 1 'no lockfile' 'missing lock is an explicit failure'

# Check the immediate length boundaries of the POSIX replacement for {40}.
for length in 39 41; do
  fresh
  sha_key
  printf -v ref '%*s' "$length" ''; ref=${ref// /a}
  sed -i "s/ref: 'v1'/ref: '$ref'/" "$work/current/actions.lock"
  expect 0 'OK' "a $length-character hexadecimal tag remains legal"
done
fresh
sha_key
sed -i "s/ref: 'v1'/ref: 'g123456789abcdef0123456789abcdef0123456789'/" "$work/current/actions.lock"
expect 0 'OK' 'a 40-character tag containing nonhexadecimal text is legal'
fresh
sed -i '/^version:/d' "$work/current/actions.lock"
expect 1 'INVALID VERSION (missing' 'a missing format version is an explicit failure'
fresh
sed -i "/^dependencies:/i\    '.github/workflows/deleted.yml': []" "$work/current/actions.lock"
expect 1 'workflow file that does not exist' 'a removed workflow cannot leave an orphan lock key'

# Coverage is per workflow, even when another workflow locks the same ref.
fresh
cp "$work/current/ci.yml" "$work/current/second.yaml"
sed -i "/^dependencies:/i\    '.github/workflows/second.yaml': []" "$work/current/actions.lock"
expect 1 'refs missing from the lockfile' 'another workflow pin cannot satisfy this workflow'
sed -i "/'\.github\/workflows\/second.yaml':/c\    '.github/workflows/second.yaml':\n        - 'owner/repo@v1'" "$work/current/actions.lock"
expect 0 'OK' 'both workflow keys can share one resolved dependency record'

fresh
cat >> "$work/current/actions.lock" <<'LOCK'
    'unused/action@v2':
        ref: 'v2'
        commit: 'sha1-2222222222222222222222222222222222222222'
        owner_id: 3
        repo_id: 4
LOCK
expect 0 'OK' 'an unreferenced leaf dependency is informational, not fatal'
sed -i "s/ref: 'v2'/ref: 'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'/" "$work/current/actions.lock"
expect 1 'SELF-SHA REFS' 'self-SHA refusal also covers unreferenced dependency records'

# A resolved commit does not make placeholder or malformed source-ref metadata
# valid. The K9 action preparation failure in Protoctist.jl used <sha-pinned>.
set_ref_scalar() {
  local scalar=$1 line
  while IFS= read -r line; do
    if [[ "$line" == '        ref:'* ]]; then
      printf '        ref: %s\n' "$scalar"
    else
      printf '%s\n' "$line"
    fi
  done < "$work/current/actions.lock" > "$work/new.lock"
  mv "$work/new.lock" "$work/current/actions.lock"
}
set_ref() { set_ref_scalar "'$1'"; }

for ref in main v1.2.3 release/2026.11; do
  fresh
  sha_key
  set_ref "$ref"
  expect 0 'OK' "named branch/tag ref remains legal: $ref"
done

for ref in '<sha-pinned>' '' 'release branch' 'release..next' 'release/.hidden' 'main.lock' 'main@{1}' 'main\next'; do
  fresh
  set_ref "$ref"
  expect 1 'INVALID NAMED REFS' "placeholder or malformed ref is refused: $ref"
done

fresh
sed -i '/^        ref:/d' "$work/current/actions.lock"
expect 1 'INVALID NAMED REFS' 'a dependency with no ref metadata is refused'
fresh
sed -i "s/ref: 'v1'/ref: 'v1/" "$work/current/actions.lock"
expect 1 'INVALID NAMED REFS' 'an unterminated quoted ref is refused'

fresh
sha_key
sed -i "s/ref: 'v1'/ref: \"main\"/" "$work/current/actions.lock"
expect 0 'OK' 'double-quoted named refs are accepted'
fresh
set_key main
sed -i "s/ref: 'v1'/ref: main/" "$work/current/actions.lock"
expect 0 'OK' 'plain named refs are accepted'

# Full SHA identities cover SHA-256 as well as SHA-1, but adjacent lengths
# and nonhexadecimal names must remain eligible branch/tag names.
for stem in abcdef01 ABCDEF01 aBcDeF01 01234567; do
  fresh
  printf -v ref '%s%s%s%s%s%s%s%s' "$stem" "$stem" "$stem" "$stem" "$stem" "$stem" "$stem" "$stem"
  [[ "${#ref}" -eq 64 ]]
  set_ref "$ref"
  expect 1 'SELF-SHA REFS' "64-hex source ref is refused: $stem"
done
for length in 63 65; do
  fresh
  sha_key
  printf -v ref '%*s' "$length" ''; ref=${ref// /a}
  set_ref "$ref"
  expect 0 'OK' "a $length-character hexadecimal tag remains legal"
done
fresh
sha_key
printf -v ref '%*s' 63 ''; ref="g${ref// /a}"
set_ref "$ref"
expect 0 'OK' 'a 64-character nonhexadecimal tag remains legal'

# The backend resolves short names under refs/tags/ or refs/heads/ itself.
for ref in refs/heads/main refs/tags/v1 refs/pull/18/head refs/; do
  fresh
  sha_key
  set_ref "$ref"
  expect 1 'INVALID NAMED REFS' "fully qualified ref is refused: $ref"
done
for ref in refs-main xrefs/heads/main Refs/heads/main; do
  fresh
  sha_key
  set_ref "$ref"
  expect 0 'OK' "a name without the exact refs/ prefix remains legal: $ref"
done
fresh
set_key refs/heads/main
set_ref refs/heads/main
expect 1 'INVALID NAMED REFS' 'matching key and value cannot legitimise a qualified ref'

# Mutable pin keys must agree exactly with metadata. A full SHA key records
# the short source name instead; this exception applies to both hash kinds.
fresh
set_ref v2
expect 1 'MISMATCHED REFS' 'mutable v1 key cannot record v2'
fresh
set_key Main
set_ref main
expect 1 'MISMATCHED REFS' 'metadata and mutable key refs are case sensitive'
fresh
set_key abcdef0123456789abcdef0123456789abcdef012
set_ref main
expect 1 'MISMATCHED REFS' 'an abbreviated SHA-like key receives no full-SHA exception'
for ref in main v1.2.3 release/2026.11; do
  fresh
  set_key "$ref"
  set_ref "$ref"
  expect 0 'OK' "matching mutable key and source ref pass: $ref"
done
fresh
sha_key
set_ref main
expect 0 'OK' 'a full SHA-1 key can record its short source branch'
fresh
printf -v key_ref '%*s' 64 ''; key_ref=${key_ref// /a}
set_key "$key_ref"
sed -i "s/sha1-1111111111111111111111111111111111111111/sha256-$key_ref/" "$work/current/actions.lock"
set_ref main
expect 0 'OK' 'a full SHA-256 key can record its short source branch'

# Type information matters: the spelling of a YAML scalar is not its value.
# Keep quoted literal names valid while refusing the corresponding non-string
# scalars, flow collections, and comment-only/null values.
for scalar in '' '#missing' '# missing' null Null NULL '~' true True TRUE false False FALSE 123 +123 -123 1.5 1e3 1E+3 1_000 0xFF 0o17 0b10 .inf .NaN '{}' '[]' '{name: main}'; do
  fresh
  sha_key
  set_ref_scalar "$scalar"
  expect 1 'INVALID REF SCALARS' "unquoted non-string/comment-only ref is refused: $scalar"
done
for ref in null true false 123 1e3 0xFF '{}'; do
  for quote in "'" '"'; do
    fresh
    sha_key
    set_ref_scalar "${quote}${ref}${quote}"
    expect 0 'OK' "quoted literal ref remains a string: ${quote}${ref}${quote}"
  done
done
for ref in main v1.2.3 release/2026.11 nullish TrueBranch TrUe 123release yes no on off; do
  fresh
  sha_key
  set_ref_scalar "$ref"
  expect 0 'OK' "plain string ref is not confused with a YAML scalar type: $ref"
done
for scalar in 'main # source branch' "'null' # literal branch name" '"true" # literal tag'; do
  fresh
  sha_key
  set_ref_scalar "$scalar"
  expect 0 'OK' "a trailing comment preserves a string ref: $scalar"
done
fresh
sha_key
set_ref 'release#1'
expect 0 'OK' 'a hash inside a quoted name is not a YAML comment'

# A closing quote must terminate the scalar, not merely match its last byte.
# Doubled single quotes remain valid YAML escaping inside a literal name.
for scalar in "'main'junk'" '"main"junk"'; do
  fresh
  sha_key
  set_ref_scalar "$scalar"
  expect 1 'INVALID NAMED REFS' "content after a quoted scalar is refused: $scalar"
done
for scalar in "'main''junk'" "\"main'junk\""; do
  fresh
  sha_key
  set_ref_scalar "$scalar"
  expect 0 'OK' "properly quoted literal name remains valid: $scalar"
done

# Case-folded lookup cannot lend one raw dependency record another's ref.
fresh
sha_key
sed -i "/^        ref:/d; s/^    'owner\/repo@/    'Owner\/Repo@/" "$work/current/actions.lock"
cat >> "$work/current/actions.lock" <<'LOCK'
    'owner/repo@1111111111111111111111111111111111111111':
        ref: 'main'
        commit: 'sha1-1111111111111111111111111111111111111111'
        owner_id: 1
        repo_id: 2
LOCK
expect 1 'Owner/Repo@1111111111111111111111111111111111111111 (ref: <missing ref>)' 'a later case variant cannot mask an earlier missing ref'
sed -i "/^    'Owner\/Repo@/a\        ref: 'main'" "$work/current/actions.lock"
expect 0 'OK' 'case variants pass when each raw dependency record has its own ref'
sed -i "/^    'owner\/repo@/,/^        repo_id:/ { /^        ref:/d; }" "$work/current/actions.lock"
expect 1 'owner/repo@1111111111111111111111111111111111111111 (ref: <missing ref>)' 'an earlier case variant cannot mask a later missing ref'

# Clause 5's one exception: the target of job-level reusable-workflow calls
# only may record its own SHA as ref: (GitHub runs it; see the script header).
# reusable_only drops the step that also uses OWNER/REPO as an action.
reusable_only() { sed -i "/- uses: 'OWNER\/REPO\/subdir@/d" "$work/current/ci.yml"; }
self_ref() { sed -i "s/ref: 'v1'/ref: '1111111111111111111111111111111111111111'/" "$work/current/actions.lock"; }
fresh
reusable_only
sha_key
self_ref
expect 0 'OK' 'a job-level reusable target may record its own SHA as ref'
fresh
sha_key
self_ref
expect 1 'SELF-SHA REFS' 'the exception does not cover a ref that a step also uses as an action'
fresh
reusable_only
sha_key
self_ref
cat >> "$work/current/actions.lock" <<'LOCK'
    'other/caller@v3':
        ref: 'v3'
        commit: 'sha1-3333333333333333333333333333333333333333'
        owner_id: 5
        repo_id: 6
        uses:
            - 'owner/repo@1111111111111111111111111111111111111111'
LOCK
expect 1 'SELF-SHA REFS' 'the exception does not cover a ref that another record names as a nested uses'
fresh
reusable_only
sha_key
sed -i "s#Owner/Repo/.github/workflows/check.yml@#Owner/Repo/.github/actions/check@#" "$work/current/ci.yml"
self_ref
expect 1 'SELF-SHA REFS' 'a path outside .github/workflows is not a reusable workflow'

# The exception needs the key itself pinned to the same full SHA as ref:.
fresh
reusable_only
self_ref
expect 1 'SELF-SHA REFS' 'a mutable key (@v1) with a SHA ref is not covered by the exception'
fresh
reusable_only
sha_key
sed -i "s/ref: 'v1'/ref: '2222222222222222222222222222222222222222'/" "$work/current/actions.lock"
expect 1 'SELF-SHA REFS' 'a SHA key whose ref names a different SHA is not covered'

# Job-level vs step position is read from the YAML, not inferred from the
# path: a step action may live in a directory named like a workflow file.
fresh
cat > "$work/current/ci.yml" <<'YML'
name: Test
on: pull_request
jobs:
  local:
    runs-on: ubuntu-latest
    steps:
      - uses: Owner/Repo/.github/workflows/tool.yml@v1
YML
sha_key
self_ref
expect 1 'SELF-SHA REFS' 'a step action with a workflow-shaped path is not a reusable call'
fresh
cat > "$work/current/ci.yml" <<'YML'
name: Test
on: pull_request
jobs:
  local:
    runs-on: ubuntu-latest
    steps:
      - name: build
        uses: Owner/Repo/.github/workflows/tool.yml@v1
  reusable:
    uses: Owner/Repo/.github/workflows/check.yml@v1
YML
sha_key
self_ref
expect 1 'SELF-SHA REFS' 'a non-first step key with a workflow-shaped path still counts as an action'
fresh
cat > "$work/current/ci.yml" <<'YML'
name: Test
on: pull_request
jobs:
  local:
    runs-on: ubuntu-latest
    steps:
      - run: echo build
  reusable:
    uses: Owner/Repo/.github/workflows/check.yml@v1
YML
sha_key
self_ref
expect 0 'OK' 'a job-level call after another job with steps is still a reusable call'

# --- source-fix regressions (job-level absence, flow forms, block scalars) ---
lockhdr() { printf "version: 'v0.0.3'\nworkflows:\n"; }
rec() { printf "    '%s':\n        ref: '%s'\n        commit: 'sha1-1111111111111111111111111111111111111111'\n        owner_id: 1\n        repo_id: 2\n" "$1" "$2"; }

# A job-level reusable target is a SHA pin outside the lock: absent is allowed.
fresh
cat > "$work/current/ci.yml" <<'YML'
name: Test
on: pull_request
jobs:
  reusable:
    uses: Owner/Repo/.github/workflows/check.yml@v1
YML
{ lockhdr; printf "    '.github/workflows/ci.yml': []\ndependencies:\n"; } > "$work/current/actions.lock"
expect 0 'OK' 'a job-level reusable ref absent from the lockfile is allowed'

# The same ref used as a step action must still be locked.
fresh
cat > "$work/current/ci.yml" <<'YML'
name: Test
on: pull_request
jobs:
  reusable:
    uses: Owner/Repo/.github/workflows/check.yml@v1
  local:
    runs-on: ubuntu-latest
    steps:
      - uses: Owner/Repo/subdir@v1
YML
{ lockhdr; printf "    '.github/workflows/ci.yml': []\ndependencies:\n"; } > "$work/current/actions.lock"
expect 1 'refs missing from the lockfile' 'a step action sharing a job-level ref is still required in the lock'

# A job-level LOCAL reusable workflow is not an external ref and not corrupt.
fresh
cat > "$work/current/ci.yml" <<'YML'
name: Test
on: pull_request
jobs:
  reusable:
    uses: ./.github/workflows/other.yml
YML
printf 'name: Other\non: workflow_call\njobs: {}\n' > "$work/current/other.yml"
{ lockhdr; printf "    '.github/workflows/ci.yml': []\n    '.github/workflows/other.yml': []\ndependencies:\n"; } > "$work/current/actions.lock"
expect 0 'OK' 'a job-level local reusable workflow is accepted'

# Flow-mapping step: `- {uses: o/r@v1}` is a real reference.
fresh
cat > "$work/current/ci.yml" <<'YML'
name: Test
on: pull_request
jobs:
  a:
    runs-on: ubuntu-latest
    steps:
      - {uses: Flow/Act@v1, name: x}
YML
{ lockhdr; printf "    '.github/workflows/ci.yml': []\ndependencies:\n"; } > "$work/current/actions.lock"
expect 1 'refs missing from the lockfile' 'a flow-mapping step uses: is checked against the lock'

# ... and is satisfied by a flow-list lock entry plus its dependency record.
{ lockhdr; printf "    '.github/workflows/ci.yml': ['flow/act@v1']\ndependencies:\n"; rec 'flow/act@v1' v1; } > "$work/current/actions.lock"
expect 0 'OK' 'a flow-list lock entry is read'

# A flow-list lock entry naming a ref with no record is a dangling edge.
{ lockhdr; printf "    '.github/workflows/ci.yml': ['flow/act@v1']\ndependencies:\n"; } > "$work/current/actions.lock"
expect 1 'DANGLING EDGES' 'a flow-list lock ref without a dependencies: record dangles'

# A dependency record's flow-form nested uses: is a real edge.
{ lockhdr; printf "    '.github/workflows/ci.yml': ['flow/act@v1']\ndependencies:\n"; rec 'flow/act@v1' v1; printf "        uses: ['inner/dep@v2']\n"; } > "$work/current/actions.lock"
expect 1 'DANGLING EDGES' 'a flow-form nested uses: of a record is closure-checked'

# `uses:` text inside a run: block scalar is shell text, not a reference.
fresh
cat > "$work/current/ci.yml" <<'YML'
name: Test
on: pull_request
jobs:
  a:
    runs-on: ubuntu-latest
    steps:
      - run: |
          echo example
          uses: fake/thing@v9
      - name: after
        run: echo done
YML
{ lockhdr; printf "    '.github/workflows/ci.yml': []\ndependencies:\n"; } > "$work/current/actions.lock"
expect 0 'OK' 'uses: inside a run: block scalar is not a reference'

# A real step after a block scalar is still read (block ends at dedent).
cat > "$work/current/ci.yml" <<'YML'
name: Test
on: pull_request
jobs:
  a:
    runs-on: ubuntu-latest
    steps:
      - run: |
          echo example
      - uses: Real/Act@v3
YML
expect 1 'refs missing from the lockfile' 'a step after a block scalar is still checked'

# CodeRabbit #474: `{uses: x}` inside a QUOTED scalar is data, not a flow-mapping step.
fresh
cat > "$work/current/ci.yml" <<'YML'
name: Test
on: pull_request
jobs:
  a:
    runs-on: ubuntu-latest
    steps:
      - run: "echo '{uses: fake/thing@v9}'"
      - run: 'echo "{name: x, uses: fake/other@v9}"'
YML
{ lockhdr; printf "    '.github/workflows/ci.yml': []
dependencies:
"; } > "$work/current/actions.lock"
expect 0 'OK' 'a flow-looking uses: inside a quoted run: scalar is not a reference'

# ... while real flow steps stay checked: bare, quoted value, and an apostrophe
# in an unquoted word must not hide the reference that follows it.
cat > "$work/current/ci.yml" <<'YML'
name: Test
on: pull_request
jobs:
  a:
    runs-on: ubuntu-latest
    steps:
      - {name: it's, uses: Apo/Strophe@v1}
YML
expect 1 'refs missing from the lockfile' 'an apostrophe inside a flow-step word does not hide its uses:'
cat > "$work/current/ci.yml" <<'YML'
name: Test
on: pull_request
jobs:
  a:
    runs-on: ubuntu-latest
    steps:
      - {uses: "Quoted/Act@v1"}
YML
expect 1 'refs missing from the lockfile' 'a quoted uses: VALUE in a flow step is still read'

# The advisory gate must check out the PR MERGE commit (github.sha), not the PR head.
gate="$repo/.github/workflows/lock-sync-gate.yml"
grep -qF 'SHA: ${{ github.sha }}' "$gate" || fail 'lock-sync-gate.yml must check out github.sha (the PR merge commit)'
if grep -qF 'pull_request.head.sha' "$gate"; then fail 'lock-sync-gate.yml still checks out the PR head sha'; fi
echo "PASS: lock-sync-gate.yml checks out the PR merge commit"

# --- DE-ONBOARDED gate callers (clause 7) ---------------------------------------
# A gate caller whose header carries `DE-ONBOARDED from actions.lock` has an EMPTY
# entry and no leaf record. Cicd-squabbler measured the conflict: with the entry
# emptied, the checker said "refs missing from the lockfile: <suite>@<sha>"
# because ANOTHER workflow used the same owner/repo@ref as a step action. The
# marker is read from the workflow; every other clause is unchanged, so each
# control below has an unmarked twin or a clause-3 counterpart that still fails.
SUITE='Suite/Gates@v1'
gate_wf() { # <marker: yes | no | the exact comment line to write>
  { case "$1" in no) ;; yes) printf '# DE-ONBOARDED from actions.lock\n' ;; *) printf '%s\n' "$1" ;; esac
    printf 'name: Gate\non: pull_request\njobs:\n  gate:\n    uses: Suite/Gates/.github/workflows/ci-gate.yml@v1\n'; } > "$work/current/gate.yml"
}
other_wf() { # a workflow that uses the suite as a STEP action
  printf 'name: Other\non: pull_request\njobs:\n  j:\n    runs-on: ubuntu-latest\n    steps:\n      - uses: Suite/Gates/action@v1\n' > "$work/current/other.yml"
}
gate_lock() { # <gate entry: empty|leaf> [other entry: locked|unlocked|dangling]
  { lockhdr
    if [ "$1" = leaf ]; then printf "    '.github/workflows/gate.yml':\n        - '%s'\n" "$SUITE"; else printf "    '.github/workflows/gate.yml': []\n"; fi
    case "${2:-locked}" in
      unlocked) printf "    '.github/workflows/other.yml': []\n" ;;
      *)        printf "    '.github/workflows/other.yml':\n        - '%s'\n" "$SUITE" ;;
    esac
    printf 'dependencies:\n'
    [ "${2:-locked}" = dangling ] || rec "$SUITE" v1; } > "$work/current/actions.lock"
}
gate_fresh() { fresh; rm -f "$work/current/ci.yml"; }

# 1. marked caller, empty entry, suite also used as a step action elsewhere: passes.
gate_fresh; gate_wf yes; other_wf; gate_lock empty
expect 0 'OK' 'a de-onboarded gate caller is satisfied by an empty entry'
# 1b. the unmarked twin keeps today's behaviour: the SAME files without the marker fail.
gate_wf no
expect 1 'refs missing from the lockfile' 'without the marker the empty entry is still refused (behaviour unchanged)'

# 1c. The REAL caller templates (proven-cicd-and-workflows main, per the hub) carry the
#     phrase partway through a comment line, never as the whole line. These two lines
#     are copied verbatim (the warning sign, the backticks and the em dash included).
tmpl_ci_gate='# ⚠ DE-ONBOARDED from actions.lock, deliberately, like the estate-audit and'
tmpl_creusot='# Full-SHA pin, DE-ONBOARDED from actions.lock, no `secrets:` — see'
gate_wf "$tmpl_ci_gate"; other_wf; gate_lock empty
expect 0 'OK' 'real template line (templates/ci-gate-caller.yml:44) is read as the marker'
gate_wf "$tmpl_creusot"
expect 0 'OK' 'real template line (gate callers: agda, creusot, rocq, kanren, spark, lean-axioms) is read as the marker'
gate_lock leaf
expect 1 'lists the reusable workflow it calls at job level' 'a leaf record under a real-template marker is flagged'
# A near miss is not the marker: the phrase is exact.
gate_wf '# DE-ONBOARDED from actions-lock, deliberately'; gate_lock empty
expect 1 'refs missing from the lockfile' 'a near-miss phrase (actions-lock) is not the marker'

# 2. marked caller that carries a leaf record is flagged.
gate_wf yes; gate_lock leaf
expect 1 'lists the reusable workflow it calls at job level' 'a de-onboarded gate caller with a leaf record is flagged'
# 2b. the same leaf record on an unmarked caller stays legal (not a gate caller).
gate_wf no
expect 0 'OK' 'a leaf record on an unmarked caller is still accepted'

# 3. a non-gate cross-repo uses: with no lock entry still fails, marked file or not.
gate_wf yes; gate_lock empty unlocked
expect 1 'refs missing from the lockfile' 'a step action with no lock entry still fails beside a de-onboarded caller'
gate_fresh
printf '# DE-ONBOARDED from actions.lock\nname: Marked\non: pull_request\njobs:\n  j:\n    runs-on: ubuntu-latest\n    steps:\n      - uses: Suite/Gates/action@v1\n' > "$work/current/gate.yml"
{ lockhdr; printf "    '.github/workflows/gate.yml': []\ndependencies:\n"; rec "$SUITE" v1; } > "$work/current/actions.lock"
expect 1 'refs missing from the lockfile' 'the marker does not exempt a step action in the marked workflow itself'

# 4. startup-failure classes (fe22bbc, cfadcf9) stay fatal beside a de-onboarded caller.
gate_wf yes; other_wf; gate_lock empty dangling
expect 1 'DANGLING EDGES' 'fe22bbc class: a listed ref with no dependencies: record still fails'
gate_wf yes; other_wf; gate_lock empty
sed -i "/commit:/a\\        uses:\\n            - 'nested/Unrecorded@v9'" "$work/current/actions.lock"
expect 1 'DANGLING EDGES' 'cfadcf9 class: a nested uses: with no record still fails'

# 5. the marker is a whole-line COMMENT; the words in data or a block scalar do not count.
gate_wf no; other_wf; gate_lock empty
printf 'name: DE-ONBOARDED from actions.lock\non: pull_request\njobs:\n  gate:\n    uses: Suite/Gates/.github/workflows/ci-gate.yml@v1\n' > "$work/current/gate.yml"
expect 1 'refs missing from the lockfile' 'the marker words in a name: value are not the marker'
printf 'name: Gate\non: pull_request\njobs:\n  gate:\n    uses: Suite/Gates/.github/workflows/ci-gate.yml@v1\n  x:\n    runs-on: ubuntu-latest\n    steps:\n      - run: |\n          # DE-ONBOARDED from actions.lock\n          true\n' > "$work/current/gate.yml"
expect 1 'refs missing from the lockfile' 'the marker inside a run: block scalar is not the marker'

# ---------------------------------------------------------------------------
# CodeRabbit findings on cicd-squabbler#182 (the vendored copy of this script).
# Each finding has a FIRING fixture (fails on the pre-fix script, exit/diagnostic
# asserted) and a SILENCE fixture (a legitimate input that must stay quiet).
# ---------------------------------------------------------------------------
cr_lock() { # <workflow-entry-lines> <dependencies-extra-lines>  (version v0.0.3)
  { printf "version: 'v0.0.3'\nworkflows:\n%b" "$1"; printf 'dependencies:\n'; rec Owner/Repo@v1 v1; printf '%b' "$2"; } > "$work/current/actions.lock"
}
cr_ci() { printf 'name: T\non: pull_request\njobs:\n  j:\n    runs-on: ubuntu-latest\n    steps:\n      - uses: Owner/Repo@v1\n%b' "$1" > "$work/current/ci.yml"; }
ENTRY="    '.github/workflows/ci.yml':\n        - 'owner/repo@v1'\n"

# F1 (MAJOR, L182) a multiline nested uses: [...] list was read as EMPTY: silent green.
fresh; cr_ci ''
cr_lock "$ENTRY" ''
sed -i "/^dependencies:/,\$ s/^        ref: 'v1'\$/        ref: 'v1'\n        uses: [\n          'owner\/repo@v1',\n          'x\/y@v1'\n        ]/" "$work/current/actions.lock"
expect 1 'x/y@v1' 'F1 firing: a dangling ref in a MULTILINE nested uses: [..] list is caught (2nd item)'
fresh; cr_ci ''; cr_lock "$ENTRY" ''
sed -i "/^dependencies:/,\$ s/^        ref: 'v1'\$/        ref: 'v1'\n        uses: [\n          'owner\/repo@v1'\n        ]/" "$work/current/actions.lock"
expect 0 'OK' 'F1 silence: a closed multiline nested uses: list passes'
fresh; cr_ci ''
cr_lock "    '.github/workflows/ci.yml': [\n        'owner/repo@v1',\n        'ghost/gone@v1'\n    ]\n" ''
expect 1 'ghost/gone@v1' 'F1 firing: a multiline workflow entry flow list is read in full'
fresh; cr_ci ''; cr_lock "    '.github/workflows/ci.yml': [\n        'owner/repo@v1'  # step\n    ]\n" ''
expect 0 'OK' 'F1 silence: a multiline workflow entry list with a comment passes'
fresh; cr_ci ''; cr_lock "$ENTRY" ''
sed -i "/^dependencies:/,\$ s/^        ref: 'v1'\$/        ref: 'v1'\n        uses: [\n          'x\/y@v1'/" "$work/current/actions.lock"
expect 1 'UNTERMINATED FLOW LIST' 'F1: an unterminated flow list is loud, not silently dropped'

# F2 (MAJOR, L326) a COMMENT such as `# Example: |` opened a block scalar and hid real steps.
fresh; printf 'name: T\non: pull_request\njobs:\n# Example: |\n  j:\n    runs-on: ubuntu-latest\n    steps:\n      - uses: Owner/Repo@v1\n' > "$work/current/ci.yml"
printf "version: 'v0.0.3'\nworkflows:\n    '.github/workflows/ci.yml': []\ndependencies:\n" > "$work/current/actions.lock"
expect 1 'refs missing from the lockfile' 'F2 firing: a comment "# Example: |" does not hide a real action (empty entry fails)'
fresh; printf 'name: T\non: pull_request\njobs:\n  j:\n    runs-on: ubuntu-latest\n    steps:\n      - name: x  # see: >\n        uses: Owner/Repo@v1\n' > "$work/current/ci.yml"
printf "version: 'v0.0.3'\nworkflows:\n    '.github/workflows/ci.yml': []\ndependencies:\n" > "$work/current/actions.lock"
expect 1 'refs missing from the lockfile' 'F2 guard: a trailing comment "see: >" does not hide a real action'
fresh; printf 'name: T\non: pull_request\njobs:\n  j:\n    runs-on: ubuntu-latest\n    steps:\n      - run: |\n          uses: Owner/Repo@v1\n' > "$work/current/ci.yml"
printf "version: 'v0.0.3'\nworkflows:\n    '.github/workflows/ci.yml': []\ndependencies:\n" > "$work/current/actions.lock"
expect 0 'OK' 'F2 silence: a REAL run: | block scalar still hides its uses: text'

# F3 (MINOR, L172) an escaped \" ended a quoted scalar early, exposing `{uses: ..}` text.
fresh; printf 'name: T\non: pull_request\njobs:\n  j:\n    runs-on: ubuntu-latest\n    steps:\n      - run: "echo \\" {uses: a/b@v9, x: 1}"\n' > "$work/current/ci.yml"
printf "version: 'v0.0.3'\nworkflows:\n    '.github/workflows/ci.yml': []\ndependencies:\n" > "$work/current/actions.lock"
expect 0 'OK' 'F3 firing: {uses: ..} after an escaped \" inside a double-quoted scalar is data'
fresh; printf 'name: T\non: pull_request\njobs:\n  j:\n    runs-on: ubuntu-latest\n    steps:\n      - run: "echo \\\\" \n      - {uses: a/b@v9, name: x}\n' > "$work/current/ci.yml"
printf "version: 'v0.0.3'\nworkflows:\n    '.github/workflows/ci.yml': []\ndependencies:\n" > "$work/current/actions.lock"
expect 1 'a/b@v9' 'F3 silence-guard: an escaped backslash does not swallow a following real flow step'

# F4 (MINOR, L201) a trailing comment on the version line rejected v0.0.3.
fresh; sed -i "s/^version: 'v0.0.3'\$/version: 'v0.0.3' # lock format/" "$work/current/actions.lock"
expect 0 'OK' 'F4 firing: a trailing comment after version: '"'v0.0.3'"' is accepted'
fresh; sed -i "s/^version: 'v0.0.3'\$/version: 'v0.0.3' # lock format/; s/v0.0.3' #/v0.0.2' #/" "$work/current/actions.lock"
expect 1 'INVALID VERSION' 'F4 silence-guard: a wrong version is still refused beside a comment'

# F5 (MINOR, L239) double-quoted escapes in ref: were not decoded.
fresh; sed -i 's/@v1/@main/g' "$work/current/ci.yml" "$work/current/actions.lock"
sed -i "s/ref: 'v1'/ref: \"ma\\\\x69n\"/" "$work/current/actions.lock"
expect 0 'OK' 'F5 firing: ref: "ma\x69n" decodes to main and matches its key'
fresh; sed -i 's/@v1/@main/g' "$work/current/ci.yml" "$work/current/actions.lock"
sed -i "s/ref: 'v1'/ref: \"ma\\\\x6Ain\"/" "$work/current/actions.lock"
expect 1 'MISMATCHED REFS' 'F5 silence-guard: a decoded ref that differs from its key still mismatches'
fresh; sed -i 's/@v1/@main/g' "$work/current/ci.yml" "$work/current/actions.lock"
sed -i "s/ref: 'v1'/ref: \"ma\\\\qin\"/" "$work/current/actions.lock"
expect 1 'INVALID NAMED REFS' 'F5: an unknown escape stays invalid'

# F6 (MINOR, L353) a `uses` KEY under with:/env: was read as an action.
fresh; printf 'name: T\non: pull_request\njobs:\n  j:\n    runs-on: ubuntu-latest\n    steps:\n      - uses: Owner/Repo@v1\n        with:\n          uses: foo/bar@v2\n          name: x\n' > "$work/current/ci.yml"
expect 0 'OK' 'F6 firing: an input named uses: under with: is data, not an action'
fresh; printf 'name: T\non: pull_request\njobs:\n  j:\n    runs-on: ubuntu-latest\n    steps:\n      - uses: Owner/Repo@v1\n        with: {uses: foo/bar@v2}\n' > "$work/current/ci.yml"
expect 0 'OK' 'F6 firing: a flow with: {uses: ..} is data too'
fresh; printf 'name: T\non: pull_request\njobs:\n  j:\n    runs-on: ubuntu-latest\n    steps:\n      - uses: Owner/Repo@v1\n        with:\n          x: 1\n      - uses: foo/bar@v2\n' > "$work/current/ci.yml"
expect 1 'foo/bar@v2' 'F6 silence-guard: a real step after a with: block is still checked'

# F7 (MINOR, L432) clause-7 message must not say to empty the whole entry.
gate_wf yes; gate_lock leaf
expect 1 'Remove only that reusable target' 'F7 firing: clause 7 tells the owner to remove only the reusable target'
grep -qF "only when nothing else remains" "$work/out" || fail 'F7: message must say [] only when nothing remains'
if grep -qF "its entry must be empty" "$work/out"; then fail 'F7: the old "entry must be empty" wording is back'; fi

# F8 (MINOR, L578) the guidance named `just lock-sync-fix` even where no such recipe exists.
mkdir -p "$work/vend/scripts"; cp "$checker" "$work/vend/scripts/check-lock-sync.sh"
fresh; sed -i "s/^version: 'v0.0.3'\$/version: 'v0.0.1'/" "$work/current/actions.lock"
got=0; (cd "$work/vend" && BASH_ENV=/dev/null PATH="$work/bin" bash scripts/check-lock-sync.sh "$work/current") > "$work/out" 2>&1 || got=$?
[[ "$got" -eq 1 ]] || fail "F8: expected 1, got $got"
if grep -qF "lock-sync-fix" "$work/out"; then fail 'F8 firing: a vendored copy with no helper must not name lock-sync-fix'; else echo 'PASS: F8 firing: no dead lock-sync-fix pointer where the helper is absent'; fi
touch "$work/vend/scripts/lock-sync-fix.sh"; printf 'lock-sync-fix:\n    true\n' > "$work/vend/Justfile"
got=0; (cd "$work/vend" && BASH_ENV=/dev/null PATH="$work/bin" bash scripts/check-lock-sync.sh "$work/current") > "$work/out" 2>&1 || got=$?
grep -qF '`just lock-sync-fix`' "$work/out" && grep -qF 'scripts/lock-sync-fix.sh' "$work/out" || fail 'F8 silence: with helper and recipe the guidance names both'
echo 'PASS: F8 silence: helper and recipe present, both named'

if [[ "$census_fails" -gt 0 ]]; then echo "CENSUS: $census_fails fixture(s) failed against $checker" >&2; exit 1; fi
