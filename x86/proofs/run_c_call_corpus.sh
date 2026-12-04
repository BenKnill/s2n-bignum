#!/usr/bin/env bash
# From the repository root: bash x86/proofs/run_c_call_corpus.sh HOLDIR NEW_DIR
set -euo pipefail
test "$#" -eq 2
h=$(realpath "$1")
mkdir "$2"
d=$(realpath "$2")
export X86_CALL_RECEIPT="$d" LINE_EDITOR=env
{
  date -u
  hostname
  nproc
  lscpu | head -n 12 || true
  free -g
  df -h .
  git rev-parse HEAD
  git -C "$h" rev-parse HEAD
  git status --porcelain --untracked-files=no
} > "$d/host"
python3 -I x86/proofs/c_call_inputs.py "$d" --hol-dir "$h" > "$d/extraction"
make -C x86 mldsa/mldsa_rej_uniform_eta{2,4}_VARIABLE_TIME.{o,obj} \
  curve25519/curve25519_x25519base{,_alt}.{o,obj} > "$d/objects"
cat > "$d/session.ml" <<'HOL'
use_file_raise_failure := true;;
let () = try
  needs "x86/proofs/base.ml";
  loadt "x86/proofs/c_call_corpus.ml";
  loadt (Filename.concat (Sys.getenv "X86_CALL_RECEIPT") "literal_lengths.ml")
with e -> prerr_endline (Printexc.to_string e); exit 1;;
let () = try x86_call_check_corpus x86_call_lengths (Sys.getenv "X86_CALL_RECEIPT")
with e -> prerr_endline (Printexc.to_string e); exit 1;;
exit 0;;
HOL
/usr/bin/time -v -o "$d/time" nice -n 19 "$h/hol.sh" < "$d/session.ml" > "$d/log" 2>&1
date -u > "$d/end"
grep -F 'X86 C_CALL CORPUS COMPLETE' "$d/log" >/dev/null
awk -F '\t' 'NR > 1 {c[$4]++} END {for (s in c) print s, c[s]}' "$d/coverage.tsv"
