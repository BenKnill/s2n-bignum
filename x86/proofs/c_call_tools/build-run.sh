#!/usr/bin/env bash
# Usage: build-run.sh REPOSITORY HOL_LIGHT NEW_RECEIPT_DIR
set -euo pipefail
test "$#" -eq 3
repo=$(realpath "$1")
export HOLLIGHT_DIR
HOLLIGHT_DIR=$(realpath "$2")
mkdir "$3"
d=$(realpath "$3")
export CCALL_PLUGIN="$d/restatements.cmxs" CCALL_MANIFEST="$d/inputs.sha256"
cd "$repo"
{
  date -u
  hostname
  nproc
  lscpu | head -n 12 || true
  free -g
  df -h .
  git rev-parse HEAD
  echo "HOL Light $(git -C "$HOLLIGHT_DIR" rev-parse HEAD)"
  ocaml -version
  camlp5 -v 2>&1
  git status --porcelain --untracked-files=no
} > "$d/host"
# The timed process covers assembly, both native builds, proof and postlude.
cat > "$d/demo.ml" <<'ML'
let () =
  print_endline "Original X25519 theorems loaded";
  let manifest = Sys.getenv "CCALL_MANIFEST" in
  if Sys.command ("sha256sum --quiet --check -- " ^ Filename.quote manifest) <> 0 then
    failwith "X25519 input or plugin digest changed";
  print_endline "BEGIN PRE-DYNLINK SHA256";
  let ic = open_in manifest in
  Fun.protect ~finally:(fun () -> close_in ic)
    (fun () -> try while true do print_endline (input_line ic) done with End_of_file -> ());
  print_endline "END PRE-DYNLINK SHA256";
  flush stdout;
  Dynlink.loadfile (Sys.getenv "CCALL_PLUGIN");;
ML
echo 'loadt "x86/proofs/curve25519_x25519.ml";;' > "$d/start.ml"
export d
/usr/bin/time -v -o "$d/time" nice -n 19 bash -euxo pipefail -c '
  date -u
  h=$HOLLIGHT_DIR
  tool=x86/proofs/c_call_tools
  sha256sum "$tool"/{build-run.sh,build-plugin} x86/proofs/{c_call,c_call_equiv,curve25519_x25519_c_call,curve25519_x25519,bignum_inv_p25519,x86}.ml \
    "$h"/hol_lib.{a,cmxa} "$d"/{start,demo}.ml > "$CCALL_MANIFEST"
  make -C x86 curve25519/{curve25519_x25519,bignum_inv_p25519}.{o,obj}
  sha256sum x86/curve25519/{curve25519_x25519,bignum_inv_p25519}.{o,obj} >> "$CCALL_MANIFEST"
  ocaml "$h/inline_load.ml" "$d/start.ml" "$d/xproof.ml"
  sha256sum "$d/xproof.ml" >> "$CCALL_MANIFEST"
  "$h/hol.sh" compile "$d/xproof.ml" -w -a
  ocamlfind ocamlopt -package zarith,unix,dynlink -linkall -linkpkg -I "$h" hol_lib.cmxa "$d/xproof.cmx" "$d/demo.ml" -o "$d/demo"
  "$tool/build-plugin" "$PWD" "$h" "$d"
  sha256sum "$d/restatements.ml" "$CCALL_PLUGIN" >> "$CCALL_MANIFEST"
  "$d/demo"
  date -u
' > "$d/log" 2>&1
date -u > "$d/end"
grep -Fqx 'X25519 EQ_MP DEMONSTRATION COMPLETE' "$d/log"
