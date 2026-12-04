#!/usr/bin/env bash
# From the repository root:  bash arm/proofs/c_call_run_x25519_uniform.sh HOLDIR NEW_DIR
# Builds (tools/build-proof.sh, native) and runs, under nice 19 and /usr/bin/time -v,
# the session arm/proofs/curve25519_x25519_byte_ccall_uniform.ml: it proves the upstream
# X25519 theorems, restates them through C_CALL_ARM by EQ_MP and the SAFE one through
# C_CALL_ARM_SAFE_U (arm/proofs/c_call_safe_uniform.ml), negative tests, axioms().  Peak memory of the build ~8.5 GB.
set -u
test "$#" -eq 2 || { echo "usage: $0 HOLDIR NEW_DIR" >&2; exit 2; }
H=$(realpath "$1")
mkdir "$2" || exit 1
R=$(realpath "$2")
{ echo "start $(date -u +%FT%TZ)"
  echo "s2n-bignum $(git rev-parse HEAD)"; git status --porcelain --untracked-files=no | sed 's/^/  dirty: /'
  echo "hol-light $(git -C "$H" rev-parse HEAD)"
  echo "ocaml $(ocaml -version)"; echo "camlp5 $(camlp5 -v 2>&1 | head -1)"
  echo "ocamlfind $(ocamlfind ocamlopt -version 2>/dev/null)"
  echo "assembler $(aarch64-linux-gnu-as --version 2>/dev/null | head -1)"
  hostname; nproc; lscpu | head -15; free -g; df -h . | tail -1; uptime; } > "$R/host.txt"
cp "$0" "$R/script.sh"
nice -n 19 make -s -C arm curve25519/curve25519_x25519_byte.o curve25519/bignum_inv_p25519.o > "$R/objects.log" 2>&1
echo "objects rc=$? $(date -u +%FT%TZ)" >> "$R/host.txt"
export TMPDIR=$R/tmp; mkdir -p "$TMPDIR"
echo "compile start $(date -u +%FT%TZ)" >> "$R/host.txt"
( cd arm && nice -n 19 /usr/bin/time -v -o "$R/compile.time" ../tools/build-proof.sh \
    proofs/curve25519_x25519_byte_ccall_uniform.ml "$H/hol.sh" curve25519/curve25519_x25519_byte_ccall_uniform.native \
    > "$R/compile.log" 2>&1 )
echo "compile rc=$? end $(date -u +%FT%TZ)" >> "$R/host.txt"
mkdir -p "$R/surface"
echo "run start $(date -u +%FT%TZ)" >> "$R/host.txt"
CCALL_OUT="$R/surface" nice -n 19 /usr/bin/time -v -o "$R/run.time" \
  arm/curve25519/curve25519_x25519_byte_ccall_uniform.native > "$R/run.log" 2>&1
echo "run rc=$? end $(date -u +%FT%TZ)" >> "$R/host.txt"
free -g >> "$R/host.txt"
python3 -I arm/proofs/c_call_render_surface.py "$R/surface" "$R/surface/render" >> "$R/host.txt" 2>&1
grep -a "^CCALL" "$R/run.log" | cut -c1-200
sha256sum arm/proofs/c_call*.ml arm/proofs/curve25519_x25519_byte*.ml "$H/hol.ml" > "$R/inputs.sha256"
echo "$R"
