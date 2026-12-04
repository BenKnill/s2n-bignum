#!/usr/bin/env bash
# From the repository root:  bash arm/proofs/c_call_run_corpus_uniform.sh HOLDIR NEW_DIR
# One cold HOL Light process (nice 19, /usr/bin/time -v): base, corpus check with
# code-length discharge, plain and _AT forms, then every proved SAFE row restated
# through C_CALL_ARM_SAFE_U (arm/proofs/c_call_safe_uniform.ml); no mutations; axioms.  Every verdict is produced by HOL;
# this script only assembles the object files and records host facts.
set -u
test "$#" -eq 2 || { echo "usage: $0 HOLDIR NEW_DIR" >&2; exit 2; }
H=$(realpath "$1")
mkdir "$2" || exit 1
R=$(realpath "$2")
mkdir "$R/code_defs"
{ echo "start $(date -u +%FT%TZ)"
  echo "s2n-bignum $(git rev-parse HEAD)"; git status --porcelain --untracked-files=no | sed 's/^/  dirty: /'
  echo "hol-light $(git -C "$H" rev-parse HEAD)"
  echo "ocaml $(ocaml -version)"; echo "camlp5 $(camlp5 -v 2>&1 | head -1)"
  echo "ocamlfind $(ocamlfind ocamlopt -version 2>/dev/null)"
  echo "assembler $(aarch64-linux-gnu-as --version 2>/dev/null | head -1)"
  hostname; nproc; lscpu | head -15; free -g; df -h . | tail -1; uptime; } > "$R/host.txt"
cp "$0" "$R/script.sh"
# Object files named by define_*_from_elf in the proof files (-k: some names are test-only targets).
objs=$(grep -ho '"arm/[A-Za-z0-9_/]*\.o"' arm/proofs/*.ml | tr -d '"' | sed 's#^arm/##' | sort -u)
nice -n 19 make -k -s -j4 -C arm $objs > "$R/objects.log" 2>&1
echo "objects rc=$? $(date -u +%FT%TZ)" >> "$R/host.txt"
cat > "$R/driver.ml" <<EOD
ignore(Sys.command "date -u +STAMP_base_start_%FT%TZ");;
loadt "arm/proofs/base.ml";;
ignore(Sys.command "date -u +STAMP_base_end_%FT%TZ");;
Printf.printf "CPU after base %f\n%!" (Sys.time());;
loadt "arm/proofs/c_call_corpus.ml";;
loadt "arm/proofs/c_call_safe_uniform.ml";;
let ccall_t0 = Sys.time();;
ignore(Sys.command "date -u +STAMP_corpus_start_%FT%TZ");;
let ccall_corpus_theorems =
  ccall_corpus_run ~defs_dir:"$R/code_defs" "arm/proofs" "$R/corpus.tsv" "$R/ccall_statements.txt";;
ignore(Sys.command "date -u +STAMP_corpus_end_%FT%TZ");;
Printf.printf "CPU corpus %f\n%!" (Sys.time() -. ccall_t0);;
let ccall_t1 = Sys.time();;
let ccall_uniform_theorems =
  let oc = open_out "$R/uniform.tsv" and os = open_out "$R/uniform_statements.txt" in
  output_string oc "name\tlevel1\tlevel2\thyps\tseconds\treason\n";
  let res = ref [] and counts = Hashtbl.create 8 in
  let bump k = Hashtbl.replace counts k (1 + try Hashtbl.find counts k with Not_found -> 0) in
  List.iter (fun (n,eq) ->
    let is_safe = let cc = rand(concl eq) in is_exists cc &&
      can (find_term (fun t -> is_const t && mem (fst(dest_const t)) ["C_CALL_ARM_SAFE";"C_CALL_ARM_SAFE_AT"])) cc in
    if is_safe then begin
      let t0 = Sys.time() in
      (try
        let l1,l2,k = CCALL_UNIFORM_OF_EQUIV eq in
        let ok1 = is_eq(concl l1) && lhand(concl l1) = lhand(concl eq) &&
                  not(can (find_term (fun t -> is_const t && mem (fst(dest_const t)) ["C_CALL_ARM_SAFE";"C_CALL_ARM_SAFE_AT"])) (rand(concl l1))) in
        let ok2 = lhand(concl l2) = lhand(concl eq) in
        if not(ok1 && ok2) then failwith "internal: result does not match" else
        let nh = length(hyp l1) + length(hyp l2) in
        bump ("level1 exact"); bump ("level2 "^k);
        res := (n,(l1,l2,k)) :: !res;
        Printf.fprintf oc "%s\t%s\t%s\t%d\t%.2f\t\n%!" n "exact" k nh (Sys.time() -. t0);
        Printf.fprintf os "### %s level2 %s\n%s\n\n%!" n k (string_of_term(rand(concl l2)))
      with e ->
        bump "failed";
        Printf.fprintf oc "%s\t%s\t%s\t\t%.2f\t%s\n%!" n "failed" "failed" (Sys.time() -. t0)
          (String.map (fun c -> if c = '\n' || c = '\t' then ' ' else c) (Printexc.to_string e)))
    end) ccall_corpus_theorems;
  close_out oc; close_out os;
  Hashtbl.iter (fun k v -> Printf.printf "UNIFORM %s: %d\n%!" k v) counts;
  List.rev !res;;
ignore(Sys.command "date -u +STAMP_uniform_end_%FT%TZ");;
Printf.printf "CPU uniform %f\n%!" (Sys.time() -. ccall_t1);;
Printf.printf "UNIFORM theorems with hypotheses: %d\n%!"
  (length (filter (fun (_,(a,b,_)) -> hyp a <> [] || hyp b <> []) ccall_uniform_theorems));;
let () =
  let oc = open_out "$R/loaded-md5.tsv" in
  List.iter (fun (f,d) -> Printf.fprintf oc "%s\t%s\n" f (Digest.to_hex d))
    (List.rev !Hol_loader.loaded_files);
  close_out oc;;
let () =
  let oc = open_out "$R/theorems.tsv" in
  output_string oc "name\thyps\tfree_vars\n";
  List.iter (fun (n,th) -> Printf.fprintf oc "%s\t%d\t%d\n" n (length(hyp th))
                             (length(frees(concl th)))) ccall_corpus_theorems;
  close_out oc;;
Printf.printf "CCALL AXIOMS (%d):\n%!" (length(axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
check_axioms();;
print_endline "CCALL check_axioms passed";;
Printf.printf "CPU total %f\n%!" (Sys.time());;
EOD
export HOLLIGHT_DIR=$H HOLLIGHT_USE_MODULE=1
nice -n 19 /usr/bin/time -v -o "$R/run.time" "$H/ocaml-hol" -init "$H/hol.ml" -I "$H" < "$R/driver.ml" > "$R/run.log" 2>&1
echo "rc=$? end $(date -u +%FT%TZ)" >> "$R/host.txt"
sha256sum arm/proofs/c_call*.ml "$H/hol.ml" > "$R/inputs.sha256"
grep -a "^CORPUS\|^UNIFORM\|check_axioms" "$R/run.log"
echo "$R"
