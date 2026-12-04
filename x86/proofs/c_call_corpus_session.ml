(* Load this file in a fresh base session after c_call_inputs.py has prepared
   X86_CALL_RECEIPT. The list is in source order and contains discharged
   equivalences and implications under names distinct from upstream bindings. *)
needs "x86/proofs/c_call_corpus.ml";;
loadt (Filename.concat (Sys.getenv "X86_CALL_RECEIPT") "literal_lengths.ml");;

let x86_c_call_corpus_theorems : (string * thm) list =
  x86_call_collect_corpus x86_call_lengths (Sys.getenv "X86_CALL_RECEIPT");;

let () =
  let path = Filename.concat (Sys.getenv "X86_CALL_RECEIPT") "theorem-names.txt" in
  let names = List.map fst x86_c_call_corpus_theorems in
  if List.length (List.sort_uniq String.compare names) <> List.length names then
    failwith "duplicate C_CALL theorem name";
  let out = open_out path in
  List.iter (fun name -> output_string out (name ^ "\n")) names;
  close_out out;
  Printf.printf "Retained %d named corpus theorems\n%!" (List.length names);
  print_endline "X86 C_CALL CORPUS COMPLETE";;
