(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Non-vacuity: mutate the X25519 statements and ask CCALL_EQUIV_ARM to     *)
(* relate each mutant to the C_CALL form of the UNMUTATED statement.  The   *)
(* tactic must not prove the equivalence; the result of every attempt is    *)
(* recorded.  Run after arm/proofs/c_call_corpus.ml.                         *)
(* ========================================================================= *)

let ccall_replace_once s a b =
  let la = String.length a and n = String.length s in
  let rec find i = if i + la > n then failwith ("mutation: pattern not found: "^a)
                   else if String.sub s i la = a then i else find (i+1) in
  let i = find 0 in
  String.sub s 0 i ^ b ^ String.sub s (i+la) (n-i-la);;

let ccall_replace_all s a b =
  let la = String.length a in
  let buf = Buffer.create (String.length s) in
  let n = String.length s in
  let rec go i found =
    if i >= n then found
    else if i + la <= n && String.sub s i la = a
    then (Buffer.add_string buf b; go (i+la) true)
    else (Buffer.add_char buf s.[i]; go (i+1) found) in
  if not(go 0 false) then failwith ("mutation: pattern not found: "^a);
  Buffer.contents buf;;

let ccall_x25_mutations =
  let r1 = ccall_replace_once and ra = ccall_replace_all in
 ["CORRECT","M01 drop the return-address clause from the post",
    (fun s -> r1 s "(\\s. read PC s = returnaddress /\\\n" "(\\s. ");
  "CORRECT","M02 frame size 384 -> 368 (hypotheses and MAYCHANGE)",
    (fun s -> ra s "384" "368");
  "CORRECT","M03 swap two arguments in C_ARGUMENTS",
    (fun s -> r1 s "C_ARGUMENTS [res; scalar; point]" "C_ARGUMENTS [scalar; res; point]");
  "CORRECT","M04 drop the output from MAYCHANGE",
    (fun s -> r1 s "MAYCHANGE [memory :> bytes(res,32);\n" "MAYCHANGE [");
  "CORRECT","M05 return address read from X29 instead of X30",
    (fun s -> r1 s "read X30 s = returnaddress" "read X29 s = returnaddress");
  "CORRECT","M06 frame above SP instead of below",
    (fun s -> ra s "word_sub stackpointer (word 384)" "word_add stackpointer (word 384)");
  "CORRECT","M07 bytes_loaded instead of aligned_bytes_loaded",
    (fun s -> r1 s "aligned_bytes_loaded s" "bytes_loaded s");
  "CORRECT","M08 input buffer size 32 -> 16 in the frame separation",
    (fun s -> r1 s "(scalar,32); (point,32)]" "(scalar,16); (point,32)]");
  "CORRECT","M09 SP at entry is stackpointer + 16",
    (fun s -> r1 s "read SP s = stackpointer" "read SP s = word_add stackpointer (word 16)");
  "CORRECT","M10 extra hypothesis: code disjoint from a read-only input",
    (fun s -> r1 s "nonoverlapping (res,32) (word pc,0x27f8)"
                  "nonoverlapping (res,32) (word pc,0x27f8) /\\ nonoverlapping (scalar,32) (word pc,0x27f8)");
  "CORRECT","M11 different code (another routine's machine code)",
    (fun s -> r1 s "aligned_bytes_loaded s (word pc) curve25519_x25519_byte_mc"
                  "aligned_bytes_loaded s (word pc) curve25519_x25519_byte_alt_mc");
  "CORRECT","M12 drop the output/code separation (mutant is stronger)",
    (fun s -> r1 s " /\\\n    nonoverlapping (res,32) (word pc,0x27f8)" "");
  "CORRECT","M13 drop SP alignment (mutant is stronger)",
    (fun s -> r1 s "aligned 16 stackpointer /\\\n" "");
  "SAFE","M14 SAFE: drop the output from the writable list",
    (fun s -> r1 s "[res,32;\n                            word_sub" "[word_sub");
  "SAFE","M15 SAFE: no frame condition instead of the ABI frame",
    (fun s -> let i = String.index s '(' in ignore i;
              r1 s "(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,\n          MAYCHANGE [memory :> bytes(res,32);\n                      memory :> bytes(word_sub stackpointer (word 384),384)])"
                   "(\\s s'. true)");
  "SAFE","M16 SAFE: trace may not depend on scalar (mutant is stronger)",
    (fun s -> ra (r1 s "e2 = f_events scalar point res pc" "e2 = f_events point res pc")
                 "exists f_events." "exists (f_events:int64->int64->num->int64->int64->uarch_event list).");
  "SAFE","M17 SAFE: frame missing from the readable list",
    (fun s -> r1 s "[scalar,32; point,32; res,32;\n                            word_sub stackpointer (word 384),384]"
                   "[scalar,32; point,32; res,32]")];;

let ccall_mutation_run file out =
  let sts = ccall_statements_of_file file in
  let oc = open_out out in
  output_string oc "mutation\tresult\tdetail\n";
  List.iter (fun (kind,desc,mut) ->
    let name = "CURVE25519_X25519_BYTE_SUBROUTINE_"^kind in
    let txt = match assoc name sts with Some t -> t | None -> failwith "no text" in
    let orig = parse_term txt in
    let cc = ccall_of_arm orig in
    let ths = map ASSUME (ccall_length_hyps orig) in
    let result,detail =
      try
        let mtxt = mut txt in
        let mtm = parse_term mtxt in
        if aconv mtm orig then "INVALID MUTANT","mutant equals the original" else
        (try let th,k = CCALL_EQUIV_ARM ths mtm cc in
             let k5 = String.sub k 0 5 in
             if k5 = "exact" then "PROVED EXACT (non-vacuity failure)", string_of_term(concl th)
             else "corollary proved", ccall_one_line k
         with Failure m -> "tactic failed", ccall_one_line m)
      with Failure m -> "INVALID MUTANT", ccall_one_line m
         | e -> "INVALID MUTANT", Printexc.to_string e in
    Printf.fprintf oc "%s\t%s\t%s\n%!" desc result detail;
    Printf.printf "MUTATION %s: %s\n%!" desc result)
    ccall_x25_mutations;
  close_out oc;;

(* ------------------------------------------------------------------------- *)
(* Non-vacuity for the _AT form (arm/proofs/c_call_at.ml): mutants of        *)
(* statements that need it (PC-relative tables, code disjoint from a         *)
(* read-only table), each related by the _AT tactic to the _AT form of the   *)
(* UNMUTATED statement.  All are expected to fail.                           *)
(* ------------------------------------------------------------------------- *)

let ccall_at_mutations =
  let r1 = ccall_replace_once in
  let xb = "arm/proofs/curve25519_x25519base.ml", "CURVE25519_X25519BASE_SUBROUTINE_CORRECT"
  and xbs = "arm/proofs/curve25519_x25519base_byte.ml", "CURVE25519_X25519BASE_BYTE_SUBROUTINE_SAFE"
  and cr = "arm/proofs/bignum_copy_row_from_table.ml", "BIGNUM_COPY_ROW_FROM_TABLE_SUBROUTINE_CORRECT"
  and crs = "arm/proofs/bignum_copy_row_from_table.ml", "BIGNUM_COPY_ROW_FROM_TABLE_SUBROUTINE_SAFE" in
 [xb, "A01 table address side condition at pc + 0x34 instead of pc + 0x30",
    (fun s -> r1 s "word(pc + 0x30)" "word(pc + 0x34)");
  xb, "A02 table size 48576 -> 48000 in the frame separation",
    (fun s -> r1 s "(word tables,48576); (res,32)" "(word tables,48000); (res,32)");
  xb, "A03 code relocated against another table address",
    (fun s -> r1 s "(curve25519_x25519base_mc pc tables)" "(curve25519_x25519base_mc pc (tables + 64))");
  xb, "A04 swap the two arguments in C_ARGUMENTS",
    (fun s -> r1 s "C_ARGUMENTS [res; scalar]" "C_ARGUMENTS [scalar; res]");
  xb, "A05 return address read from X29 instead of X30",
    (fun s -> r1 s "read X30 s = returnaddress" "read X29 s = returnaddress");
  cr, "A06 table/code separation covers only one row of the table",
    (fun s -> r1 s "(table, 8 * val height * val width)" "(table, 8 * val height)");
  cr, "A07 table/code separation for a table shifted by 8 bytes",
    (fun s -> r1 s "(table, 8 * val height * val width)" "(word_add table (word 8), 8 * val height * val width)");
  xbs, "A08 SAFE: table address side condition at pc + 0x11c instead of pc + 0x118",
    (fun s -> r1 s "word(pc + 0x118)" "word(pc + 0x11c)");
  crs, "A09 SAFE: table/code separation covers only one row of the table",
    (fun s -> r1 s "(table,8 * val height * val width) /\\\n           nonoverlapping (z"
                   "(table,8 * val height) /\\\n           nonoverlapping (z")];;

let ccall_at_mutation_run out =
  let oc = open_out out in
  output_string oc "mutation\tresult\tdetail\n";
  let failed = ref 0 in
  List.iter (fun ((file,name),desc,mut) ->
    let result,detail =
      try
        let txt = match assoc name (ccall_statements_of_file file) with
                    Some t -> t | None -> failwith "no text" in
        let orig = parse_term txt in
        let cc = ccall_of_arm_at orig in
        let ths = map ASSUME (ccall_length_hyps_gen orig) in
        ignore(CCALL_EQUIV_ARM_AT ths orig cc);   (* the unmutated row is proved *)
        let mtm = parse_term (mut txt) in
        if aconv mtm orig then "INVALID MUTANT","mutant equals the original" else
        let mths = map ASSUME (ccall_length_hyps_gen mtm) in
        (try let th,k = CCALL_EQUIV_ARM_AT (ths @ mths) mtm cc in
             if String.sub k 0 5 = "exact"
             then "PROVED EXACT (non-vacuity failure)", ccall_one_line(string_of_term(concl th))
             else "corollary proved", ccall_one_line k
         with Failure m -> incr failed; "tactic failed", ccall_one_line m)
      with Failure m -> "INVALID MUTANT", ccall_one_line m
         | e -> "INVALID MUTANT", Printexc.to_string e in
    Printf.fprintf oc "%s\t%s\t%s\n%!" desc result detail;
    Printf.printf "MUTATION-AT %s: %s\n%!" desc result)
    ccall_at_mutations;
  close_out oc;
  Printf.printf "MUTATION-AT tactic failed on %d of %d\n%!" !failed (length ccall_at_mutations);;
