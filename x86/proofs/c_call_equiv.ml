(* Prove equivalences of statements. This file never loads a correctness proof.
   X86_C_CALL_EQUIV_TAC accepts the displayed equivalence (optionally under
   a concrete code-length equality). x86_c_call_form only proposes its RHS. *)
needs "x86/proofs/c_call.ml";;

let X86_CALL_EMPTY = prove
 (`!a b:int64. !n. nonoverlapping (a,0) (b,n)`,
  SIMP_TAC[NONOVERLAPPING_TRIVIAL]);;

let X86_CALL_SWAP = prove
 (`!a b:int64. !m n.
   ASSIGNS (memory :> bytes(a,m)) ,, ASSIGNS (memory :> bytes(b,n)) =
   ASSIGNS (memory :> bytes(b,n)) ,, ASSIGNS (memory :> bytes(a,m))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ASSIGNS_SWAP_SUBCOMPONENTS THEN
  CONJ_TAC THENL [CONV_TAC VALID_COMPONENT_CONV; REWRITE_TAC[ASSIGNS_SWAP_BYTES]]);;

let X86_CALL_SWAP_TAIL = prove
 (`!a b:int64. !m n R.
   ASSIGNS (memory :> bytes(a,m)) ,, ASSIGNS (memory :> bytes(b,n)) ,, R =
   ASSIGNS (memory :> bytes(b,n)) ,, ASSIGNS (memory :> bytes(a,m)) ,, R`,
  REWRITE_TAC[SEQ_ASSOC; X86_CALL_SWAP]);;

(* An empty writable range can be deleted when another range already
   admits every zero-length event. This covers both upstream leaf spellings. *)
let X86_CALL_EMPTY_RANGE = prove
 (`!n a sz b k c.
    contained_modulo n (a,sz) (b,k) \/ contained_modulo n (a,sz) (c,0)
    <=> contained_modulo n (a,sz) (b,k)`,
  REWRITE_TAC[CONTAINED_MODULO_EMPTY] THEN MESON_TAC[CONTAINED_MODULO_TRIVIAL]);;

let X86_CALL_EMPTY_WRITE = prove
 (`!e:uarch_event list. !rr a n sp.
    memaccess_inbounds e rr [(a,n);(sp,0)] <=> memaccess_inbounds e rr [(a,n)]`,
  REWRITE_TAC[memaccess_inbounds_def; EX; X86_CALL_EMPTY_RANGE]);;

(* Move RSP past the register frame when upstream lists it second. *)
let X86_CALL_RSP_SWAPS =
  let rec move tm =
    if is_binary ",," (lhand tm) then
      (REWR_CONV (GSYM SEQ_ASSOC) THENC RAND_CONV move THENC
       REWR_CONV SEQ_ASSOC THENC LAND_CONV move THENC
       REWR_CONV (GSYM SEQ_ASSOC)) tm
    else ASSIGNS_SWAP_CONV tm in
  let tail = prove
   (`(a ,, b = b ,, a) ==> (a ,, b ,, r = b ,, a ,, r)`,
    REWRITE_TAC[SEQ_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC) in
  let swaps def =
    let abi = lhs(concl def) and sp = `ASSIGNS RSP` in
    let seq a b = list_mk_icomb ",," [a;b] in
    let th = prove(mk_eq(seq abi sp,seq sp abi),
      REWRITE_TAC[REWRITE_RULE[MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] def] THEN
      CONV_TAC (LAND_CONV move) THEN REFL_TAC) in
    [th; MATCH_MP tail th] in
  flat(map swaps [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]);;

let x86_call_defs =
  [C_CALL_X86; C_CALL_WIN64; X86_CALL_AT; C_CALL_X86_AT; C_CALL_WIN64_AT;
   C_CALL_X86_SAFE_AT; C_CALL_WIN64_SAFE_AT;
   C_CALL_X86_SAFE; C_CALL_WIN64_SAFE; X86_CALL_TRACE];;

let x86_call_head s tm = try fst(dest_const(fst(strip_comb tm))) = s
                         with Failure _ -> false;;

let x86_call_num = DEPTH_CONV
  (FIRST_CONV [NUM_ADD_CONV; NUM_MULT_CONV; NUM_EQ_CONV]);;

let x86_call_rewrites =
  X86_CALL_RSP_SWAPS @ [LET_DEF; LET_END_DEF; ALLPAIRS; PAIRWISE; ALL; APPEND; MAP; bignum; MULT_AC;
   WORD_SUB_0; X86_CALL_EMPTY; X86_CALL_EMPTY_WRITE; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC;
   GSYM RIGHT_FORALL_IMP_THM; GSYM IMP_CONJ];;

let x86_call_atom_conv tm =
  if is_conj tm then CHANGED_CONV CONJ_CANON_CONV tm
  else if is_binary "nonoverlapping" tm && lhand tm > rand tm
  then REWR_CONV NONOVERLAPPING_SYM tm
  else if is_binary ",," tm then
    let l,r = dest_binary ",," tm in
    let tail = is_binary ",," r in
    if l > (if tail then lhand r else r)
    then REWR_CONV (if tail then X86_CALL_SWAP_TAIL else X86_CALL_SWAP) tm
    else failwith "ordered"
  else failwith "not a commuting clause";;

let x86_call_prefix_conv tm =
  let vs,b = strip_forall tm in
  if vs = [] then failwith "no universal prefix" else
  let sorted = sort (<) vs in
  if sorted = vs then failwith "ordered" else
  let newtm = list_mk_forall(sorted,b) in
  IMP_ANTISYM_RULE
    (DISCH tm (GENL sorted (SPECL vs (ASSUME tm))))
    (DISCH newtm (GENL vs (SPECL sorted (ASSUME newtm))));;

let x86_call_normal_conv facts =
  REWRITE_CONV (facts @ x86_call_defs @ x86_call_rewrites) THENC
  x86_call_num THENC REWRITE_CONV x86_call_rewrites THENC
  TOP_DEPTH_CONV x86_call_atom_conv THENC
  REWRITE_CONV [X86_CALL_EMPTY] THENC
  TOP_DEPTH_CONV x86_call_prefix_conv;;

let x86_call_bounds l r =
  let ev,rr,wr = match snd(strip_comb l) with [e;a;b] -> e,a,b
                   | _ -> failwith "source bounds" in
  let rr',wr' = match snd(strip_comb r) with [e;a;b] when e = ev -> a,b
                | _ -> failwith "target bounds" in
  let apply lemma tac =
    let th = ISPECL [ev;rr;rr';wr;wr'] lemma in
    MP th (prove(lhand(concl th),tac)) in
  try apply MEMACCESS_INBOUNDS_MEM (REWRITE_TAC[ALL; MEM]) with Failure _ ->
  apply MEMACCESS_INBOUNDS_CONTAINED
    (REWRITE_TAC[ALL; EX; CONTAINED_QFREE; DIMINDEX_64; WORD_SUB_REFL;
                 WORD_RULE `word_sub (word_sub s a) (word_sub s b):int64 = word_sub b a`;
                 VAL_WORD_0; ADD_CLAUSES; LE_REFL] THEN
     CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* Most terms are alpha-equal after expansion. Only descend at a difference.
   Address separation can contain redundant, shorter subregions. *)
let rec x86_call_match l r =
  if aconv l r then ALPHA l r
  else if x86_call_head "memaccess_inbounds" l && x86_call_head "memaccess_inbounds" r
  then IMP_ANTISYM_RULE (x86_call_bounds l r) (x86_call_bounds r l)
  else if is_conj l && is_conj r &&
          exists (is_binary "nonoverlapping") (conjuncts l @ conjuncts r) then
    prove(mk_eq(l,r), EQ_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
          REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC])
  else if is_abs l && is_abs r then
    let v,b = dest_abs l and w,c = dest_abs r in
    let x = variant (union (frees l) (frees r)) v in
    ABS x (x86_call_match (vsubst [x,v] b) (vsubst [x,w] c))
  else if is_comb l && is_comb r then
    MK_COMB(x86_call_match (rator l) (rator r),x86_call_match (rand l) (rand r))
  else failwith ("different clauses: "^string_of_term l^" versus "^string_of_term r);;

let X86_C_CALL_EQUIV_TAC =
  REPEAT DISCH_TAC THEN
  W(fun (asl,w) ->
    let conv = x86_call_normal_conv (map snd asl) in
    CONV_TAC (BINOP_CONV conv) THEN
    W(fun (_,g) -> let l,r = dest_eq g in ACCEPT_TAC(x86_call_match l r)));;

let X86_CALL_POST_MONO = prove
 (`(!s. Q s ==> Q' s) ==> ensures x86 P Q C ==> ensures x86 P Q' C`,
  MESON_TAC[ENSURES_POSTCONDITION_THM]);;

(* A trace access contained in a subrange is also contained in its enclosing
   region. The converse can fail for accesses crossing a subrange boundary. *)
let X86_C_CALL_COROLLARY_TAC =
  let rec lift ((_,w) as g) =
    let l,r = dest_imp w in
    (if aconv l r then DISCH_THEN ACCEPT_TAC
     else if is_forall l && is_forall r then MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN lift
     else if is_exists l && is_exists r then MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN lift
     else if is_imp l && is_imp r then MATCH_MP_TAC MONO_IMP THEN CONJ_TAC THEN lift
     else if x86_call_head "ensures" l && x86_call_head "ensures" r
     then MATCH_MP_TAC X86_CALL_POST_MONO THEN GEN_TAC THEN BETA_TAC THEN lift
     else if is_conj l && is_conj r then MATCH_MP_TAC MONO_AND THEN CONJ_TAC THEN lift
     else if x86_call_head "memaccess_inbounds" l && x86_call_head "memaccess_inbounds" r
     then ACCEPT_TAC (x86_call_bounds l r)
     else ACCEPT_TAC (fst(EQ_IMP_RULE(x86_call_match l r)))) g in
  W(fun (asl,_) -> CONV_TAC(BINOP_CONV(x86_call_normal_conv (map snd asl))) THEN lift);;

let x86_call_args s tm =
  if x86_call_head s tm then snd(strip_comb tm) else failwith s;;

let x86_call_conj = function [] -> `T` | xs -> list_mk_conj xs;;
let x86_call_list xs = mk_list(xs,`:int64#num`);;
let x86_call_size t = rand(concl(x86_call_num t));;

(* Recognize the upstream normal form. Any error below is a coverage result.
   Even a bad candidate can only count as exact if the separate tactic proves
   the equality with the original term on its left. *)
let x86_c_call_form ?(lengths=[]) safe orig =
  let ev,rest = strip_exists orig in
  let safe = safe && ev <> [] in
  let vs,body = strip_forall rest in
  let variable n = try find (fun v -> fst(dest_var v) = n) (vs @ frees orig)
                   with Failure _ -> failwith ("missing binder "^n) in
  let pc = variable "pc" and sp = variable "stackpointer"
  and ra = variable "returnaddress" in
  let h,ens = try dest_imp body with Failure _ -> `T`,body in
  let _,pre,post,frame = match x86_call_args "ensures" ens with
    | [isa;p;q;c] -> isa,p,q,c | _ -> failwith "ensures arity" in
  let s,p = dest_abs pre and s',q = dest_abs post in
  let pres = conjuncts p and posts = conjuncts q in
  let entry = find (x86_call_head "bytes_loaded") pres in
  let mc = rand entry and entrypc = rand(rator entry) in
  let arguments = find (fun t -> x86_call_head "C_ARGUMENTS" t ||
                                 x86_call_head "WINDOWS_C_ARGUMENTS" t) pres in
  let args = rand(rator arguments) in
  let windows = x86_call_head "WINDOWS_C_ARGUMENTS" arguments in
  let reg c st = list_mk_icomb "read" [c;st] in
  let preabi = [entry;arguments;mk_eq(reg `RIP` s,entrypc);
       mk_eq(reg `RSP` s,sp);
       mk_eq(list_mk_comb(`\s a. read (memory :> bytes64 a) s`,[s;sp])
             |> (rand o concl o (DEPTH_CONV BETA_CONV)),ra)] in
  let postabi = [mk_eq(reg `RIP` s',ra);
                 mk_eq(reg `RSP` s',list_mk_comb(`word_add:int64->int64->int64`,
                                                    [sp;`word 8:int64`]))] in
  if not (subset preabi pres) then failwith "entry differs from C call" else
  if not (subset postabi posts) then failwith "return omits or changes RIP/RSP" else
  let simple t = rand(concl((REWRITE_CONV [bignum; MULT_AC; ALLPAIRS; PAIRWISE; ALL]
                             THENC x86_call_num) t)) in
  let hs = filter ((<>) `T`) (conjuncts(simple h)) in
  let pairs = mapfilter (dest_binary "nonoverlapping") hs in
  let neighbours r = mapfilter (fun (a,b) -> if a = r then b
                               else if b = r then a else failwith "other") pairs in
  let pclengths = setify (mapfilter (fun t -> let a,n = dest_pair t in
                    if a = entrypc then n else failwith "not code")
                    (itlist (fun (a,b) rest -> a::b::rest) pairs [])) in
  let codelen = list_mk_icomb "LENGTH" [mc] in
  let size = match pclengths with [] -> codelen | [n] -> n
                   | _ -> failwith "multiple code intervals" in
  let actual_size = if is_numeral size then
    let n = rand(concl(PURE_REWRITE_CONV lengths codelen)) in
    if is_numeral n then n else size
    else size in
  let length_fact = if size = codelen then [] else
    if is_numeral size then
      (* Relocatable code can depend on quantified pc and table addresses.
         The length premise must hold at each such address. *)
      [list_mk_forall(filter (fun v -> vfree_in v codelen || vfree_in v size) vs,
                      mk_eq(codelen,actual_size))]
    else failwith "nonliteral code extent" in
  let is_stackbase t = is_binary "word_sub" t && lhand t = sp in
  let stackbases = union (find_terms is_stackbase h) (find_terms is_stackbase frame) in
  let stack = match stackbases with [] -> `0` | [b] -> rand(rand b)
                     | _ -> failwith "multiple stack bases" in
  let base = if stack = `0` then sp else hd stackbases in
  let scratch = mk_pair(base,stack) and code = mk_pair(entrypc,size) in
  let stacked = mk_pair(base,x86_call_size(list_mk_comb(`(+):num->num->num`,[stack;`8`]))) in
  let precise = not(is_abs frame) in
  let rec leaves t = if is_binary ",," t then leaves(lhand t) @ leaves(rand t)
                     else [t] in
  let components = flat (mapfilter (fun t -> dest_list(hd(x86_call_args "MAYCHANGE" t)))
                                    (leaves frame)) in
  let ranges = mapfilter (fun c ->
      let a,b = dest_binary ":>" (simple c) in
      if a <> `memory` || not(x86_call_head "bytes" b)
      then failwith "not memory" else rand b) components in
  let extra_pre,extra_post,trace_args,sins,souts =
    if not safe then [],[],[],[],[] else
    let e = variable "e" in
    let tr = try find is_exists posts with Failure _ -> failwith "no existential trace" in
    let e2,b = dest_exists tr in
    let clauses = conjuncts b in
    let bounds = try find (x86_call_head "memaccess_inbounds") clauses
                 with Failure _ -> failwith "no trace bounds" in
    let readable = dest_list(simple (lhand bounds))
    and writable = dest_list(simple (rand bounds)) in
    let stackwrites = filter (vfree_in sp) writable in
    if exists (fun r -> fst(dest_pair r) = base && r = stacked) stackwrites
    then failwith "trace writable range includes the return-address slot" else
    let outs = filter (fun r -> not(vfree_in sp r)) writable in
    let ins = filter (fun r -> not(vfree_in sp r) && not(mem r outs)) readable in
    let eqn = try find (fun t -> is_eq t && lhs t = e2) clauses
              with Failure _ -> failwith "data-dependent trace (no witness equality)" in
    let f,params = strip_comb(rhs eqn) in
    let trace = if length params >= 3 then
      list_mk_comb(f,rev(tl(tl(tl(rev params))))) else failwith "short trace witness" in
    [mk_eq(reg `events` s,e)],[tr],[if precise then `T` else `F`;e;trace],ins,outs in
  let outputs = if safe then souts else filter ((<>) scratch) ranges in
  let inputs = if safe then sins else
    filter (fun r -> r <> code && not(mem r outputs)) (neighbours scratch) in
  (* Preserve an upstream padded code region in the guard. The canonical
     code exclusion then follows from the checked, shorter machine length. *)
  let actual_code = mk_pair(entrypc,actual_size) in
  let expected = (if stack = `0` then [] else map (fun r -> scratch,r) (actual_code::inputs))
                 @ flat(map (fun oreg -> [oreg,actual_code;oreg,stacked]) outputs) in
  let covered t = try let a,b = dest_binary "nonoverlapping" t in
                      mem (a,b) expected || mem (b,a) expected
                  with Failure _ -> false in
  let residual = filter (fun t -> not(covered t)) hs in
  let remaining xs used = filter (fun t -> not(mem t used)) xs in
  let pred v parts = mk_abs(v,x86_call_conj parts) in
  if exists (vfree_in sp) outputs then
    failwith "source writable stack interval differs from scratch (may include return slot)" else
  let stem = (if windows then "C_CALL_WIN64" else "C_CALL_X86") ^
             (if safe then "_SAFE" else "") in
  let params = [mc;stack;args;x86_call_list inputs;x86_call_list outputs;
      pred s (remaining pres (preabi@extra_pre));pred s' (remaining posts (postabi@extra_post))]
     @ trace_args in
  let addresses = [pc;sp;ra] in
  let at = not(subset addresses vs) ||
           exists (fun v -> exists (vfree_in v) (params @ residual)) addresses in
  let form = if at then list_mk_icomb (stem^"_AT") (params @ addresses)
             else list_mk_icomb stem params in
  let rhs = list_mk_exists(ev,list_mk_forall((if at then vs else remaining vs addresses),
                  if residual = [] then form else mk_imp(x86_call_conj residual,form))) in
  length_fact,rhs;;

let X86_C_CALL_EQUIV safe orig =
  let facts,rhs = x86_c_call_form safe orig in
  let goal = itlist (curry mk_imp) facts (mk_eq(orig,rhs)) in
  prove(goal,X86_C_CALL_EQUIV_TAC);;
