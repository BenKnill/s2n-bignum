(*
 * Integer and pointer calls in s2n-bignum's x86 model.
 * AMD64 psABI 3.2.1 (register preservation), 3.2.2 (stack and return
 * address), 3.2.3 (integer argument registers):
 * https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex
 * Microsoft x64 calling convention, "Parameter passing", "Caller/callee
 * saved registers": RCX,RDX,R8,R9, then stack arguments after the caller's
 * 32-byte shadow store. WINDOWS_C_ARGUMENTS reads arguments 5 and 6 at
 * RSP+40,+48. The Windows register frame preserves low XMM6 through XMM15.
 * https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention
 *
 * The return slot holds an eight-byte address and RET advances RSP by 8.
 * Code loading, buffer separation, P, Q, trace bounds and the exact memory
 * frame are proof-specific clauses. Ordinary caller alignment and blanket
 * permission to write the shadow store would weaken the source contracts.
 * inputs lists frame-separation operands. CORRECT alone does not bound reads.
 * The _AT forms expose the three call addresses when the original theorem
 * has extra address-dependent hypotheses or free address parameters.
 *)

needs "x86/proofs/base.ml";;

let X86_CALL_AT = new_definition
 `X86_CALL_AT argregs regs precise mc stack (args:int64 list) inputs outputs P post pc stackpointer returnaddress <=>
      let base = word_sub stackpointer (word stack) in
      ALL (nonoverlapping (base,stack)) (CONS (word pc,LENGTH mc) inputs) /\
      ALL (\r. nonoverlapping r (word pc,LENGTH mc) /\
               nonoverlapping r (base,stack + 8)) outputs
      ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\ read RIP s = word pc /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               argregs args s /\ P s)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               post pc base returnaddress s)
          (if precise then
             MAYCHANGE [RSP] ,, regs ,,
             MAYCHANGE (MAP (\r. memory :> bytes r)
               (APPEND outputs (if stack = 0 then [] else [(base,stack)])))
           else (\s s'. T))`;;

let C_CALL_X86_AT = new_definition
 `C_CALL_X86_AT mc stack args inputs outputs P Q pc stackpointer returnaddress <=>
    X86_CALL_AT C_ARGUMENTS MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI
      T mc stack args inputs outputs P (\pc base ra. Q) pc stackpointer returnaddress`;;

let C_CALL_X86 = new_definition
 `C_CALL_X86 mc stack args inputs outputs P Q <=>
    !pc stackpointer returnaddress. C_CALL_X86_AT mc stack args inputs outputs P Q pc stackpointer returnaddress`;;

let C_CALL_WIN64_AT = new_definition
 `C_CALL_WIN64_AT mc stack args inputs outputs P Q pc stackpointer returnaddress <=>
    X86_CALL_AT WINDOWS_C_ARGUMENTS WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI
      T mc stack args inputs outputs P (\pc base ra. Q) pc stackpointer returnaddress`;;

let C_CALL_WIN64 = new_definition
 `C_CALL_WIN64 mc stack args inputs outputs P Q <=>
    !pc stackpointer returnaddress. C_CALL_WIN64_AT mc stack args inputs outputs P Q pc stackpointer returnaddress`;;

(* The outer witness for trace remains quantified at its original scope.
   Passing the partially applied witness displays which arguments are public.
   precise=F preserves upstream SAFE statements with an unrestricted frame. *)
let X86_CALL_TRACE = new_definition
 `X86_CALL_TRACE stack inputs outputs e trace (pc:num) base (ra:int64) s <=>
    ?e2. read events s = APPEND e2 e /\ e2 = trace pc base ra /\
         memaccess_inbounds e2 (APPEND inputs (APPEND outputs [(base,stack + 8)]))
                               (APPEND outputs [(base,stack)])`;;

let C_CALL_X86_SAFE_AT = new_definition
 `C_CALL_X86_SAFE_AT mc stack args inputs outputs P Q precise e trace pc stackpointer returnaddress <=>
    X86_CALL_AT C_ARGUMENTS MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI
      precise mc stack args inputs outputs (\s. P s /\ read events s = e)
      (\pc base ra s. Q s /\ X86_CALL_TRACE stack inputs outputs e trace pc base ra s) pc stackpointer returnaddress`;;

let C_CALL_X86_SAFE = new_definition
 `C_CALL_X86_SAFE mc stack args inputs outputs P Q precise e trace <=>
    !pc stackpointer returnaddress. C_CALL_X86_SAFE_AT mc stack args inputs outputs P Q precise e trace pc stackpointer returnaddress`;;

let C_CALL_WIN64_SAFE_AT = new_definition
 `C_CALL_WIN64_SAFE_AT mc stack args inputs outputs P Q precise e trace pc stackpointer returnaddress <=>
    X86_CALL_AT WINDOWS_C_ARGUMENTS WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI
      precise mc stack args inputs outputs (\s. P s /\ read events s = e)
      (\pc base ra s. Q s /\ X86_CALL_TRACE stack inputs outputs e trace pc base ra s) pc stackpointer returnaddress`;;

let C_CALL_WIN64_SAFE = new_definition
 `C_CALL_WIN64_SAFE mc stack args inputs outputs P Q precise e trace <=>
    !pc stackpointer returnaddress. C_CALL_WIN64_SAFE_AT mc stack args inputs outputs P Q precise e trace pc stackpointer returnaddress`;;
