(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* C_CALL_ARM: a C function call under the AAPCS64 calling convention.       *)
(*                                                                           *)
(* Load after arm/proofs/base.ml.  Clause references are to the AAPCS64      *)
(* ("Procedure Call Standard for the Arm 64-bit Architecture", release       *)
(* 2026Q3, github.com/ARM-software/abi-aa, aapcs64/aapcs64.rst), section     *)
(* numbers as rendered from that file (its section-numbering directive):     *)
(*                                                                           *)
(*  [6.8.2] Parameter passing rules: integer and pointer arguments go in     *)
(*          x0..x7 in order ............................. C_ARGUMENTS args   *)
(*  [6.5]   Subroutine calls: BL puts the return address in LR = x30; [6.5.2] *)
(*          a normal return resumes at that address ..... X30 / PC          *)
(*  [6.1.1] x19..x29 and SP are callee-saved; [6.1.2] the low 64 bits of     *)
(*          v8..v15 are callee-saved; NZCV is undefined on return; x0..x17   *)
(*          and the rest of the SIMD registers are caller-saved              *)
(*          ............................ MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI *)
(*  [6.4.5] The stack is full-descending; the routine may use `stack` bytes  *)
(*          below the entry SP (its frame) .............. frame, MAYCHANGE  *)
(*  [6.4.5.2] SP mod 16 = 0 at a public interface ...... aligned 16 SP      *)
(*          (assumed only when the routine uses stack: a leaf theorem that   *)
(*          holds for any SP stays exactly as strong as it was)              *)
(*                                                                           *)
(* Memory: `inputs` are buffers the routine may read, `outputs` buffers it   *)
(* may write; the frame must not overlap code or any buffer, and the code    *)
(* must not overlap any written buffer.  Read-only buffers may overlap code. *)
(* ========================================================================= *)

let C_CALL_ARM = new_definition
 `C_CALL_ARM (mc:byte list) (stack:num) (args:int64 list)
             (inputs:(int64#num)list) (outputs:(int64#num)list)
             (P:armstate->bool) (Q:armstate->bool) <=>
  !pc stackpointer returnaddress.
    (~(stack = 0) ==> aligned 16 stackpointer) /\
    ALL (nonoverlapping (word_sub stackpointer (word stack),stack))
        (CONS (word pc,LENGTH mc) (APPEND inputs outputs)) /\
    ALL (nonoverlapping (word pc,LENGTH mc)) outputs
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) mc /\
              read PC s = word pc /\
              read SP s = stackpointer /\
              read X30 s = returnaddress /\
              C_ARGUMENTS args s /\ P s)
         (\s. read PC s = returnaddress /\ Q s)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE (MAP (\(a,n). memory :> bytes(a,n))
                         (CONS (word_sub stackpointer (word stack),stack)
                               outputs)))`;;

(* ------------------------------------------------------------------------- *)
(* The safety form (constant time and memory safety, as in common/safety.ml):*)
(* the microarchitectural event trace is f_events pc frame returnaddress,   *)
(* where the caller's statement passes f_events only the arguments the      *)
(* trace may depend on (the public ones), and every access is inside the    *)
(* listed buffers or the frame.  framed: also the C_CALL_ARM frame          *)
(* condition; ~framed: no frame condition (\s s'. T).                       *)
(* ------------------------------------------------------------------------- *)

let C_CALL_ARM_SAFE = new_definition
 `C_CALL_ARM_SAFE (mc:byte list) (stack:num) (args:int64 list)
                  (inputs:(int64#num)list) (outputs:(int64#num)list)
                  (framed:bool)
                  (f_events:num->(int64#num)list->int64->uarch_event list) <=>
  !e pc stackpointer returnaddress.
    let frame = if stack = 0 then []
                else [word_sub stackpointer (word stack),stack] in
    (~(stack = 0) ==> aligned 16 stackpointer) /\
    ALL (nonoverlapping (word_sub stackpointer (word stack),stack))
        (CONS (word pc,LENGTH mc) (APPEND inputs outputs)) /\
    ALL (nonoverlapping (word pc,LENGTH mc)) outputs
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) mc /\
              read PC s = word pc /\
              read SP s = stackpointer /\
              read X30 s = returnaddress /\
              C_ARGUMENTS args s /\ read events s = e)
         (\s. read PC s = returnaddress /\
              ?e2. read events s = APPEND e2 e /\
                   e2 = f_events pc frame returnaddress /\
                   memaccess_inbounds e2 (APPEND inputs (APPEND outputs frame))
                                         (APPEND outputs frame))
         (if framed
          then MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
               MAYCHANGE (MAP (\(a,n). memory :> bytes(a,n))
                              (APPEND outputs frame))
          else \s s'. T)`;;
