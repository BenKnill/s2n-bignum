(* Load after the original machine-code proof to derive the public theorems.
   The equivalence tactic also runs on the source statements in isolation. *)
needs "x86/proofs/curve25519_x25519.ml";;
needs "x86/proofs/c_call_equiv.ml";;

let x86_call_restated safe original =
  EQ_MP (X86_C_CALL_EQUIV safe (concl original)) original;;

let CURVE25519_X25519_NOIBT_C_CALL_CORRECT =
  x86_call_restated false CURVE25519_X25519_NOIBT_SUBROUTINE_CORRECT;;

let CURVE25519_X25519_C_CALL_CORRECT =
  x86_call_restated false CURVE25519_X25519_SUBROUTINE_CORRECT;;

let CURVE25519_X25519_BYTE_NOIBT_C_CALL_CORRECT =
  x86_call_restated false CURVE25519_X25519_BYTE_NOIBT_SUBROUTINE_CORRECT;;

let CURVE25519_X25519_BYTE_C_CALL_CORRECT =
  let statement =
   `!res scalar n point X.
       C_CALL_X86 curve25519_x25519_mc 464 [res;scalar;point]
         [scalar,32; point,32] [res,32]
         (\s. read (memory :> bytes(scalar,32)) s = n /\
              read (memory :> bytes(point,32)) s = X)
         (\s. read (memory :> bytes(res,32)) s = rfcx25519(n,X))` in
  let original = CURVE25519_X25519_BYTE_SUBROUTINE_CORRECT in
  EQ_MP (prove(mk_eq(concl original,statement),X86_C_CALL_EQUIV_TAC)) original;;

let CURVE25519_X25519_NOIBT_WINDOWS_C_CALL_CORRECT =
  x86_call_restated false CURVE25519_X25519_NOIBT_WINDOWS_SUBROUTINE_CORRECT;;

let CURVE25519_X25519_WINDOWS_C_CALL_CORRECT =
  x86_call_restated false CURVE25519_X25519_WINDOWS_SUBROUTINE_CORRECT;;

let CURVE25519_X25519_BYTE_NOIBT_WINDOWS_C_CALL_CORRECT =
  x86_call_restated false CURVE25519_X25519_BYTE_NOIBT_WINDOWS_SUBROUTINE_CORRECT;;

let CURVE25519_X25519_BYTE_WINDOWS_C_CALL_CORRECT =
  let statement =
   `!res scalar n point X.
       C_CALL_WIN64 curve25519_x25519_windows_mc 480 [res;scalar;point]
         [scalar,32; point,32] [res,32]
         (\s. read (memory :> bytes(scalar,32)) s = n /\
              read (memory :> bytes(point,32)) s = X)
         (\s. read (memory :> bytes(res,32)) s = rfcx25519(n,X))` in
  let original = CURVE25519_X25519_BYTE_WINDOWS_SUBROUTINE_CORRECT in
  EQ_MP (prove(mk_eq(concl original,statement),X86_C_CALL_EQUIV_TAC)) original;;

let CURVE25519_X25519_NOIBT_C_CALL_SAFE =
  x86_call_restated true CURVE25519_X25519_NOIBT_SUBROUTINE_SAFE;;

let CURVE25519_X25519_C_CALL_SAFE =
  x86_call_restated true CURVE25519_X25519_SUBROUTINE_SAFE;;

let CURVE25519_X25519_NOIBT_WINDOWS_C_CALL_SAFE =
  x86_call_restated true CURVE25519_X25519_NOIBT_WINDOWS_SUBROUTINE_SAFE;;

let CURVE25519_X25519_WINDOWS_C_CALL_SAFE =
  x86_call_restated true CURVE25519_X25519_WINDOWS_SUBROUTINE_SAFE;;
