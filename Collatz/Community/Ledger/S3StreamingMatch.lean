import Collatz.Community.Ledger.S3LiteCore

/-! A strict accumulator for the Alick/Marshall bit-parallel matcher.
The exact equality to their original matchMask is proved below for ALL
natural masks, widths, inputs and patterns. All original checker/C4 and
community credits remain. This helper alone closes zero finite rows. -/
namespace CollatzConjecture.StreamingMatch
open Collatz.TwoRise
set_option autoImplicit false
set_option maxHeartbeats 5000000

def stream (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, R => Nat.land R M
  | E+1, X, P, R =>
      cond (Nat.beq R 0) 0
        (stream M E (Nat.shiftRight X 1) (Nat.shiftRight P 1)
          (Nat.land R (Nat.xor X (cond (Nat.beq (Nat.land P 1) 1) 0 M))))

theorem stream_eq (M E X P R : ℕ) :
    stream M E X P R=Nat.land R (matchMask M E X P) := by
  induction E generalizing X P R with
  | zero => rfl
  | succ E ih =>
    by_cases h : R=0
    · subst R
      simp only [stream,Nat.beq_refl,Bool.cond_true,Nat.land_eq,Nat.zero_and]
    · have hh : Nat.beq R 0=false := by
        cases hb : Nat.beq R 0
        · rfl
        · exact False.elim (h (Nat.eq_of_beq_eq_true hb))
      rw [stream,hh,Bool.cond_false,ih,matchMask_succ]
      simp only [Nat.land_eq,Nat.and_assoc]

theorem mask_fix (M E X P : ℕ) :
    Nat.land M (matchMask M E X P)=matchMask M E X P := by
  induction E generalizing X P with
  | zero => simp only [matchMask_zero,Nat.land_eq,Nat.and_self]
  | succ E ih =>
    rw [matchMask_succ]
    simp only [Nat.land_eq]
    rw [←Nat.and_assoc,Nat.and_comm M, Nat.and_assoc]
    exact congrArg (fun z =>
      (Nat.xor X (cond (Nat.beq (Nat.land P 1) 1) 0 M)) &&& z)
      (ih (Nat.shiftRight X 1) (Nat.shiftRight P 1))

def matchFast (M E X P : ℕ) : ℕ := stream M E X P M

theorem matchFast_eq (M E X P : ℕ) :
    matchFast M E X P=matchMask M E X P := by
  rw [matchFast,stream_eq,mask_fix]

theorem testBit_matchFast {L M : ℕ} (hM : M=2^L-1) (E X P i : ℕ) :
    (matchFast M E X P).testBit i=true ↔
      i<L ∧ ∀ b<E, X.testBit (i+b)=P.testBit b := by
  rw [matchFast_eq]
  exact testBit_matchMask hM E X P i

end CollatzConjecture.StreamingMatch
#print axioms CollatzConjecture.StreamingMatch.stream_eq
#print axioms CollatzConjecture.StreamingMatch.matchFast_eq
#print axioms CollatzConjecture.StreamingMatch.testBit_matchFast
