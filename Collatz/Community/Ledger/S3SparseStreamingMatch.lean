import Collatz.Community.Ledger.S3StreamingMatch

/-! The same Alick/Marshall matcher with sparse intersections: when a
pattern bit is zero, subtract its hits by XOR inside the surviving mask
instead of constructing a full-width complement. Exact equality is proved.
Original Alick/Marshall, C4 and community credits retained; zero rows alone. -/
namespace CollatzConjecture.SparseStreamingMatch
open Collatz.TwoRise
set_option autoImplicit false
set_option maxHeartbeats 5000000

def step (R X P : ℕ) : ℕ :=
  let hit:=Nat.land R X
  cond (Nat.beq (Nat.land P 1) 1) hit (Nat.xor R hit)

theorem step_eq {M R : ℕ} (hR : Nat.land R M=R) (X P : ℕ) :
    step R X P=Nat.land R (Nat.xor X (cond (Nat.beq (Nat.land P 1) 1) 0 M)) := by
  cases h : Nat.beq (Nat.land P 1) 1
  · simp only [Nat.land_eq] at h
    simp only [step,Nat.land_eq,h,Bool.cond_false,Nat.xor_eq]
    rw [Nat.and_xor_distrib_left,show R &&& M=R from hR,Nat.xor_comm]
  · simp only [Nat.land_eq] at h
    simp only [step,Nat.land_eq,h,Bool.cond_true,Nat.xor_eq,Nat.xor_zero]

theorem step_mask {M R : ℕ} (hR : Nat.land R M=R) (X P : ℕ) :
    Nat.land (step R X P) M=step R X P := by
  rw [step_eq hR]
  simp only [Nat.land_eq]
  rw [Nat.and_assoc,Nat.and_comm _ M,←Nat.and_assoc]
  exact congrArg (fun z=>z &&& (Nat.xor X (cond (Nat.beq (Nat.land P 1) 1) 0 M))) hR

def stream (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, R => Nat.land R M
  | E+1, X, P, R =>
      cond (Nat.beq R 0) 0
        (stream M E (Nat.shiftRight X 1) (Nat.shiftRight P 1) (step R X P))

theorem stream_eq (M E X P R : ℕ) (hR : Nat.land R M=R) :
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
      rw [stream,hh,Bool.cond_false,ih _ _ _ (step_mask hR X P),
        step_eq hR,matchMask_succ]
      simp only [Nat.land_eq,Nat.and_assoc]

def matchFast (M E X P : ℕ) : ℕ := stream M E X P M

theorem matchFast_eq (M E X P : ℕ) :
    matchFast M E X P=matchMask M E X P := by
  rw [matchFast,stream_eq M E X P M (by simp [Nat.land_eq]),
    CollatzConjecture.StreamingMatch.mask_fix]

theorem testBit_matchFast {L M : ℕ} (hM : M=2^L-1) (E X P i : ℕ) :
    (matchFast M E X P).testBit i=true ↔
      i<L ∧ ∀ b<E, X.testBit (i+b)=P.testBit b := by
  rw [matchFast_eq]
  exact testBit_matchMask hM E X P i

end CollatzConjecture.SparseStreamingMatch
#print axioms CollatzConjecture.SparseStreamingMatch.matchFast_eq
#print axioms CollatzConjecture.SparseStreamingMatch.testBit_matchFast
