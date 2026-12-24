import Collatz.Community.Ledger.Mersenne9013TwoGate
import Collatz.Community.Ledger.OneFamilyResidual
import Mathlib.Data.Nat.Log

/-! The strict two-gate comparison removes a named, decidable subfamily from the original sparse callback. -/

namespace CollatzConjecture.Mersenne9013TwoGateResidual
open OneFamilyResidual

private def inputExponent (B : ℕ) : ℕ :=
  Nat.log2 ((B+134)/144)

private def growth : ℕ := 3188646*3^25

private def inputIndex (B : ℕ) : ℕ :=
  (inputExponent B - Mersenne9013TwoGate.exponent 0)/growth

/-- Recognize the certified family by reading the candidate exponent and checking the parent. -/
def Covered (B : ℕ) : Prop :=
  Mersenne9013TwoGate.exponent 0 ≤ inputExponent B ∧
    Mersenne9013TwoGate.B (inputIndex B) = B

instance (B : ℕ) : Decidable (Covered B) := by
  unfold Covered
  infer_instance

def Residual (B : ℕ) : Prop := ¬ Covered B

instance (B : ℕ) : Decidable (Residual B) := by
  unfold Residual
  infer_instance

private theorem exponent_affine (z : ℕ) :
    Mersenne9013TwoGate.exponent z = Mersenne9013TwoGate.exponent 0 + growth*z := by
  unfold Mersenne9013TwoGate.exponent Mersenne9013TwoGate.param growth
  ring

private theorem log_parent (z : ℕ) :
    inputExponent (Mersenne9013TwoGate.B z) = Mersenne9013TwoGate.exponent z := by
  have hx : 0 < Mersenne9013TwoGate.X z := by
    rw [Mersenne9013TwoGate.X_power]
    positivity
  have recovers : Mersenne9013TwoGate.B z+134 = 144*Mersenne9013TwoGate.X z := by
    unfold Mersenne9013TwoGate.B
    omega
  unfold inputExponent
  rw [recovers, Nat.mul_div_cancel_left _ (by decide : 0 < 144), Mersenne9013TwoGate.X_power]
  rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < (2 : ℕ))]

private theorem index_parent (z : ℕ) : inputIndex (Mersenne9013TwoGate.B z) = z := by
  unfold inputIndex
  rw [log_parent, exponent_affine, Nat.add_sub_cancel_left]
  exact Nat.mul_div_cancel_left z (by decide : 0 < growth)

theorem covers_parent (z : ℕ) : Covered (Mersenne9013TwoGate.B z) := by
  unfold Covered
  refine ⟨?_, by rw [index_parent]⟩
  rw [log_parent, exponent_affine z]
  omega

theorem covered_iff (B : ℕ) : Covered B ↔ ∃ z, Mersenne9013TwoGate.B z = B := by
  constructor
  · intro covered
    exact ⟨inputIndex B, covered.2⟩
  · rintro ⟨z, rfl⟩
    exact covers_parent z

theorem outside_step : StepOn (fun B => ¬ Residual B) := by
  intro P hp B _ _ off below
  have covered : Covered B := by
    by_contra hn
    exact off hn
  obtain ⟨z, rfl⟩ := (covered_iff B).mp covered
  exact Mersenne9013TwoGate.comparison z hp below

/-- There are genuinely sparse removed parents above every bound. -/
theorem cofinal_removed (N : ℕ) :
    ∃ B > N, TriplingMersenneSupport.S B ∧ ¬ Residual B := by
  have lt_pow : ∀ n : ℕ, n < (2:ℕ)^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega
  have exp_ge : N ≤ Mersenne9013TwoGate.exponent N := by
    unfold Mersenne9013TwoGate.exponent Mersenne9013TwoGate.param
    rw [show (3:ℕ)^25 = 847288609443 by decide +kernel]
    omega
  have bigger : N < Mersenne9013TwoGate.X N := by
    rw [Mersenne9013TwoGate.X_power]
    exact exp_ge.trans_lt (lt_pow _)
  refine ⟨Mersenne9013TwoGate.B N, ?_, Mersenne9013TwoGate.B_sparse N, ?_⟩
  · unfold Mersenne9013TwoGate.B
    omega
  · exact fun hr => hr (covers_parent N)

/-- The unresolved comparison after removing this certified family is equivalent to Collatz. -/
theorem residual_iff :
    (∀ n, 0 < n → ReachesOne n) ↔ StepOn Residual :=
  collatz_iff_stepOn_residual outside_step

#print axioms cofinal_removed
#print axioms residual_iff

end CollatzConjecture.Mersenne9013TwoGateResidual
