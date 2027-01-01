import Collatz.Ledger.MixedResiduesMore

/-! # Multiplicative separation at clocks up to 128

For each binary exponent it suffices to compare the two adjacent powers
of three. The ternary exponent in the resulting inequality is unrestricted.
-/
namespace CollatzConjecture.OriginalSmallClockSeparation

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Bounds at two successive powers propagate in both directions. -/
theorem of_neighbors {x v K : ℕ} (lo : K*3^v ≤ (K-1)*x)
    (hi : K*x ≤ (K-1)*3^(v+1)) (q : ℕ) :
    K*min x (3^q) ≤ (K-1)*max x (3^q) := by
  rcases le_or_gt q v with before|after
  · exact (Nat.mul_le_mul_left _ ((min_le_right ..).trans
      (Nat.pow_le_pow_right (by decide : 0 < 3) before))).trans
      (lo.trans (Nat.mul_le_mul_left _ (le_max_left ..)))
  · exact (Nat.mul_le_mul_left _ (min_le_left ..)).trans
      (hi.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right (by decide : 0 < 3) after).trans (le_max_right ..))))

private theorem adjacent (p : Fin 256) :
    let x:=2^(p.val+1)
    let v:=Nat.log 3 x
    480*3^v ≤ 479*x ∧ 480*x ≤ 479*3^(v+1) := by
  revert p
  decide +kernel

/-- This covers all binary exponents that arise from four clocks at most 128.
The coefficient 480 is optimal for an estimate of this form. -/
theorem power_gap_128 {p q : ℕ} (bound : p ≤ 256) :
    2^p=3^q ∨ 480*min (2^p) (3^q) ≤ 479*max (2^p) (3^q) := by
  cases p with
  | zero =>
    cases q with
    | zero => exact Or.inl rfl
    | succ q =>
      have three : 3 ≤ 3^(q+1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ q+1)
      right
      rw [pow_zero,min_eq_left (by omega),max_eq_right (by omega)]
      omega
  | succ p =>
    obtain ⟨lo,hi⟩:=adjacent ⟨p,by omega⟩
    exact Or.inr (of_neighbors (K:=480) lo hi q)

/-- At (84,53) the next stronger integer bound fails. -/
theorem sharp : (2:ℕ)^84 ≠ 3^53 ∧ 478*max (2^84) (3^53) < 479*min (2^84) (3^53) := by
  decide +kernel

#print axioms power_gap_128
#print axioms sharp
end CollatzConjecture.OriginalSmallClockSeparation
