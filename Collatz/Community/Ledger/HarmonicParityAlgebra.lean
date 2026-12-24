import Mathlib

/-!
# Harmonic parity identity, part (i) (lean-cc2e83317925, n-d576d3d013)

With `P + Q = 1` and branch probability `pr = P` if `b = 1`, `Q` if `b = 0`:
`pr (b - P) = P Q (2b - 1)`; and for `b = a xor ε`, `2b - 1 = (2a - 1)(-1)^ε`.
-/

namespace CollatzConjecture.HarmonicParityAlgebra


theorem pr_mul (P Q : ℝ) (hPQ : P + Q = 1) (b : Bool) :
    (if b then P else Q) * ((b.toNat : ℝ) - P) = P * Q * (2 * b.toNat - 1) := by
  have hQ : Q = 1 - P := by linarith
  subst hQ
  cases b <;> simp <;> ring

theorem two_mul_xor_sub_one (a ε : Bool) :
    (2 * ((xor a ε).toNat : ℝ) - 1) = (2 * (a.toNat : ℝ) - 1) * (-1) ^ ε.toNat := by
  cases a <;> cases ε <;> norm_num

/-- Combined form used for the branch sums: `pr (b - P) = P Q (2a - 1)(-1)^ε`. -/
theorem pr_mul_xor (P Q : ℝ) (hPQ : P + Q = 1) (a ε : Bool) :
    (if xor a ε then P else Q) * (((xor a ε).toNat : ℝ) - P) =
      P * Q * ((2 * (a.toNat : ℝ) - 1) * (-1) ^ ε.toNat) := by
  rw [pr_mul P Q hPQ, two_mul_xor_sub_one]

/-- (ii) core: summed over any finite family of weighted states, the branch sum
`∑ wt·h·pr·(b - P)` equals `PQ ∑ (2a - 1)·wt·(-1)^ε·h`. -/
theorem branch_sum {ι : Type*} (s : Finset ι) (P Q : ℝ) (hPQ : P + Q = 1)
    (a ε : ι → Bool) (wt h : ι → ℝ) :
    ∑ x ∈ s, wt x * h x * ((if xor (a x) (ε x) then P else Q) *
        (((xor (a x) (ε x)).toNat : ℝ) - P)) =
      P * Q * ∑ x ∈ s, (2 * ((a x).toNat : ℝ) - 1) * (wt x * (-1) ^ (ε x).toNat * h x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pr_mul_xor P Q hPQ]
  ring

end CollatzConjecture.HarmonicParityAlgebra
