import Mathlib.Tactic

/-!
# D48 residual Kraft closure criteria (abstract form)

Part `lean-20ae64d94ac4`.  Per-seed recurrence and Kraft closure
criteria with explicit hypotheses; seed identification remains.
-/

namespace CollatzConjecture.D48KraftClosure

open Finset

/-- Kraft sum of a finite family of depths. -/
def kraft (s : Finset ℕ) (depth : ℕ → ℕ) : ℚ :=
  ∑ i ∈ s, (1 : ℚ) / 2 ^ depth i

theorem kraft_nonneg (s : Finset ℕ) (depth : ℕ → ℕ) :
    0 ≤ kraft s depth := by
  unfold kraft
  apply Finset.sum_nonneg
  intro i _
  positivity

/-- Per-seed recurrence closure: if each seed's Kraft mass is
bounded by its budget and budgets sum to `≤ 1`, total Kraft
`≤ 1`. -/
theorem kraft_closure {s : Finset ℕ} {depth : ℕ → ℕ}
    {budget : ℕ → ℚ}
    (hseed : ∀ i ∈ s, (1 : ℚ) / 2 ^ depth i ≤ budget i)
    (hbudget : ∑ i ∈ s, budget i ≤ 1) :
    kraft s depth ≤ 1 := by
  unfold kraft
  exact (Finset.sum_le_sum hseed).trans hbudget

/-- Residual closure: leaves plus residual Kraft `≤ 1` when
each part is bounded. -/
theorem residual_closure {leaves residual : ℚ}
    (hleaves : leaves ≤ 1 - residual) : leaves + residual ≤ 1 := by
  linarith

/-- Recurrence step: mass at depth `d+48` is `2^{-48}` of mass
at depth `d` (D48 scaling). -/
theorem d48_scaling (d : ℕ) :
    (1 : ℚ) / 2 ^ (d + 48) = (1 / 2 ^ 48) * (1 / 2 ^ d) := by
  rw [pow_add]
  field_simp

theorem d48_factor : (2 : ℚ) ^ 48 = 281474976710656 := by norm_num

/-- Geometric tail closure: residual mass decaying by factor
`r < 1` each D48 block sums to `≤ m / (1 - r)` form, stated
cleared: `(1-r) * S ≤ m` from the finite geometric identity
hypothesis. -/
theorem tail_closure {S m r : ℚ} (hr : r < 1)
    (h : (1 - r) * S = m) (hm : m ≤ 1 - r) : S ≤ 1 := by
  have hpos : 0 < 1 - r := by linarith
  have : (1 - r) * S ≤ (1 - r) * 1 := by rw [h]; linarith
  exact le_of_mul_le_mul_left this hpos

#print axioms kraft_closure
#print axioms d48_scaling
#print axioms tail_closure

end CollatzConjecture.D48KraftClosure
