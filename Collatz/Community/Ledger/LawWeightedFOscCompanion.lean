import Mathlib
import Collatz.Community.Ledger.LawWeightedFOsc

/-! LawWeightedFOsc companion (delegate lean-2226ced3a9a8, from
lean-5dbb7acbbfed). Every law weight is a weighted average of row TVs,
hence at most the sup row TV; and geometric oscillation decay turns
the finite law-weighted sum into a horizon-free eps*C/(1-r) centre
bound. Consumer thinking-g a178 FOsc centre pricing.
Persistence is NOT established. -/

namespace CollatzConjecture.LawWeightedFOscCompanion

open Finset CollatzConjecture.LawWeightedFOsc

variable {n : ℕ} [Nonempty (Fin n)]

/-- Every law weight is at most the sup row TV. -/
theorem weight_le_sup_tv {mu : Fin n → ℝ} {P Q : Fin n → Fin n → ℝ}
    (hmu : IsProb mu) (hP : RowStochastic P) (m j : ℕ) :
    weight mu P Q m j ≤
      Finset.univ.sup' ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩
        (tv P Q) := by
  set S := Finset.univ.sup' ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩
    (tv P Q) with hS
  have hprob : IsProb (leftPow mu P (m - 1 - j)) :=
    isProb_leftPow hmu hP _
  calc weight mu P Q m j
      = ∑ i, leftPow mu P (m - 1 - j) i * tv P Q i := rfl
    _ ≤ ∑ i, leftPow mu P (m - 1 - j) i * S := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (tv P Q) (Finset.mem_univ i)) (hprob.1 i)
    _ = S := by
        rw [← Finset.sum_mul, hprob.2, one_mul]

/-- Finite geometric sum bound, horizon-free. -/
theorem geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, r ^ j ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ hpos]
  have h := geom_sum_mul r m
  have hpow : 0 ≤ r ^ m := pow_nonneg hr0 m
  have h2 : (∑ j ∈ Finset.range m, r ^ j) * (1 - r) = 1 - r ^ m := by
    linarith [h]
  linarith [h2, hpow]

/-- Geometric oscillation decay gives a horizon-free centre bound. -/
theorem geometric_centre_bound {P Q : Fin n → Fin n → ℝ} (f : Fin n → ℝ)
    (hP : RowStochastic P) (hQ : RowStochastic Q)
    (m : ℕ) (mu : Fin n → ℝ) (hmu : IsProb mu)
    {eps C r : ℝ} (heps : 0 ≤ eps) (hC : 0 ≤ C)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hw : ∀ j, j < m → weight mu P Q m j ≤ eps)
    (hosc : ∀ j, osc (rightPow Q f j) ≤ C * r ^ j) :
    |pairing mu (rightPow P f m) - pairing mu (rightPow Q f m)| ≤
      eps * C / (1 - r) := by
  calc |pairing mu (rightPow P f m) - pairing mu (rightPow Q f m)|
      ≤ ∑ j ∈ Finset.range m, weight mu P Q m j * osc (rightPow Q f j) :=
        law_weighted_centre_bound f hP hQ m mu hmu
    _ ≤ ∑ j ∈ Finset.range m, eps * (C * r ^ j) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul (hw j (Finset.mem_range.mp hj)) (hosc j)
          (osc_nonneg _) heps
    _ = eps * C * ∑ j ∈ Finset.range m, r ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ ≤ eps * C * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left (geom_sum_le hr0 hr1 m)
          (mul_nonneg heps hC)
    _ = eps * C / (1 - r) := by ring

end CollatzConjecture.LawWeightedFOscCompanion
