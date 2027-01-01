import Collatz.Community.Ledger.ConvexExpWeightPairedSum
import Mathlib.Tactic

open Set intervalIntegral

namespace CollatzConjecture.ConvexExpWeightPairedSum

theorem weightNat_nonneg_of_nonneg {o : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ weightNat o x := by
  unfold weightNat
  positivity

/-- The point of the `k`-th pair selected by `b`: offset `0` or `2`. -/
noncomputable def pairPoint (m0 : ℝ) (p : ℕ × Bool) : ℝ :=
  m0 + 6 * p.1 + (if p.2 then 2 else 0)

/-- Complete-pair sum rewritten as a sum over pair indices. -/
theorem paired_sum_eq_sum_product {o : ℕ} {m0 : ℝ} (K : ℕ) :
    (∑ k ∈ Finset.range K,
        (weightNat o (m0 + 6 * k) + weightNat o (m0 + 6 * k + 2)))
      = ∑ p ∈ Finset.range K ×ˢ Finset.univ, weightNat o (pairPoint m0 p) := by
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k _
  simp [pairPoint]
  ring

/-- Arbitrary sub-sum / partial-final-pair adapter, `m0 > 2`:
any subset `A` of the first `K` pairs (in particular the pairs and
possibly one unpaired point below any cutoff `t`) is bounded by the
complete-pair integral bound, with no extra last-pair term, since the
weight is nonnegative. -/
theorem subsum_le_integral {o : ℕ} (ho : 2 ≤ o) {m0 : ℝ} (hm0 : 2 < m0)
    (K : ℕ) {A : Finset (ℕ × Bool)}
    (hA : A ⊆ Finset.range K ×ˢ Finset.univ) :
    ∑ p ∈ A, weightNat o (pairPoint m0 p)
      ≤ (1 / 3) * ∫ x in (m0 - 2)..(m0 + 6 * K - 2), weightNat o x := by
  refine le_trans ?_ (paired_sum_le_integral ho hm0 K)
  rw [paired_sum_eq_sum_product]
  apply Finset.sum_le_sum_of_subset_of_nonneg hA
  intro p _ _
  apply weightNat_nonneg_of_nonneg
  unfold pairPoint
  have hk : (0 : ℝ) ≤ 6 * p.1 := by positivity
  split <;> linarith

/-- Explicit last-pair form: complete pairs plus one unpaired point. -/
theorem paired_sum_add_single_le {o : ℕ} (ho : 2 ≤ o) {m0 : ℝ} (hm0 : 2 < m0)
    (K : ℕ) :
    (∑ k ∈ Finset.range K,
        (weightNat o (m0 + 6 * k) + weightNat o (m0 + 6 * k + 2)))
      + weightNat o (m0 + 6 * K)
      ≤ ((1 / 3) * ∫ x in (m0 - 2)..(m0 + 6 * K - 2), weightNat o x)
        + weightNat o (m0 + 6 * K) :=
  add_le_add (paired_sum_le_integral ho hm0 K) le_rfl

/-- Small starting pair `0 < m0 ≤ 2`: the first pair is kept as an
explicit term and the remaining complete pairs tile from `m0 + 6 > 2`. -/
theorem paired_sum_small_le {o : ℕ} (ho : 2 ≤ o) {m0 : ℝ}
    (hm0 : 0 < m0) (hm02 : m0 ≤ 2) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K,
        (weightNat o (m0 + 6 * k) + weightNat o (m0 + 6 * k + 2))
      ≤ (weightNat o m0 + weightNat o (m0 + 2))
        + (1 / 3) * ∫ x in (m0 + 4)..(m0 + 6 * K - 2), weightNat o x := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have htail := paired_sum_le_integral ho (m0 := m0 + 6) (by linarith) K'
  have hsum : (∑ k ∈ Finset.range K',
        (weightNat o (m0 + 6 * ((k + 1 : ℕ) : ℝ)) + weightNat o (m0 + 6 * ((k + 1 : ℕ) : ℝ) + 2)))
      = ∑ k ∈ Finset.range K',
        (weightNat o ((m0 + 6) + 6 * k) + weightNat o ((m0 + 6) + 6 * k + 2)) := by
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring_nf
  rw [hsum]
  have e1 : m0 + 6 - 2 = m0 + 4 := by ring
  have e2 : m0 + 6 + 6 * (K' : ℝ) - 2 = m0 + 6 * ((K' + 1 : ℕ) : ℝ) - 2 := by
    push_cast
    ring
  rw [e1, e2] at htail
  simp only [Nat.cast_zero, mul_zero, add_zero]
  linarith [htail]

/-- Small starting pair, arbitrary sub-sum / partial final pair:
any subset of the first `K ≥ 1` pairs is bounded by the explicit
first pair plus the tiled integral from `m0 + 4`. -/
theorem subsum_small_le {o : ℕ} (ho : 2 ≤ o) {m0 : ℝ}
    (hm0 : 0 < m0) (hm02 : m0 ≤ 2) {K : ℕ} (hK : 1 ≤ K)
    {A : Finset (ℕ × Bool)}
    (hA : A ⊆ Finset.range K ×ˢ Finset.univ) :
    ∑ p ∈ A, weightNat o (pairPoint m0 p)
      ≤ (weightNat o m0 + weightNat o (m0 + 2))
        + (1 / 3) * ∫ x in (m0 + 4)..(m0 + 6 * K - 2), weightNat o x := by
  refine le_trans ?_ (paired_sum_small_le ho hm0 hm02 hK)
  rw [paired_sum_eq_sum_product]
  apply Finset.sum_le_sum_of_subset_of_nonneg hA
  intro p _ _
  apply weightNat_nonneg_of_nonneg
  unfold pairPoint
  have hk : (0 : ℝ) ≤ 6 * p.1 := by positivity
  split <;> linarith

#print axioms subsum_le_integral
#print axioms paired_sum_small_le
#print axioms subsum_small_le

end CollatzConjecture.ConvexExpWeightPairedSum
