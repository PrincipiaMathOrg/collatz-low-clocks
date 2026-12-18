import Mathlib.Tactic

namespace CollatzConjecture.FiniteKCountermodelBand

/-- Residue class modulo `3^(Q-1)` with representative `r`. -/
def A (Q r : ℕ) : Set ℕ := {n | n % 3 ^ (Q - 1) = r}

theorem countermodel_disjoint {Q r s : ℕ} (hrs : r ≠ s) :
    Disjoint (A Q r) (A Q s) := by
  rw [Set.disjoint_left]
  intro n hn hn'
  exact hrs (hn.symm.trans hn')

theorem countermodel_meets_range {K Q r : ℕ}
    (hrK : r < K) (hK : K ≤ 3 ^ (Q - 1)) :
    (Finset.range K).filter (fun n => n % 3 ^ (Q - 1) = r) = {r} := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hnK, hnmod⟩
    have hnM : n < 3 ^ (Q - 1) := lt_of_lt_of_le hnK hK
    rwa [Nat.mod_eq_of_lt hnM] at hnmod
  · intro hn
    subst hn
    refine ⟨hrK, ?_⟩
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hrK hK)

theorem countermodel_union_range {K Q : ℕ} (hK : K ≤ 3 ^ (Q - 1)) :
    (⋃ r ∈ Finset.range K, A Q r) ∩ (Finset.range K : Set ℕ)
      = (Finset.range K : Set ℕ) := by
  ext n
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe,
    Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨-, hnK⟩
    exact hnK
  · intro hnK
    refine ⟨⟨n, hnK, ?_⟩, hnK⟩
    show n ∈ A Q n
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hnK hK)

theorem countermodel_weight (K Q : ℕ) :
    ∑ _r ∈ Finset.range K, (1 / (3 : ℝ) ^ (Q - 1))
      = K / (3 : ℝ) ^ (Q - 1) := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem countermodel_L_bound (r : ℕ) : 1 ≤ 328 + 1152 * r := by omega

/-- Corollary: reciprocal-period weight can be `≤ 158/√R`
while the finite count ratio is exactly `1`; density plus
interval data alone therefore cannot price the finite cap. -/
theorem countermodel_corollary {K Q : ℕ} {R : ℝ} (hK : 1 ≤ K)
    (hweight : (K : ℝ) / (3 : ℝ) ^ (Q - 1) ≤ 158 / Real.sqrt R) :
    (∑ _r ∈ Finset.range K, (1 / (3 : ℝ) ^ (Q - 1)))
        ≤ 158 / Real.sqrt R
      ∧ (K : ℝ) / K = 1 := by
  refine ⟨?_, by field_simp⟩
  rwa [countermodel_weight]

/-- Narrow band count bound: if every `δ i` satisfies
`3 ≤ 3^M * δ i` (i.e. `δ i ≥ 3^(1-M)`) and `∑ δ ≤ D`,
then `|I| ≤ D * 3^(M-1)`. -/
theorem band_count_bound {ι : Type*} (I : Finset ι) (δ : ι → ℝ)
    {D : ℝ} {m M : ℕ} (hmM : m < M)
    (hδ : ∀ i ∈ I, (3 : ℝ) ≤ (3 : ℝ) ^ M * δ i)
    (hsum : ∑ i ∈ I, δ i ≤ D) :
    (I.card : ℝ) ≤ D * (3 : ℝ) ^ (M - 1) := by
  have hM : 1 ≤ M := by omega
  have hcard : (I.card : ℝ) * 3 ≤ (3 : ℝ) ^ M * D := by
    calc (I.card : ℝ) * 3
        = ∑ _i ∈ I, (3 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I, (3 : ℝ) ^ M * δ i :=
          Finset.sum_le_sum hδ
      _ = (3 : ℝ) ^ M * ∑ i ∈ I, δ i := by
          rw [Finset.mul_sum]
      _ ≤ (3 : ℝ) ^ M * D :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  have hsplit : (3 : ℝ) ^ M = 3 * (3 : ℝ) ^ (M - 1) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rw [hsplit] at hcard
  have hcard' : (I.card : ℝ) * 3 ≤ (D * (3 : ℝ) ^ (M - 1)) * 3 := by
    linarith [hcard]
  linarith [hcard']

end CollatzConjecture.FiniteKCountermodelBand
