import Mathlib

namespace CollatzConjecture.CdfExpectationEmber10

/-- Finite cumulative distribution function: `cdf a k = ∑ v < k + 1, a v`,
the finite-support analogue of `P(v ≤ k)`. -/
def cdf (a : ℕ → ℚ) (k : ℕ) : ℚ := ∑ v ∈ Finset.range (k + 1), a v

/-- Finite CDF truncation identity: for any `a : ℕ → ℚ` and any `N`,
the truncated CDF sum `∑ k < N, cdf a k / ((k+1)(k+2))` equals the
truncated expectation `∑ v < N, a v / (v+1)` minus the tail correction
`(∑ v < N, a v) / (N+1)`. -/
theorem cdf_identity (a : ℕ → ℚ) (N : ℕ) :
    (∑ k ∈ Finset.range N, cdf a k / ((k + 1) * (k + 2)))
      = (∑ v ∈ Finset.range N, a v / (v + 1))
        - (∑ v ∈ Finset.range N, a v) / (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hcd : cdf a N = (∑ v ∈ Finset.range N, a v) + a N :=
      Finset.sum_range_succ a N
    rw [hcd]
    have h1 : ((N : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((N : ℚ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Telescoping sum: `∑ k ∈ [K, N), 1/((k+1)(k+2)) = 1/(K+1) - 1/(N+1)`. -/
theorem telescope_Ico {K N : ℕ} (h : K ≤ N) :
    (∑ k ∈ Finset.Ico K N, (1 : ℚ) / ((k + 1) * (k + 2)))
      = 1 / (K + 1) - 1 / (N + 1) := by
  have hterm : ∀ k : ℕ, (1 : ℚ) / ((k + 1) * (k + 2))
      = 1 / (k + 1) - 1 / (k + 2) := by
    intro k
    have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℚ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  have htel : ∀ M : ℕ, (∑ k ∈ Finset.range M, ((1 : ℚ) / (k + 1) - 1 / (k + 2)))
      = 1 - 1 / ((M : ℚ) + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : ((M : ℚ) + 1) ≠ 0 := by positivity
      have h2 : ((M : ℚ) + 2) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_Ico_eq_sub _ h,
    htel N, htel K]
  ring

/-- CDF truncation tail bound: for a nonnegative finitely supported
`a` on `range N` with total mass `1`, and any `K < N`,
`q = ∑ v < N, a v / (v+1)` satisfies
`q ≥ ∑ k < K, cdf a k / ((k+1)(k+2)) + cdf a K / (K+1)`. -/
theorem cdf_tail_bound {a : ℕ → ℚ} (ha : ∀ v, 0 ≤ a v) {N K : ℕ} (hK : K < N)
    (h1 : ∑ v ∈ Finset.range N, a v = 1) :
    (∑ k ∈ Finset.range K, cdf a k / ((k + 1) * (k + 2))) + cdf a K / (K + 1)
      ≤ ∑ v ∈ Finset.range N, a v / (v + 1) := by
  have hid := cdf_identity a N
  rw [h1] at hid
  have hsplit : (∑ k ∈ Finset.range N, cdf a k / ((k + 1) * (k + 2)))
      = (∑ k ∈ Finset.range K, cdf a k / ((k + 1) * (k + 2)))
        + ∑ k ∈ Finset.Ico K N, cdf a k / ((k + 1) * (k + 2)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hK.le]
  rw [hsplit] at hid
  have hmono : ∀ k ∈ Finset.Ico K N, cdf a K ≤ cdf a k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    unfold cdf
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      simp only [Finset.mem_range] at hv ⊢
      omega
    · intro v _ _
      exact ha v
  have hterm : ∀ k ∈ Finset.Ico K N,
      cdf a K / ((k + 1) * (k + 2)) ≤ cdf a k / ((k + 1) * (k + 2)) := by
    intro k hk
    gcongr
    exact hmono k hk
  have hsumge : cdf a K * (∑ k ∈ Finset.Ico K N, (1 : ℚ) / ((k + 1) * (k + 2)))
      ≤ ∑ k ∈ Finset.Ico K N, cdf a k / ((k + 1) * (k + 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [mul_one_div]
    exact hterm k hk
  rw [telescope_Ico hK.le] at hsumge
  have hAK1 : cdf a K ≤ 1 := by
    rw [← h1]
    unfold cdf
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      simp only [Finset.mem_range] at hv ⊢
      omega
    · intro v _ _
      exact ha v
  have htail : cdf a K / ((N : ℚ) + 1) ≤ 1 / ((N : ℚ) + 1) := by
    gcongr
  have hAKmul : cdf a K * (1 / ((K : ℚ) + 1) - 1 / ((N : ℚ) + 1))
      = cdf a K / ((K : ℚ) + 1) - cdf a K / ((N : ℚ) + 1) := by
    rw [mul_sub, mul_one_div, mul_one_div]
  rw [hAKmul] at hsumge
  linarith [hid, hsumge, htail]

/-- Single-K bound: `q ≥ cdf a K / (K+1)`, by dropping the nonnegative
initial CDF sum from `cdf_tail_bound`. -/
theorem cdf_single_bound {a : ℕ → ℚ} (ha : ∀ v, 0 ≤ a v) {N K : ℕ} (hK : K < N)
    (h1 : ∑ v ∈ Finset.range N, a v = 1) :
    cdf a K / (K + 1) ≤ ∑ v ∈ Finset.range N, a v / (v + 1) := by
  have h := cdf_tail_bound ha hK h1
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range K, cdf a k / ((k + 1) * (k + 2)) := by
    apply Finset.sum_nonneg
    intro k _
    apply div_nonneg
    · show (0 : ℚ) ≤ ∑ v ∈ Finset.range (k + 1), a v
      exact Finset.sum_nonneg fun v _ => ha v
    · positivity
  linarith

/-- Sharpness of the single-K bound: the point mass at `K` attains
equality `q = cdf a K / (K+1)`. -/
theorem cdf_single_sharp (K : ℕ) :
    ∃ a : ℕ → ℚ, (∀ v, 0 ≤ a v) ∧ (∑ v ∈ Finset.range (K + 1), a v = 1)
      ∧ (∑ v ∈ Finset.range (K + 1), a v / (v + 1)) = cdf a K / (K + 1) := by
  refine ⟨fun v => if v = K then 1 else 0, fun v => by
    show (0 : ℚ) ≤ (if v = K then (1 : ℚ) else 0)
    split_ifs <;> norm_num, ?_, ?_⟩
  · simp [Finset.sum_ite_eq', Finset.mem_range]
  · have h1 : (∑ v ∈ Finset.range (K + 1),
        (if v = K then (1 : ℚ) else 0) / (v + 1)) = 1 / (K + 1) := by
      calc (∑ v ∈ Finset.range (K + 1), (if v = K then (1 : ℚ) else 0) / (v + 1))
          = (if K = K then (1 : ℚ) else 0) / (K + 1) := by
            apply Finset.sum_eq_single
            · intro v _ hvK
              simp [hvK]
            · intro hnotmem
              exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self K)) hnotmem
        _ = 1 / (K + 1) := by simp
    rw [h1]
    unfold cdf
    simp [Finset.sum_ite_eq', Finset.mem_range]

end CollatzConjecture.CdfExpectationEmber10
