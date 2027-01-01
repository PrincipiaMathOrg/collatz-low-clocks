import Collatz.Community.Ledger.QBMeasureLevelCardinalityStage28

/- [lean-e] Q(B) stage 29: uniform level bound for the explicit
6-piece qbM on [1, 3/2], assembling the stage 28 exact level-set
cardinalities by trichotomy on the level y against the minimum
245/1296, the endpoint value 30307/157464 and the maximum
7229/34992: every level set has ncard 0, 1, 2 or 3, hence ncard
at most 3, and every level set is finite.  M wrappers keep the
M = qbM identification as an explicit hypothesis; it is NOT
established here.  Window enumeration and Collatz dynamics are NOT
established.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_level_ncard_cases (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 0 ∨
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 1 ∨
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 2 ∨
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 3 := by
  by_cases h1 : y < 245 / 1296
  · left
    apply qbM_level_ncard_eq_zero_of_not_mem
    simp only [Set.mem_Icc, not_and]
    intro h
    linarith
  · by_cases h2 : y = 245 / 1296
    · right; left
      rw [h2]
      exact qbM_level_min_ncard
    · by_cases h3 : y < 30307 / 157464
      · right; right; left
        apply qbM_level_ncard_of_mem_Ioo_min_endpoint
        constructor <;> linarith [lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)]
      · by_cases h4 : y = 30307 / 157464
        · right; right; right
          rw [h4]
          exact qbM_level_endpoint_ncard
        · by_cases h5 : y < 7229 / 34992
          · right; right; left
            apply qbM_level_ncard_of_mem_Ioo_endpoint_max
            constructor <;> linarith [lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm h4)]
          · by_cases h6 : y = 7229 / 34992
            · right; left
              rw [h6]
              exact qbM_level_max_ncard
            · left
              apply qbM_level_ncard_eq_zero_of_not_mem
              simp only [Set.mem_Icc, not_and]
              intro _
              linarith [lt_of_le_of_ne (le_of_not_gt h5) (Ne.symm h6)]

theorem qbM_level_ncard_le_three (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard ≤ 3 := by
  rcases qbM_level_ncard_cases y with h | h | h | h <;> omega

theorem qbM_level_ncard_mem (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard ∈
      ({0, 1, 2, 3} : Set ℕ) := by
  rcases qbM_level_ncard_cases y with h | h | h | h <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto

theorem qbM_level_finite (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.Finite := by
  by_cases hy : y ∈ Set.Icc (245 / 1296 : ℝ) (7229 / 34992)
  · rcases qbM_level_ncard_cases y with h | h | h | h
    · -- ncard 0 inside the range: the level is attained, so the
      -- set is nonempty and finiteness follows from ncard ≤ 3
      -- together with the exact stage 28 values; rule out via
      -- the trichotomy values directly.
      by_cases h1 : y = 245 / 1296
      · rw [h1] at h
        rw [qbM_level_min_ncard] at h
        omega
      · by_cases h2 : y < 30307 / 157464
        · have h2' := qbM_level_ncard_of_mem_Ioo_min_endpoint
            (y := y) ⟨lt_of_le_of_ne hy.1 (Ne.symm h1), h2⟩
          omega
        · by_cases h3 : y = 30307 / 157464
          · rw [h3] at h
            rw [qbM_level_endpoint_ncard] at h
            omega
          · by_cases h4 : y < 7229 / 34992
            · have h4' := qbM_level_ncard_of_mem_Ioo_endpoint_max
                  (y := y)
                  ⟨lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h3), h4⟩
              omega
            · have h5 : y = 7229 / 34992 :=
                le_antisymm hy.2 (le_of_not_gt h4)
              rw [h5] at h
              rw [qbM_level_max_ncard] at h
              omega
    · exact Set.finite_of_ncard_pos (by omega)
    · exact Set.finite_of_ncard_pos (by omega)
    · exact Set.finite_of_ncard_pos (by omega)
  · have hempty : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} = ∅ := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hθ, hθy⟩
      exact hy (hθy ▸ ⟨(qbM_mem hθ.1 hθ.2).1, (qbM_mem hθ.1 hθ.2).2⟩)
    rw [hempty]
    exact Set.finite_empty

theorem M_level_set_eq_qbM_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} := by
  ext θ
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hθ, h⟩
    exact ⟨hθ, by rw [← hM θ hθ.1 hθ.2]; exact h⟩
  · rintro ⟨hθ, h⟩
    exact ⟨hθ, by rw [hM θ hθ.1 hθ.2]; exact h⟩

theorem M_level_ncard_cases_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard = 0 ∨
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard = 1 ∨
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard = 2 ∨
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard = 3 := by
  rw [M_level_set_eq_qbM_of_eq_qbM hM y]
  exact qbM_level_ncard_cases y

theorem M_level_ncard_le_three_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard ≤ 3 := by
  rw [M_level_set_eq_qbM_of_eq_qbM hM y]
  exact qbM_level_ncard_le_three y

theorem M_level_finite_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.Finite := by
  rw [M_level_set_eq_qbM_of_eq_qbM hM y]
  exact qbM_level_finite y

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_cases
#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_le_three
#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_mem
#print axioms CollatzConjecture.QBMeasure.qbM_level_finite
#print axioms CollatzConjecture.QBMeasure.M_level_set_eq_qbM_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_level_ncard_cases_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_level_ncard_le_three_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_level_finite_of_eq_qbM
