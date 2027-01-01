import Collatz.Community.Ledger.QBMeasureLevelBoundStage29

/- [lean-e] Q(B) stage 30: exact iff characterisation of the
level-set cardinalities of the explicit 6-piece qbM on [1, 3/2],
assembling the stage 28 exact values by trichotomy on the level y
against the minimum 245/1296, the endpoint value 30307/157464 and
the maximum 7229/34992: ncard = 0 iff y is outside
[245/1296, 7229/34992], ncard = 1 iff y is the minimum or the
maximum, ncard = 2 iff y lies strictly between minimum and
endpoint or strictly between endpoint and maximum, and ncard = 3
iff y is the endpoint value.  M wrappers keep the M = qbM
identification as an explicit hypothesis; it is NOT established
here.  Window enumeration and Collatz dynamics are NOT
established.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_level_ncard_classify (y : ℝ) :
    (y ∉ Set.Icc (245 / 1296 : ℝ) (7229 / 34992) ∧
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 0) ∨
    (y = 245 / 1296 ∧
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 1) ∨
    (y ∈ Set.Ioo (245 / 1296 : ℝ) (30307 / 157464) ∧
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 2) ∨
    (y = 30307 / 157464 ∧
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 3) ∨
    (y ∈ Set.Ioo (30307 / 157464 : ℝ) (7229 / 34992) ∧
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 2) ∨
    (y = 7229 / 34992 ∧
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 1) := by
  by_cases h1 : y < 245 / 1296
  · left
    constructor
    · simp only [Set.mem_Icc, not_and]
      intro h
      linarith
    · apply qbM_level_ncard_eq_zero_of_not_mem
      simp only [Set.mem_Icc, not_and]
      intro h
      linarith
  · by_cases h2 : y = 245 / 1296
    · right; left
      exact ⟨h2, by rw [h2]; exact qbM_level_min_ncard⟩
    · by_cases h3 : y < 30307 / 157464
      · right; right; left
        have hmem : y ∈ Set.Ioo (245 / 1296 : ℝ) (30307 / 157464) :=
          ⟨lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2), h3⟩
        exact ⟨hmem, qbM_level_ncard_of_mem_Ioo_min_endpoint hmem⟩
      · by_cases h4 : y = 30307 / 157464
        · right; right; right; left
          exact ⟨h4, by rw [h4]; exact qbM_level_endpoint_ncard⟩
        · by_cases h5 : y < 7229 / 34992
          · right; right; right; right; left
            have hmem : y ∈ Set.Ioo (30307 / 157464 : ℝ) (7229 / 34992) :=
              ⟨lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm h4), h5⟩
            exact ⟨hmem, qbM_level_ncard_of_mem_Ioo_endpoint_max hmem⟩
          · by_cases h6 : y = 7229 / 34992
            · right; right; right; right; right
              exact ⟨h6, by rw [h6]; exact qbM_level_max_ncard⟩
            · left
              have hgt : 7229 / 34992 < y :=
                lt_of_le_of_ne (le_of_not_gt h5) (Ne.symm h6)
              constructor
              · simp only [Set.mem_Icc, not_and]
                intro _
                linarith
              · apply qbM_level_ncard_eq_zero_of_not_mem
                simp only [Set.mem_Icc, not_and]
                intro _
                linarith

theorem qbM_level_ncard_eq_zero_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 0 ↔
      y ∉ Set.Icc (245 / 1296 : ℝ) (7229 / 34992) := by
  constructor
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨h', -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
    · exact h'
    all_goals omega
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
    · exact h'
    · exact absurd ⟨le_of_eq h'.symm, by rw [h']; norm_num⟩ h
    · exact absurd ⟨le_of_lt h'.1, by linarith [h'.2]⟩ h
    · exact absurd ⟨by rw [h']; norm_num, by rw [h']; norm_num⟩ h
    · exact absurd ⟨by linarith [h'.1], le_of_lt h'.2⟩ h
    · exact absurd ⟨by rw [h']; norm_num, le_of_eq h'⟩ h

theorem qbM_level_ncard_eq_one_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 1 ↔
      y = 245 / 1296 ∨ y = 7229 / 34992 := by
  constructor
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨-, h'⟩ | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨h', -⟩
    · omega
    · exact Or.inl h'
    · omega
    · omega
    · omega
    · exact Or.inr h'
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩
    · rcases h with rfl | rfl
      · exact absurd ⟨le_refl _, by norm_num⟩ h'
      · exact absurd ⟨by norm_num, le_refl _⟩ h'
    · exact h'
    · rcases h with h1 | h1 <;> linarith [h'.1, h'.2]
    · rcases h with h1 | h1 <;> rw [h'] at h1 <;> norm_num at h1
    · rcases h with h1 | h1 <;> linarith [h'.1, h'.2]
    · exact h'

theorem qbM_level_ncard_eq_two_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 2 ↔
      y ∈ Set.Ioo (245 / 1296 : ℝ) (30307 / 157464) ∨
      y ∈ Set.Ioo (30307 / 157464 : ℝ) (7229 / 34992) := by
  constructor
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩ | ⟨-, h'⟩
    · omega
    · omega
    · exact Or.inl h'
    · omega
    · exact Or.inr h'
    · omega
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩
    · rcases h with h1 | h1
      · exact absurd ⟨le_of_lt h1.1, by linarith [h1.2]⟩ h'
      · exact absurd ⟨by linarith [h1.1], le_of_lt h1.2⟩ h'
    · rcases h with h1 | h1 <;> rw [h'] at h1
      · linarith [h1.1]
      · linarith [h1.1]
    · exact h'
    · rcases h with h1 | h1 <;> rw [h'] at h1
      · linarith [h1.2]
      · linarith [h1.1]
    · exact h'
    · rcases h with h1 | h1 <;> rw [h'] at h1
      · linarith [h1.2]
      · linarith [h1.2]

theorem qbM_level_ncard_eq_three_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 3 ↔
      y = 30307 / 157464 := by
  constructor
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
    · omega
    · omega
    · omega
    · exact h'
    · omega
    · omega
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩
    · exact absurd ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩ h'
    · rw [h] at h'; norm_num at h'
    · rw [h] at h'; linarith [h'.2]
    · exact h'
    · rw [h] at h'; linarith [h'.1]
    · rw [h] at h'; norm_num at h'

theorem M_level_ncard_eq_zero_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard = 0 ↔
      y ∉ Set.Icc (245 / 1296 : ℝ) (7229 / 34992) := by
  rw [M_level_set_eq_qbM_of_eq_qbM hM y]
  exact qbM_level_ncard_eq_zero_iff y

theorem M_level_ncard_eq_one_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard = 1 ↔
      y = 245 / 1296 ∨ y = 7229 / 34992 := by
  rw [M_level_set_eq_qbM_of_eq_qbM hM y]
  exact qbM_level_ncard_eq_one_iff y

theorem M_level_ncard_eq_two_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard = 2 ↔
      y ∈ Set.Ioo (245 / 1296 : ℝ) (30307 / 157464) ∨
      y ∈ Set.Ioo (30307 / 157464 : ℝ) (7229 / 34992) := by
  rw [M_level_set_eq_qbM_of_eq_qbM hM y]
  exact qbM_level_ncard_eq_two_iff y

theorem M_level_ncard_eq_three_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard = 3 ↔
      y = 30307 / 157464 := by
  rw [M_level_set_eq_qbM_of_eq_qbM hM y]
  exact qbM_level_ncard_eq_three_iff y

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_classify
#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_eq_zero_iff
#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_eq_one_iff
#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_eq_two_iff
#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_eq_three_iff
#print axioms CollatzConjecture.QBMeasure.M_level_ncard_eq_zero_iff_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_level_ncard_eq_one_iff_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_level_ncard_eq_two_iff_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_level_ncard_eq_three_iff_of_eq_qbM
