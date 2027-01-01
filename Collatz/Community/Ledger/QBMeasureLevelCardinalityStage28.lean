import Collatz.Community.Ledger.QBMeasureLevelCountStage27

/- [lean-e] Q(B) stage 28: exact level-set cardinalities for the
explicit 6-piece qbM on [1, 3/2], assembling the stage 27 level
classification with branch injectivity (stage 24) and unique
extremes (stage 22): a level outside [245/1296, 7229/34992] has no
preimage, each extreme level has exactly one, a level strictly
between the minimum and the endpoint value 30307/157464 or strictly
between the endpoint value and the maximum has exactly two, and the
endpoint level itself has exactly three.  M wrappers keep the
M = qbM identification as an explicit hypothesis; it is NOT
established here.  Window enumeration and Collatz dynamics are NOT
established.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_level_ncard_eq_zero_of_not_mem {y : ℝ}
    (hy : y ∉ Set.Icc (245 / 1296 : ℝ) (7229 / 34992)) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 0 := by
  have hempty : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} = ∅ := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hθ, hθy⟩
    exact hy (hθy ▸ ⟨(qbM_mem hθ.1 hθ.2).1, (qbM_mem hθ.1 hθ.2).2⟩)
  rw [hempty, Set.ncard_empty]

theorem qbM_level_min_ncard :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = 245 / 1296}.ncard = 1 := by
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = 245 / 1296} =
      {256 / 243} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hθ, h⟩
      exact (qbM_eq_min_iff hθ.1 hθ.2).mp h
    · intro h
      rw [h]
      exact ⟨by norm_num, qbM_at_min_join⟩
  rw [hset, Set.ncard_singleton]

theorem qbM_level_max_ncard :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = 7229 / 34992}.ncard = 1 := by
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = 7229 / 34992} =
      {32 / 27} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hθ, h⟩
      exact (qbM_eq_max_iff hθ.1 hθ.2).mp h
    · intro h
      rw [h]
      exact ⟨by norm_num, qbM_at_max_join⟩
  rw [hset, Set.ncard_singleton]

theorem qbM_level_ncard_of_mem_Ioo_min_endpoint {y : ℝ}
    (hy : y ∈ Set.Ioo (245 / 1296 : ℝ) (30307 / 157464)) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 2 := by
  obtain ⟨θ₁, θ₂, h₁, h₂, hy₁, hy₂, hne, hnone⟩ :=
    qbM_two_preimages_of_mem_Ioo_min_endpoint hy
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} = {θ₁, θ₂} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hθ, hθy⟩
      by_cases hle : θ ≤ (256 / 243 : ℝ)
      · left
        exact qbM_injOn_start_to_min ⟨hθ.1, hle⟩
          ⟨h₁.1.le, h₁.2.le⟩ (hθy.trans hy₁.symm)
      · by_cases hle2 : θ ≤ (32 / 27 : ℝ)
        · right
          exact qbM_injOn_min_to_max ⟨le_of_not_ge hle, hle2⟩
            ⟨h₂.1.le, h₂.2.le⟩ (hθy.trans hy₂.symm)
        · exact absurd hθy (hnone θ ⟨le_of_not_ge hle2, hθ.2⟩)
    · rintro (rfl | rfl)
      · exact ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, hy₁⟩
      · exact ⟨⟨by linarith [h₂.1], by linarith [h₂.2]⟩, hy₂⟩
  rw [hset, Set.ncard_pair hne]

theorem qbM_level_ncard_of_mem_Ioo_endpoint_max {y : ℝ}
    (hy : y ∈ Set.Ioo (30307 / 157464 : ℝ) (7229 / 34992)) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 2 := by
  obtain ⟨θ₁, θ₂, h₁, h₂, hy₁, hy₂, hne, hnone⟩ :=
    qbM_two_preimages_of_mem_Ioo_endpoint_max hy
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} = {θ₁, θ₂} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hθ, hθy⟩
      by_cases hle : θ ≤ (256 / 243 : ℝ)
      · exact absurd hθy (hnone θ ⟨hθ.1, hle⟩)
      · by_cases hle2 : θ ≤ (32 / 27 : ℝ)
        · left
          exact qbM_injOn_min_to_max ⟨le_of_not_ge hle, hle2⟩
            ⟨h₁.1.le, h₁.2.le⟩ (hθy.trans hy₁.symm)
        · right
          exact qbM_injOn_max_to_end ⟨le_of_not_ge hle2, hθ.2⟩
            ⟨h₂.1.le, h₂.2.le⟩ (hθy.trans hy₂.symm)
    · rintro (rfl | rfl)
      · exact ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, hy₁⟩
      · exact ⟨⟨by linarith [h₂.1], by linarith [h₂.2]⟩, hy₂⟩
  rw [hset, Set.ncard_pair hne]

theorem qbM_level_endpoint_ncard :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = 30307 / 157464}.ncard =
      3 := by
  obtain ⟨θ₀, h₀, h₀y, h₁y, h₂y, hne₁, hne₂⟩ :=
    qbM_endpoint_level_three_preimages
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) |
      qbM θ = 30307 / 157464} = {1, θ₀, 3 / 2} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hθ, hθy⟩
      by_cases hle : θ ≤ (256 / 243 : ℝ)
      · left
        exact qbM_injOn_start_to_min ⟨hθ.1, hle⟩
          ⟨le_refl 1, by norm_num⟩ (hθy.trans h₁y.symm)
      · by_cases hle2 : θ ≤ (32 / 27 : ℝ)
        · right; left
          exact qbM_injOn_min_to_max ⟨le_of_not_ge hle, hle2⟩
            ⟨h₀.1.le, h₀.2.le⟩ (hθy.trans h₀y.symm)
        · right; right
          exact qbM_injOn_max_to_end ⟨le_of_not_ge hle2, hθ.2⟩
            ⟨by norm_num, le_refl _⟩ (hθy.trans h₂y.symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨by norm_num, h₁y⟩
      · exact ⟨⟨by linarith [h₀.1], by linarith [h₀.2]⟩, h₀y⟩
      · exact ⟨by norm_num, h₂y⟩
  rw [hset]
  have hnotmem : (1 : ℝ) ∉ ({θ₀, 3 / 2} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    push_neg
    exact ⟨hne₁, by norm_num⟩
  rw [Set.ncard_insert_of_notMem hnotmem, Set.ncard_pair hne₂]

theorem M_level_ncard_of_mem_Ioo_min_endpoint_of_eq_qbM
    {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) {y : ℝ}
    (hy : y ∈ Set.Ioo (245 / 1296 : ℝ) (30307 / 157464)) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard = 2 := by
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} := by
    ext θ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hθ, h⟩
      exact ⟨hθ, by rw [← hM θ hθ.1 hθ.2]; exact h⟩
    · rintro ⟨hθ, h⟩
      exact ⟨hθ, by rw [hM θ hθ.1 hθ.2]; exact h⟩
  rw [hset]
  exact qbM_level_ncard_of_mem_Ioo_min_endpoint hy

theorem M_level_ncard_of_mem_Ioo_endpoint_max_of_eq_qbM
    {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) {y : ℝ}
    (hy : y ∈ Set.Ioo (30307 / 157464 : ℝ) (7229 / 34992)) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard = 2 := by
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} := by
    ext θ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hθ, h⟩
      exact ⟨hθ, by rw [← hM θ hθ.1 hθ.2]; exact h⟩
    · rintro ⟨hθ, h⟩
      exact ⟨hθ, by rw [hM θ hθ.1 hθ.2]; exact h⟩
  rw [hset]
  exact qbM_level_ncard_of_mem_Ioo_endpoint_max hy

theorem M_level_endpoint_ncard_of_eq_qbM
    {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = 30307 / 157464}.ncard =
      3 := by
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = 30307 / 157464} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = 30307 / 157464} := by
    ext θ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hθ, h⟩
      exact ⟨hθ, by rw [← hM θ hθ.1 hθ.2]; exact h⟩
    · rintro ⟨hθ, h⟩
      exact ⟨hθ, by rw [hM θ hθ.1 hθ.2]; exact h⟩
  rw [hset]
  exact qbM_level_endpoint_ncard

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_eq_zero_of_not_mem
#print axioms CollatzConjecture.QBMeasure.qbM_level_min_ncard
#print axioms CollatzConjecture.QBMeasure.qbM_level_max_ncard
#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_of_mem_Ioo_min_endpoint
#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_of_mem_Ioo_endpoint_max
#print axioms CollatzConjecture.QBMeasure.qbM_level_endpoint_ncard
#print axioms CollatzConjecture.QBMeasure.M_level_ncard_of_mem_Ioo_min_endpoint_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_level_ncard_of_mem_Ioo_endpoint_max_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_level_endpoint_ncard_of_eq_qbM
