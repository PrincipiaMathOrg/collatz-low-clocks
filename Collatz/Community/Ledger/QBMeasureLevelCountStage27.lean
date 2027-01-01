import Collatz.Community.Ledger.QBMeasureBranchPreimageStage26

/- [lean-e] Q(B) stage 27: global level-set classification for the
explicit 6-piece qbM on [1, 3/2], from the stage 26 branch images
[245/1296, 30307/157464], [245/1296, 7229/34992] and
[30307/157464, 7229/34992].  A level strictly between the minimum
245/1296 and the endpoint value 30307/157464 has preimages in the
interiors of the first two branches and none in the third; a level
strictly between the endpoint value and the maximum 7229/34992 has
preimages in the interiors of the last two branches and none in the
first; the endpoint level itself is attained at theta = 1, at an
interior point of the middle branch, and at theta = 3/2.  M wrappers
keep the M = qbM identification as an explicit hypothesis; it is NOT
established here.  Window enumeration and Collatz dynamics are NOT
established.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_one_eq_endpoint : qbM (1 : ℝ) = 30307 / 157464 := by
  rw [qbM_one]; norm_num

theorem qbM_two_preimages_of_mem_Ioo_min_endpoint {y : ℝ}
    (hy : y ∈ Set.Ioo (245 / 1296 : ℝ) (30307 / 157464)) :
    ∃ θ₁ θ₂ : ℝ, θ₁ ∈ Set.Ioo (1 : ℝ) (256 / 243) ∧
      θ₂ ∈ Set.Ioo (256 / 243 : ℝ) (32 / 27) ∧
      qbM θ₁ = y ∧ qbM θ₂ = y ∧ θ₁ ≠ θ₂ ∧
      ∀ θ : ℝ, θ ∈ Set.Icc (32 / 27 : ℝ) (3 / 2) → qbM θ ≠ y := by
  obtain ⟨θ₁, hθ₁, -⟩ := qbM_existsUnique_start_to_min
    (show y ∈ Set.Icc (245 / 1296 : ℝ) (30307 / 157464) from
      ⟨hy.1.le, hy.2.le⟩)
  obtain ⟨θ₂, hθ₂, -⟩ := qbM_existsUnique_min_to_max
    (show y ∈ Set.Icc (245 / 1296 : ℝ) (7229 / 34992) from
      ⟨hy.1.le, by linarith [hy.2]⟩)
  have h1lo : (1 : ℝ) < θ₁ := by
    rcases eq_or_lt_of_le hθ₁.1.1 with h | h
    · exfalso
      rw [← h, qbM_one_eq_endpoint] at hθ₁
      linarith [hy.2, hθ₁.2]
    · exact h
  have h1hi : θ₁ < 256 / 243 := by
    rcases eq_or_lt_of_le hθ₁.1.2 with h | h
    · exfalso
      rw [h, qbM_at_min_join] at hθ₁
      linarith [hy.1, hθ₁.2]
    · exact h
  have h2lo : (256 / 243 : ℝ) < θ₂ := by
    rcases eq_or_lt_of_le hθ₂.1.1 with h | h
    · exfalso
      rw [← h, qbM_at_min_join] at hθ₂
      linarith [hy.1, hθ₂.2]
    · exact h
  have h2hi : θ₂ < 32 / 27 := by
    rcases eq_or_lt_of_le hθ₂.1.2 with h | h
    · exfalso
      rw [h, qbM_at_max_join] at hθ₂
      linarith [hy.2, hθ₂.2]
    · exact h
  refine ⟨θ₁, θ₂, ⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩, hθ₁.2, hθ₂.2,
    fun h => by linarith, ?_⟩
  intro θ hθ hθy
  have hmem : y ∈ qbM '' Set.Icc (32 / 27 : ℝ) (3 / 2) :=
    ⟨θ, hθ, hθy⟩
  rw [qbM_image_max_to_end] at hmem
  linarith [hy.2, hmem.1]

theorem qbM_two_preimages_of_mem_Ioo_endpoint_max {y : ℝ}
    (hy : y ∈ Set.Ioo (30307 / 157464 : ℝ) (7229 / 34992)) :
    ∃ θ₁ θ₂ : ℝ, θ₁ ∈ Set.Ioo (256 / 243 : ℝ) (32 / 27) ∧
      θ₂ ∈ Set.Ioo (32 / 27 : ℝ) (3 / 2) ∧
      qbM θ₁ = y ∧ qbM θ₂ = y ∧ θ₁ ≠ θ₂ ∧
      ∀ θ : ℝ, θ ∈ Set.Icc (1 : ℝ) (256 / 243) → qbM θ ≠ y := by
  obtain ⟨θ₁, hθ₁, -⟩ := qbM_existsUnique_min_to_max
    (show y ∈ Set.Icc (245 / 1296 : ℝ) (7229 / 34992) from
      ⟨by linarith [hy.1], hy.2.le⟩)
  obtain ⟨θ₂, hθ₂, -⟩ := qbM_existsUnique_max_to_end
    (show y ∈ Set.Icc (30307 / 157464 : ℝ) (7229 / 34992) from
      ⟨hy.1.le, hy.2.le⟩)
  have h1lo : (256 / 243 : ℝ) < θ₁ := by
    rcases eq_or_lt_of_le hθ₁.1.1 with h | h
    · exfalso
      rw [← h, qbM_at_min_join] at hθ₁
      linarith [hy.1, hθ₁.2]
    · exact h
  have h1hi : θ₁ < 32 / 27 := by
    rcases eq_or_lt_of_le hθ₁.1.2 with h | h
    · exfalso
      rw [h, qbM_at_max_join] at hθ₁
      linarith [hy.2, hθ₁.2]
    · exact h
  have h2lo : (32 / 27 : ℝ) < θ₂ := by
    rcases eq_or_lt_of_le hθ₂.1.1 with h | h
    · exfalso
      rw [← h, qbM_at_max_join] at hθ₂
      linarith [hy.2, hθ₂.2]
    · exact h
  have h2hi : θ₂ < 3 / 2 := by
    rcases eq_or_lt_of_le hθ₂.1.2 with h | h
    · exfalso
      rw [h, qbM_at_end] at hθ₂
      linarith [hy.1, hθ₂.2]
    · exact h
  refine ⟨θ₁, θ₂, ⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩, hθ₁.2, hθ₂.2,
    fun h => by linarith, ?_⟩
  intro θ hθ hθy
  have hmem : y ∈ qbM '' Set.Icc (1 : ℝ) (256 / 243) :=
    ⟨θ, hθ, hθy⟩
  rw [qbM_image_start_to_min] at hmem
  linarith [hy.1, hmem.2]

theorem qbM_endpoint_level_three_preimages :
    ∃ θ : ℝ, θ ∈ Set.Ioo (256 / 243 : ℝ) (32 / 27) ∧
      qbM θ = 30307 / 157464 ∧ qbM (1 : ℝ) = 30307 / 157464 ∧
      qbM (3 / 2 : ℝ) = 30307 / 157464 ∧ (1 : ℝ) ≠ θ ∧ θ ≠ 3 / 2 := by
  obtain ⟨θ, hθ, -⟩ := qbM_existsUnique_min_to_max
    (show (30307 / 157464 : ℝ) ∈
      Set.Icc (245 / 1296 : ℝ) (7229 / 34992) by norm_num)
  have hlo : (256 / 243 : ℝ) < θ := by
    rcases eq_or_lt_of_le hθ.1.1 with h | h
    · exfalso
      rw [← h, qbM_at_min_join] at hθ
      norm_num at hθ
    · exact h
  have hhi : θ < 32 / 27 := by
    rcases eq_or_lt_of_le hθ.1.2 with h | h
    · exfalso
      rw [h, qbM_at_max_join] at hθ
      norm_num at hθ
    · exact h
  exact ⟨θ, ⟨hlo, hhi⟩, hθ.2, qbM_one_eq_endpoint, qbM_at_end,
    fun h => by linarith, fun h => by linarith⟩

theorem M_two_preimages_of_mem_Ioo_min_endpoint_of_eq_qbM
    {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) {y : ℝ}
    (hy : y ∈ Set.Ioo (245 / 1296 : ℝ) (30307 / 157464)) :
    ∃ θ₁ θ₂ : ℝ, θ₁ ∈ Set.Ioo (1 : ℝ) (256 / 243) ∧
      θ₂ ∈ Set.Ioo (256 / 243 : ℝ) (32 / 27) ∧
      M θ₁ = y ∧ M θ₂ = y ∧ θ₁ ≠ θ₂ ∧
      ∀ θ : ℝ, θ ∈ Set.Icc (32 / 27 : ℝ) (3 / 2) → M θ ≠ y := by
  obtain ⟨θ₁, θ₂, h₁, h₂, hy₁, hy₂, hne, hnone⟩ :=
    qbM_two_preimages_of_mem_Ioo_min_endpoint hy
  refine ⟨θ₁, θ₂, h₁, h₂, ?_, ?_, hne, ?_⟩
  · rw [hM θ₁ (by linarith [h₁.1]) (by linarith [h₁.2])]; exact hy₁
  · rw [hM θ₂ (by linarith [h₂.1]) (by linarith [h₂.2])]; exact hy₂
  · intro θ hθ hθy
    exact hnone θ hθ (by
      rw [← hM θ (by linarith [hθ.1]) hθ.2]; exact hθy)

theorem M_two_preimages_of_mem_Ioo_endpoint_max_of_eq_qbM
    {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) {y : ℝ}
    (hy : y ∈ Set.Ioo (30307 / 157464 : ℝ) (7229 / 34992)) :
    ∃ θ₁ θ₂ : ℝ, θ₁ ∈ Set.Ioo (256 / 243 : ℝ) (32 / 27) ∧
      θ₂ ∈ Set.Ioo (32 / 27 : ℝ) (3 / 2) ∧
      M θ₁ = y ∧ M θ₂ = y ∧ θ₁ ≠ θ₂ ∧
      ∀ θ : ℝ, θ ∈ Set.Icc (1 : ℝ) (256 / 243) → M θ ≠ y := by
  obtain ⟨θ₁, θ₂, h₁, h₂, hy₁, hy₂, hne, hnone⟩ :=
    qbM_two_preimages_of_mem_Ioo_endpoint_max hy
  refine ⟨θ₁, θ₂, h₁, h₂, ?_, ?_, hne, ?_⟩
  · rw [hM θ₁ (by linarith [h₁.1]) (by linarith [h₁.2])]; exact hy₁
  · rw [hM θ₂ (by linarith [h₂.1]) (by linarith [h₂.2])]; exact hy₂
  · intro θ hθ hθy
    exact hnone θ hθ (by
      rw [← hM θ hθ.1 (by linarith [hθ.2])]; exact hθy)

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_one_eq_endpoint
#print axioms CollatzConjecture.QBMeasure.qbM_two_preimages_of_mem_Ioo_min_endpoint
#print axioms CollatzConjecture.QBMeasure.qbM_two_preimages_of_mem_Ioo_endpoint_max
#print axioms CollatzConjecture.QBMeasure.qbM_endpoint_level_three_preimages
#print axioms CollatzConjecture.QBMeasure.M_two_preimages_of_mem_Ioo_min_endpoint_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_two_preimages_of_mem_Ioo_endpoint_max_of_eq_qbM
