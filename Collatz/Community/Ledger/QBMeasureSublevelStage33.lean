import Collatz.Community.Ledger.QBMeasureLevelTopologyStage32

/- [lean-e] Q(B) stage 33: exact sublevel/superlevel thresholds
for the explicit 6-piece qbM on [1, 3/2].  From the exact
extremes 245/1296 (at 256/243) and 7229/34992 (at 32/27):
sublevel nonempty iff 245/1296 <= y, empty iff y < 245/1296,
full iff 7229/34992 <= y; superlevel nonempty iff
y <= 7229/34992, empty iff 7229/34992 < y, full iff
y <= 245/1296.  M wrappers keep M = qbM explicit, NOT
established.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_sublevel_nonempty_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ y}.Nonempty ↔
      245 / 1296 ≤ y := by
  constructor
  · rintro ⟨θ, hθ, h⟩
    exact le_trans (qbM_mem hθ.1 hθ.2).1 h
  · intro hy
    exact ⟨256 / 243, by norm_num, by rw [qbM_at_min_join]; exact hy⟩

theorem qbM_sublevel_eq_empty_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ y} = ∅ ↔
      y < 245 / 1296 := by
  rw [← Set.not_nonempty_iff_eq_empty, qbM_sublevel_nonempty_iff]
  exact not_le

theorem qbM_sublevel_eq_Icc_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ y} =
      Set.Icc (1 : ℝ) (3 / 2) ↔ 7229 / 34992 ≤ y := by
  constructor
  · intro h
    have hmem : (32 / 27 : ℝ) ∈
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ y} := by
      rw [h]; norm_num
    have h2 := hmem.2
    rw [qbM_at_max_join] at h2
    exact h2
  · intro hy
    ext θ
    simp only [Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.1
    · intro hθ
      exact ⟨hθ, le_trans (qbM_mem hθ.1 hθ.2).2 hy⟩

theorem qbM_superlevel_nonempty_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ qbM θ}.Nonempty ↔
      y ≤ 7229 / 34992 := by
  constructor
  · rintro ⟨θ, hθ, h⟩
    exact le_trans h (qbM_mem hθ.1 hθ.2).2
  · intro hy
    exact ⟨32 / 27, by norm_num, by rw [qbM_at_max_join]; exact hy⟩

theorem qbM_superlevel_eq_empty_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ qbM θ} = ∅ ↔
      7229 / 34992 < y := by
  rw [← Set.not_nonempty_iff_eq_empty, qbM_superlevel_nonempty_iff]
  exact not_le

theorem qbM_superlevel_eq_Icc_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ qbM θ} =
      Set.Icc (1 : ℝ) (3 / 2) ↔ y ≤ 245 / 1296 := by
  constructor
  · intro h
    have hmem : (256 / 243 : ℝ) ∈
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ qbM θ} := by
      rw [h]; norm_num
    have h2 := hmem.2
    rw [qbM_at_min_join] at h2
    exact h2
  · intro hy
    ext θ
    simp only [Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.1
    · intro hθ
      exact ⟨hθ, le_trans hy (qbM_mem hθ.1 hθ.2).1⟩

theorem M_sublevel_nonempty_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ ≤ y}.Nonempty ↔
      245 / 1296 ≤ y := by
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ ≤ y} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ y} := by
    ext θ
    simp only [Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hθ, h⟩; exact ⟨hθ, by rw [← hM θ hθ.1 hθ.2]; exact h⟩
    · rintro ⟨hθ, h⟩; exact ⟨hθ, by rw [hM θ hθ.1 hθ.2]; exact h⟩
  rw [hset]
  exact qbM_sublevel_nonempty_iff y

theorem M_superlevel_nonempty_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ M θ}.Nonempty ↔
      y ≤ 7229 / 34992 := by
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ M θ} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ qbM θ} := by
    ext θ
    simp only [Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hθ, h⟩; exact ⟨hθ, by rw [← hM θ hθ.1 hθ.2]; exact h⟩
    · rintro ⟨hθ, h⟩; exact ⟨hθ, by rw [hM θ hθ.1 hθ.2]; exact h⟩
  rw [hset]
  exact qbM_superlevel_nonempty_iff y

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_nonempty_iff
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_eq_empty_iff
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_eq_Icc_iff
#print axioms CollatzConjecture.QBMeasure.qbM_superlevel_nonempty_iff
#print axioms CollatzConjecture.QBMeasure.qbM_superlevel_eq_empty_iff
#print axioms CollatzConjecture.QBMeasure.qbM_superlevel_eq_Icc_iff
#print axioms CollatzConjecture.QBMeasure.M_sublevel_nonempty_iff_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_superlevel_nonempty_iff_of_eq_qbM
