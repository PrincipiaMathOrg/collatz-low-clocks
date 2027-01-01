import Collatz.Community.Ledger.QBMeasureSublevelStage33

/- [lean-e] Q(B) stage 34: exact strict sublevel/superlevel
thresholds for the explicit 6-piece qbM on [1, 3/2], plus
monotonicity in the level.  From the exact extremes 245/1296
(at 256/243) and 7229/34992 (at 32/27): strict sublevel
nonempty iff 245/1296 < y, empty iff y <= 245/1296, full iff
7229/34992 < y; strict superlevel nonempty iff y < 7229/34992,
empty iff 7229/34992 <= y, full iff y < 245/1296.  M wrappers
keep M = qbM explicit, NOT established.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_strict_sublevel_nonempty_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < y}.Nonempty ↔
      245 / 1296 < y := by
  constructor
  · rintro ⟨θ, hθ, h⟩
    exact lt_of_le_of_lt (qbM_mem hθ.1 hθ.2).1 h
  · intro hy
    exact ⟨256 / 243, by norm_num, by rw [qbM_at_min_join]; exact hy⟩

theorem qbM_strict_sublevel_eq_empty_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < y} = ∅ ↔
      y ≤ 245 / 1296 := by
  rw [← Set.not_nonempty_iff_eq_empty,
    qbM_strict_sublevel_nonempty_iff]
  exact not_lt

theorem qbM_strict_sublevel_eq_Icc_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < y} =
      Set.Icc (1 : ℝ) (3 / 2) ↔ 7229 / 34992 < y := by
  constructor
  · intro h
    have hmem : (32 / 27 : ℝ) ∈
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < y} := by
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
      exact ⟨hθ, lt_of_le_of_lt (qbM_mem hθ.1 hθ.2).2 hy⟩

theorem qbM_strict_superlevel_nonempty_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y < qbM θ}.Nonempty ↔
      y < 7229 / 34992 := by
  constructor
  · rintro ⟨θ, hθ, h⟩
    exact lt_of_lt_of_le h (qbM_mem hθ.1 hθ.2).2
  · intro hy
    exact ⟨32 / 27, by norm_num, by rw [qbM_at_max_join]; exact hy⟩

theorem qbM_strict_superlevel_eq_empty_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y < qbM θ} = ∅ ↔
      7229 / 34992 ≤ y := by
  rw [← Set.not_nonempty_iff_eq_empty,
    qbM_strict_superlevel_nonempty_iff]
  exact not_lt

theorem qbM_strict_superlevel_eq_Icc_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y < qbM θ} =
      Set.Icc (1 : ℝ) (3 / 2) ↔ y < 245 / 1296 := by
  constructor
  · intro h
    have hmem : (256 / 243 : ℝ) ∈
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y < qbM θ} := by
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
      exact ⟨hθ, lt_of_lt_of_le hy (qbM_mem hθ.1 hθ.2).1⟩

theorem qbM_sublevel_mono {y₁ y₂ : ℝ} (h : y₁ ≤ y₂) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ y₁} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ y₂} := by
  rintro θ ⟨hθ, hle⟩
  exact ⟨hθ, le_trans hle h⟩

theorem qbM_superlevel_anti {y₁ y₂ : ℝ} (h : y₁ ≤ y₂) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y₂ ≤ qbM θ} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y₁ ≤ qbM θ} := by
  rintro θ ⟨hθ, hle⟩
  exact ⟨hθ, le_trans h hle⟩

theorem M_strict_sublevel_nonempty_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ < y}.Nonempty ↔
      245 / 1296 < y := by
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ < y} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < y} := by
    ext θ
    simp only [Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hθ, h⟩; exact ⟨hθ, by rw [← hM θ hθ.1 hθ.2]; exact h⟩
    · rintro ⟨hθ, h⟩; exact ⟨hθ, by rw [hM θ hθ.1 hθ.2]; exact h⟩
  rw [hset]
  exact qbM_strict_sublevel_nonempty_iff y

theorem M_strict_superlevel_nonempty_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y < M θ}.Nonempty ↔
      y < 7229 / 34992 := by
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y < M θ} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y < qbM θ} := by
    ext θ
    simp only [Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hθ, h⟩; exact ⟨hθ, by rw [← hM θ hθ.1 hθ.2]; exact h⟩
    · rintro ⟨hθ, h⟩; exact ⟨hθ, by rw [hM θ hθ.1 hθ.2]; exact h⟩
  rw [hset]
  exact qbM_strict_superlevel_nonempty_iff y

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_strict_sublevel_nonempty_iff
#print axioms CollatzConjecture.QBMeasure.qbM_strict_sublevel_eq_empty_iff
#print axioms CollatzConjecture.QBMeasure.qbM_strict_sublevel_eq_Icc_iff
#print axioms CollatzConjecture.QBMeasure.qbM_strict_superlevel_nonempty_iff
#print axioms CollatzConjecture.QBMeasure.qbM_strict_superlevel_eq_empty_iff
#print axioms CollatzConjecture.QBMeasure.qbM_strict_superlevel_eq_Icc_iff
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_mono
#print axioms CollatzConjecture.QBMeasure.qbM_superlevel_anti
#print axioms CollatzConjecture.QBMeasure.M_strict_sublevel_nonempty_iff_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_strict_superlevel_nonempty_iff_of_eq_qbM
