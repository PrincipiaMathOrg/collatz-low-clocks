import Collatz.Community.Ledger.QBMeasureStrictLevelStage34

/- [lean-e] Q(B) stage 35: exact two-sided level band thresholds
for the explicit 6-piece qbM on [1, 3/2].  From the exact range
[245/1296, 7229/34992] (min at 256/243, max at 32/27): the band
{a <= qbM <= b} is nonempty iff a <= 7229/34992, 245/1296 <= b
and a <= b; empty iff the complementary disjunction; full iff
a <= 245/1296 and 7229/34992 <= b.  Strict band analogues, band
monotonicity in the endpoints, and M wrappers keeping M = qbM
explicit, NOT established.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_nonempty_iff (a b : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b}.Nonempty ↔
      a ≤ 7229 / 34992 ∧ 245 / 1296 ≤ b ∧ a ≤ b := by
  constructor
  · rintro ⟨θ, hθ, ha, hb⟩
    exact ⟨le_trans ha (qbM_mem hθ.1 hθ.2).2,
      le_trans (qbM_mem hθ.1 hθ.2).1 hb, le_trans ha hb⟩
  · rintro ⟨ha, hb, hab⟩
    obtain ⟨θ, hθ, hθy⟩ := qbM_exists_eq_of_mem
      (y := max a (245 / 1296))
      ⟨le_max_right _ _, max_le ha (by norm_num)⟩
    exact ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
      by rw [hθy]; exact le_max_left _ _,
      by rw [hθy]; exact max_le hab hb⟩

theorem qbM_band_eq_empty_iff (a b : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} = ∅ ↔
      7229 / 34992 < a ∨ b < 245 / 1296 ∨ b < a := by
  rw [← Set.not_nonempty_iff_eq_empty, qbM_band_nonempty_iff]
  simp only [not_and_or, not_le]

theorem qbM_band_eq_Icc_iff (a b : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} =
      Set.Icc (1 : ℝ) (3 / 2) ↔
      a ≤ 245 / 1296 ∧ 7229 / 34992 ≤ b := by
  constructor
  · intro h
    have h1 : (256 / 243 : ℝ) ∈
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
      rw [h]; norm_num
    have h2 : (32 / 27 : ℝ) ∈
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
      rw [h]; norm_num
    have ha' := h1.2.1
    have hb' := h2.2.2
    rw [qbM_at_min_join] at ha'
    rw [qbM_at_max_join] at hb'
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    ext θ
    simp only [Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.1
    · intro hθ
      exact ⟨hθ, le_trans ha (qbM_mem hθ.1 hθ.2).1,
        le_trans (qbM_mem hθ.1 hθ.2).2 hb⟩

theorem qbM_strict_band_nonempty_iff (a b : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b}.Nonempty ↔
      a < 7229 / 34992 ∧ 245 / 1296 < b ∧ a < b := by
  constructor
  · rintro ⟨θ, hθ, ha, hb⟩
    exact ⟨lt_of_lt_of_le ha (qbM_mem hθ.1 hθ.2).2,
      lt_of_le_of_lt (qbM_mem hθ.1 hθ.2).1 hb, lt_trans ha hb⟩
  · rintro ⟨ha, hb, hab⟩
    set lo := max a (245 / 1296 : ℝ) with hlo
    set hi := min b (7229 / 34992 : ℝ) with hhi
    have hlt : lo < hi := by
      rw [hlo, hhi]
      exact max_lt (lt_min hab ha)
        (lt_min hb (by norm_num))
    obtain ⟨θ, hθ, hθy⟩ := qbM_exists_eq_of_mem
      (y := (lo + hi) / 2)
      ⟨by
        have h1 : (245 / 1296 : ℝ) ≤ lo := le_max_right _ _
        linarith,
       by
        have h2 : hi ≤ (7229 / 34992 : ℝ) := min_le_right _ _
        linarith⟩
    refine ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_, ?_⟩ <;>
      rw [hθy]
    · have h1 : a ≤ lo := le_max_left _ _
      linarith
    · have h2 : hi ≤ b := min_le_left _ _
      linarith

theorem qbM_strict_band_eq_empty_iff (a b : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} = ∅ ↔
      7229 / 34992 ≤ a ∨ b ≤ 245 / 1296 ∨ b ≤ a := by
  rw [← Set.not_nonempty_iff_eq_empty, qbM_strict_band_nonempty_iff]
  simp only [not_and_or, not_lt]

theorem qbM_strict_band_eq_Icc_iff (a b : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} =
      Set.Icc (1 : ℝ) (3 / 2) ↔
      a < 245 / 1296 ∧ 7229 / 34992 < b := by
  constructor
  · intro h
    have h1 : (256 / 243 : ℝ) ∈
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} := by
      rw [h]; norm_num
    have h2 : (32 / 27 : ℝ) ∈
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} := by
      rw [h]; norm_num
    have ha' := h1.2.1
    have hb' := h2.2.2
    rw [qbM_at_min_join] at ha'
    rw [qbM_at_max_join] at hb'
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    ext θ
    simp only [Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.1
    · intro hθ
      exact ⟨hθ, lt_of_lt_of_le ha (qbM_mem hθ.1 hθ.2).1,
        lt_of_le_of_lt (qbM_mem hθ.1 hθ.2).2 hb⟩

theorem qbM_band_mono {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a₁ ≤ qbM θ ∧ qbM θ ≤ b₁} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a₂ ≤ qbM θ ∧ qbM θ ≤ b₂} := by
  rintro θ ⟨hθ, h1, h2⟩
  exact ⟨hθ, le_trans ha h1, le_trans h2 hb⟩

theorem M_band_nonempty_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (a b : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b}.Nonempty ↔
      a ≤ 7229 / 34992 ∧ 245 / 1296 ≤ b ∧ a ≤ b := by
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
    ext θ
    simp only [Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hθ, h1, h2⟩
      rw [hM θ hθ.1 hθ.2] at h1 h2
      exact ⟨hθ, h1, h2⟩
    · rintro ⟨hθ, h1, h2⟩
      rw [← hM θ hθ.1 hθ.2] at h1 h2
      exact ⟨hθ, h1, h2⟩
  rw [hset]
  exact qbM_band_nonempty_iff a b

theorem M_strict_band_nonempty_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (a b : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < M θ ∧ M θ < b}.Nonempty ↔
      a < 7229 / 34992 ∧ 245 / 1296 < b ∧ a < b := by
  have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < M θ ∧ M θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} := by
    ext θ
    simp only [Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hθ, h1, h2⟩
      rw [hM θ hθ.1 hθ.2] at h1 h2
      exact ⟨hθ, h1, h2⟩
    · rintro ⟨hθ, h1, h2⟩
      rw [← hM θ hθ.1 hθ.2] at h1 h2
      exact ⟨hθ, h1, h2⟩
  rw [hset]
  exact qbM_strict_band_nonempty_iff a b

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_nonempty_iff
#print axioms CollatzConjecture.QBMeasure.qbM_band_eq_empty_iff
#print axioms CollatzConjecture.QBMeasure.qbM_band_eq_Icc_iff
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_nonempty_iff
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_eq_empty_iff
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_eq_Icc_iff
#print axioms CollatzConjecture.QBMeasure.qbM_band_mono
#print axioms CollatzConjecture.QBMeasure.M_band_nonempty_iff_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_strict_band_nonempty_iff_of_eq_qbM
