import Collatz.Community.Ledger.QBMeasureBandClosedStage36

/- [lean-e] Q(B) stage 37: algebra of the two-sided level band
{a <= qbM <= b} inside [1, 3/2] for the explicit 6-piece qbM.
Intersection of bands is the band of max/min endpoints, bands
nest under endpoint widening, a level set is the diagonal band,
and a band whose lower (resp. upper) endpoint is at or below
the global minimum 245/1296 (resp. at or above the global
maximum 7229/34992) collapses to the sublevel (resp.
superlevel) set.  M wrappers keep the M = qbM identification
as an explicit hypothesis; it is NOT established here.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_inter_band (a b c d : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) |
        max a c ≤ qbM θ ∧ qbM θ ≤ min b d} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, max_le_iff,
    le_min_iff]
  tauto

theorem qbM_band_subset_band_of_le {a b a' b' : ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a' ≤ qbM θ ∧ qbM θ ≤ b'} := by
  rintro θ ⟨hθ, h1, h2⟩
  exact ⟨hθ, le_trans ha h1, le_trans h2 hb⟩

theorem qbM_level_eq_band (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ qbM θ ∧ qbM θ ≤ y} := by
  ext θ
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hθ, h⟩
    exact ⟨hθ, h.ge, h.le⟩
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨hθ, le_antisymm h2 h1⟩

theorem qbM_band_eq_sublevel_of_le_min {a b : ℝ}
    (ha : a ≤ 245 / 1296) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hθ, -, h2⟩
    exact ⟨hθ, h2⟩
  · rintro ⟨hθ, h2⟩
    exact ⟨hθ, le_trans ha (qbM_mem hθ.1 hθ.2).1, h2⟩

theorem qbM_band_eq_superlevel_of_max_le {a b : ℝ}
    (hb : 7229 / 34992 ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} := by
  ext θ
  simp only [Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hθ, h1, -⟩
    exact ⟨hθ, h1⟩
  · rintro ⟨hθ, h1⟩
    exact ⟨hθ, h1, le_trans (qbM_mem hθ.1 hθ.2).2 hb⟩

theorem qbM_band_inter_level (a b y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) |
        max a y ≤ qbM θ ∧ qbM θ ≤ min b y} := by
  rw [qbM_level_eq_band]
  exact qbM_band_inter_band a b y y

theorem M_band_inter_band_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    (a b c d : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ M θ ∧ M θ ≤ d} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) |
        max a c ≤ M θ ∧ M θ ≤ min b d} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b,
    M_band_eq_qbM_band_of_eq_qbM hM c d,
    M_band_eq_qbM_band_of_eq_qbM hM (max a c) (min b d)]
  exact qbM_band_inter_band a b c d

theorem M_level_eq_band_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ M θ ∧ M θ ≤ y} := by
  ext θ
  simp only [Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hθ, h⟩
    exact ⟨hθ, h.ge, h.le⟩
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨hθ, le_antisymm h2 h1⟩

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_inter_band
#print axioms CollatzConjecture.QBMeasure.qbM_band_subset_band_of_le
#print axioms CollatzConjecture.QBMeasure.qbM_level_eq_band
#print axioms CollatzConjecture.QBMeasure.qbM_band_eq_sublevel_of_le_min
#print axioms CollatzConjecture.QBMeasure.qbM_band_eq_superlevel_of_max_le
#print axioms CollatzConjecture.QBMeasure.qbM_band_inter_level
#print axioms CollatzConjecture.QBMeasure.M_band_inter_band_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_level_eq_band_of_eq_qbM
