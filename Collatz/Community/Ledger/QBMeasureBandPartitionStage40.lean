import Collatz.Community.Ledger.QBMeasureBandDisjointStage39

/- [lean-e] Q(B) stage 40: partition algebra for the two-sided
level band {a <= qbM <= b} inside [1, 3/2] for the explicit
6-piece qbM.  Adjacent bands (a <= b <= c) union to the wide band
and intersect exactly in the level {qbM = b}; the diagonal band
is the level; sublevel meets superlevel in the level; and strict
sublevel, level, strict superlevel partition [1, 3/2] pairwise
disjointly.  M wrappers keep the M = qbM identification as an
explicit hypothesis; it is NOT established here.  Collatz not
proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_union_adjacent {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ qbM θ ∧ qbM θ ≤ c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ c} := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨hθ, h1, h2⟩ | ⟨hθ, h1, h2⟩)
    · exact ⟨hθ, h1, le_trans h2 hbc⟩
    · exact ⟨hθ, le_trans hab h1, h2⟩
  · rintro ⟨hθ, h1, h2⟩
    rcases le_total (qbM θ) b with g | g
    · exact Or.inl ⟨hθ, h1, g⟩
    · exact Or.inr ⟨hθ, g, h2⟩

theorem qbM_band_inter_adjacent {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ qbM θ ∧ qbM θ ≤ c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = b} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hθ, -, h2⟩, -, h3, -⟩
    exact ⟨hθ, le_antisymm h2 h3⟩
  · rintro ⟨hθ, h⟩
    exact ⟨⟨hθ, h ▸ hab, h.le⟩, hθ, h.ge, h ▸ hbc⟩

theorem qbM_band_self_eq_level (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ qbM θ ∧ qbM θ ≤ y} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} := by
  ext θ
  simp only [Set.mem_setOf_eq]
  exact ⟨fun ⟨hθ, h1, h2⟩ => ⟨hθ, le_antisymm h2 h1⟩,
    fun ⟨hθ, h⟩ => ⟨hθ, h.ge, h.le⟩⟩

theorem qbM_sublevel_inter_superlevel (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ y} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ qbM θ} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hθ, h1⟩, -, h2⟩
    exact ⟨hθ, le_antisymm h1 h2⟩
  · rintro ⟨hθ, h⟩
    exact ⟨⟨hθ, h.le⟩, hθ, h.ge⟩

theorem qbM_strict_sublevel_union_level_union_strict_superlevel
    (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < y} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y < qbM θ} =
      Set.Icc (1 : ℝ) (3 / 2) := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ((⟨hθ, -⟩ | ⟨hθ, -⟩) | ⟨hθ, -⟩) <;> exact hθ
  · intro hθ
    rcases lt_trichotomy (qbM θ) y with g | g | g
    · exact Or.inl (Or.inl ⟨hθ, g⟩)
    · exact Or.inl (Or.inr ⟨hθ, g⟩)
    · exact Or.inr ⟨hθ, g⟩

theorem qbM_strict_sublevel_disjoint_level (y : ℝ) :
    Disjoint {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < y}
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} := by
  rw [Set.disjoint_left]
  rintro θ ⟨-, h1⟩ ⟨-, h2⟩
  rw [h2] at h1
  exact lt_irrefl y h1

theorem qbM_strict_superlevel_disjoint_level (y : ℝ) :
    Disjoint {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y < qbM θ}
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} := by
  rw [Set.disjoint_left]
  rintro θ ⟨-, h1⟩ ⟨-, h2⟩
  rw [h2] at h1
  exact lt_irrefl y h1

theorem M_band_union_adjacent_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ M θ ∧ M θ ≤ c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ c} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b,
    M_band_eq_qbM_band_of_eq_qbM hM b c,
    M_band_eq_qbM_band_of_eq_qbM hM a c]
  exact qbM_band_union_adjacent hab hbc

theorem M_band_inter_adjacent_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ M θ ∧ M θ ≤ c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = b} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b,
    M_band_eq_qbM_band_of_eq_qbM hM b c,
    M_level_set_eq_qbM_of_eq_qbM hM b]
  exact qbM_band_inter_adjacent hab hbc

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_adjacent
#print axioms CollatzConjecture.QBMeasure.qbM_band_inter_adjacent
#print axioms CollatzConjecture.QBMeasure.qbM_band_self_eq_level
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_inter_superlevel
#print axioms CollatzConjecture.QBMeasure.qbM_strict_sublevel_union_level_union_strict_superlevel
#print axioms CollatzConjecture.QBMeasure.qbM_strict_sublevel_disjoint_level
#print axioms CollatzConjecture.QBMeasure.qbM_strict_superlevel_disjoint_level
#print axioms CollatzConjecture.QBMeasure.M_band_union_adjacent_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_band_inter_adjacent_of_eq_qbM
