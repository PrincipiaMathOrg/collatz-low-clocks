import Collatz.Community.Ledger.QBMeasureBandUnionStage38

/- [lean-e] Q(B) stage 39: disjointness and gap filling for the
two-sided level band {a <= qbM <= b} inside [1, 3/2] for the
explicit 6-piece qbM.  Bands with b < c are disjoint (and their
intersection is empty); distinct levels are disjoint; and when
a <= b <= c <= d the two bands together with the strict gap band
{b < qbM < c} exactly fill the band {a <= qbM <= d}.  M wrappers
keep the M = qbM identification as an explicit hypothesis; it is
NOT established here.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_disjoint_of_lt {a b c d : ℝ} (h : b < c) :
    Disjoint {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b}
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} := by
  rw [Set.disjoint_left]
  rintro θ ⟨-, -, h2⟩ ⟨-, h3, -⟩
  linarith

theorem qbM_band_inter_band_eq_empty_of_lt {a b c d : ℝ}
    (h : b < c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} =
      ∅ := by
  exact Set.disjoint_iff_inter_eq_empty.mp
    (qbM_band_disjoint_of_lt h)

theorem qbM_level_disjoint_of_ne {y z : ℝ} (h : y ≠ z) :
    Disjoint {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = z} := by
  rw [Set.disjoint_left]
  rintro θ ⟨-, h1⟩ ⟨-, h2⟩
  exact h (h1.symm.trans h2)

theorem qbM_band_union_gap_union_band {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b < qbM θ ∧ qbM θ < c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ d} := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ((⟨hθ, h1, h2⟩ | ⟨hθ, h1, h2⟩) | ⟨hθ, h1, h2⟩)
    · exact ⟨hθ, h1, le_trans h2 (le_trans hbc hcd)⟩
    · exact ⟨hθ, le_trans hab (le_of_lt h1),
        le_trans (le_of_lt h2) hcd⟩
    · exact ⟨hθ, le_trans hab (le_trans hbc h1), h2⟩
  · rintro ⟨hθ, h1, h2⟩
    rcases le_total (qbM θ) b with g | g
    · exact Or.inl (Or.inl ⟨hθ, h1, g⟩)
    · rcases lt_or_ge (qbM θ) c with g2 | g2
      · rcases eq_or_lt_of_le g with geq | glt
        · exact Or.inl (Or.inl ⟨hθ, h1, geq.symm.le⟩)
        · exact Or.inl (Or.inr ⟨hθ, glt, g2⟩)
      · exact Or.inr ⟨hθ, g2, h2⟩

theorem qbM_gap_disjoint_band {a b c : ℝ} :
    Disjoint {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b < qbM θ ∧ qbM θ < c}
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
  rw [Set.disjoint_left]
  rintro θ ⟨-, h1, -⟩ ⟨-, -, h2⟩
  linarith

theorem M_band_disjoint_of_lt_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d : ℝ} (h : b < c) :
    Disjoint {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b}
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ M θ ∧ M θ ≤ d} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b,
    M_band_eq_qbM_band_of_eq_qbM hM c d]
  exact qbM_band_disjoint_of_lt h

theorem M_band_union_gap_union_band_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b < M θ ∧ M θ < c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ M θ ∧ M θ ≤ d} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ d} := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · rintro ((⟨hθ, h1, h2⟩ | ⟨hθ, h1, h2⟩) | ⟨hθ, h1, h2⟩)
    · exact ⟨hθ, h1, le_trans h2 (le_trans hbc hcd)⟩
    · exact ⟨hθ, le_trans hab (le_of_lt h1),
        le_trans (le_of_lt h2) hcd⟩
    · exact ⟨hθ, le_trans hab (le_trans hbc h1), h2⟩
  · rintro ⟨hθ, h1, h2⟩
    rcases le_total (M θ) b with g | g
    · exact Or.inl (Or.inl ⟨hθ, h1, g⟩)
    · rcases lt_or_ge (M θ) c with g2 | g2
      · rcases eq_or_lt_of_le g with geq | glt
        · exact Or.inl (Or.inl ⟨hθ, h1, geq.symm.le⟩)
        · exact Or.inl (Or.inr ⟨hθ, glt, g2⟩)
      · exact Or.inr ⟨hθ, g2, h2⟩

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_disjoint_of_lt
#print axioms CollatzConjecture.QBMeasure.qbM_band_inter_band_eq_empty_of_lt
#print axioms CollatzConjecture.QBMeasure.qbM_level_disjoint_of_ne
#print axioms CollatzConjecture.QBMeasure.qbM_band_union_gap_union_band
#print axioms CollatzConjecture.QBMeasure.qbM_gap_disjoint_band
#print axioms CollatzConjecture.QBMeasure.M_band_disjoint_of_lt_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_band_union_gap_union_band_of_eq_qbM
