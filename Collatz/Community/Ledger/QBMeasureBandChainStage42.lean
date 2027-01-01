import Collatz.Community.Ledger.QBMeasureBandRefinementStage41

/- [lean-e] Q(B) stage 42: chain algebra for the two-sided level
band {a <= qbM <= b} inside [1, 3/2] for the explicit 6-piece qbM.
A four-band chain unions to the wide band; a band decomposes as its
strict interior band plus its two endpoint levels; bands are disjoint
from the strict regions beyond their endpoints and sit inside the
corresponding superlevel.  M wrappers keep the M = qbM identification
as an explicit hypothesis; it is NOT established here.  Collatz not
proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_union_four_chain {a b c d e : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ qbM θ ∧ qbM θ ≤ c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | d ≤ qbM θ ∧ qbM θ ≤ e} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ e} := by
  rw [qbM_band_union_three_chain hab hbc hcd]
  exact qbM_band_union_adjacent (le_trans (le_trans hab hbc) hcd) hde

theorem qbM_band_eq_strict_band_union_levels {a b : ℝ} (hab : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = b} := by
  ext θ
  simp only [Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨hθ, h1, h2⟩
    rcases eq_or_lt_of_le h1 with h | h
    · exact Or.inl (Or.inr ⟨hθ, h.symm⟩)
    · rcases eq_or_lt_of_le h2 with h' | h'
      · exact Or.inr ⟨hθ, h'⟩
      · exact Or.inl (Or.inl ⟨hθ, h, h'⟩)
  · rintro ((⟨hθ, h1, h2⟩ | ⟨hθ, h⟩) | ⟨hθ, h⟩)
    · exact ⟨hθ, le_of_lt h1, le_of_lt h2⟩
    · exact ⟨hθ, h.ge, h.symm ▸ hab⟩
    · exact ⟨hθ, h ▸ hab, h.le⟩

theorem qbM_band_disjoint_strict_superlevel_of_le {a b : ℝ} :
    Disjoint {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b}
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b < qbM θ} := by
  rw [Set.disjoint_left]
  rintro θ ⟨-, -, h2⟩ ⟨-, h3⟩
  exact absurd (lt_of_le_of_lt h2 h3) (lt_irrefl _)

theorem qbM_band_disjoint_strict_sublevel_of_le {a b : ℝ} :
    Disjoint {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b}
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < a} := by
  rw [Set.disjoint_left]
  rintro θ ⟨-, h1, -⟩ ⟨-, h3⟩
  exact absurd (lt_of_lt_of_le h3 h1) (lt_irrefl _)

theorem qbM_band_subset_superlevel {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} := by
  rintro θ ⟨hθ, h1, -⟩
  exact ⟨hθ, h1⟩

theorem qbM_strict_band_inter_level_eq_empty {a b y : ℝ}
    (h : y = a ∨ y = b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} =
      ∅ := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨-, h1, h2⟩, -, h3⟩
  rcases h with rfl | rfl
  · exact absurd (h3 ▸ h1) (lt_irrefl _)
  · exact absurd (h3 ▸ h2) (lt_irrefl _)

theorem qbM_band_inter_strict_band {a b c d : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c < qbM θ ∧ qbM θ < d} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | max a c ≤ qbM θ ∧ qbM θ ≤ min b d} := by
  rintro θ ⟨⟨hθ, h1, h2⟩, -, h3, h4⟩
  exact ⟨hθ, max_le h1 (le_of_lt h3), le_min h2 (le_of_lt h4)⟩

theorem M_band_union_four_chain_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d e : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ M θ ∧ M θ ≤ c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ M θ ∧ M θ ≤ d} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | d ≤ M θ ∧ M θ ≤ e} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ e} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b,
    M_band_eq_qbM_band_of_eq_qbM hM b c,
    M_band_eq_qbM_band_of_eq_qbM hM c d,
    M_band_eq_qbM_band_of_eq_qbM hM d e,
    M_band_eq_qbM_band_of_eq_qbM hM a e]
  exact qbM_band_union_four_chain hab hbc hcd hde

theorem M_band_subset_superlevel_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ} := by
  rintro θ ⟨hθ, h1, -⟩
  exact ⟨hθ, h1⟩

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_four_chain
#print axioms CollatzConjecture.QBMeasure.qbM_band_eq_strict_band_union_levels
#print axioms CollatzConjecture.QBMeasure.qbM_band_disjoint_strict_superlevel_of_le
#print axioms CollatzConjecture.QBMeasure.qbM_band_disjoint_strict_sublevel_of_le
#print axioms CollatzConjecture.QBMeasure.qbM_band_subset_superlevel
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_inter_level_eq_empty
#print axioms CollatzConjecture.QBMeasure.qbM_band_inter_strict_band
#print axioms CollatzConjecture.QBMeasure.M_band_union_four_chain_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_band_subset_superlevel_of_eq_qbM
