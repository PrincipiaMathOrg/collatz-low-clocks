import Collatz.Community.Ledger.QBMeasureBandPartitionStage40

/- [lean-e] Q(B) stage 41: refinement algebra for the two-sided
level band {a <= qbM <= b} inside [1, 3/2] for the explicit
6-piece qbM.  A three-band chain a <= b <= c <= d unions to the
wide band; the outer bands meet only when b = c, in that level;
inner bands refine outer bands; and the strict sublevel / level /
strict superlevel partition is pairwise disjoint.  M wrappers keep
the M = qbM identification as an explicit hypothesis; it is NOT
established here.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_union_three_chain {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ qbM θ ∧ qbM θ ≤ c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ d} := by
  rw [qbM_band_union_adjacent hab hbc]
  exact qbM_band_union_adjacent (le_trans hab hbc) hcd

theorem qbM_band_outer_inter_eq_empty_of_lt {a b c d : ℝ}
    (hbc : b < c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} =
      ∅ := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨-, -, h2⟩, -, h3, -⟩
  exact absurd (le_trans h3 h2) (not_le_of_gt hbc)

theorem qbM_band_outer_inter_eq_level_of_eq {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b = c) (hcd : c ≤ d) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = b} := by
  subst hbc
  exact qbM_band_inter_adjacent hab hcd

theorem qbM_band_refines_band_of_le {a b c d : ℝ}
    (hac : a ≤ c) (hdb : d ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
  rintro θ ⟨hθ, h1, h2⟩
  exact ⟨hθ, le_trans hac h1, le_trans h2 hdb⟩

theorem qbM_strict_sublevel_disjoint_strict_superlevel (y : ℝ) :
    Disjoint {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < y}
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y < qbM θ} := by
  rw [Set.disjoint_left]
  rintro θ ⟨-, h1⟩ ⟨-, h2⟩
  exact absurd (lt_trans h2 h1) (lt_irrefl y)

theorem qbM_level_subset_band {a b y : ℝ}
    (hay : a ≤ y) (hyb : y ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
  rintro θ ⟨hθ, h⟩
  exact ⟨hθ, h ▸ hay, h ▸ hyb⟩

theorem qbM_band_subset_sublevel {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ b} := by
  rintro θ ⟨hθ, -, h2⟩
  exact ⟨hθ, h2⟩

theorem M_band_union_three_chain_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ M θ ∧ M θ ≤ c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ M θ ∧ M θ ≤ d} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ d} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b,
    M_band_eq_qbM_band_of_eq_qbM hM b c,
    M_band_eq_qbM_band_of_eq_qbM hM c d,
    M_band_eq_qbM_band_of_eq_qbM hM a d]
  exact qbM_band_union_three_chain hab hbc hcd

theorem M_band_subset_band_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ M θ ∧ M θ ≤ d} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM c d,
    M_band_eq_qbM_band_of_eq_qbM hM a b]
  exact qbM_band_refines_band_of_le hac hdb

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_three_chain
#print axioms CollatzConjecture.QBMeasure.qbM_band_outer_inter_eq_empty_of_lt
#print axioms CollatzConjecture.QBMeasure.qbM_band_outer_inter_eq_level_of_eq
#print axioms CollatzConjecture.QBMeasure.qbM_band_refines_band_of_le
#print axioms CollatzConjecture.QBMeasure.qbM_strict_sublevel_disjoint_strict_superlevel
#print axioms CollatzConjecture.QBMeasure.qbM_level_subset_band
#print axioms CollatzConjecture.QBMeasure.qbM_band_subset_sublevel
#print axioms CollatzConjecture.QBMeasure.M_band_union_three_chain_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_band_subset_band_of_eq_qbM
