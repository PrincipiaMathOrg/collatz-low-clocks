import Collatz.Community.Ledger.QBMeasureBandChainStage42

/- [lean-e] Q(B) stage 43: further band algebra for the two-sided
level band {a <= qbM <= b} inside [1, 3/2] for the explicit 6-piece
qbM.  A five-band chain unions to the wide band; removing the two
endpoint levels leaves the strict band; adjoining one endpoint level
to the strict band gives the half-open bands; intersecting a band
with a sublevel or superlevel truncates the corresponding endpoint.
M wrappers keep the M = qbM identification as an explicit
hypothesis; it is NOT established here.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_union_five_chain {a b c d e f : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hef : e ≤ f) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ qbM θ ∧ qbM θ ≤ c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | d ≤ qbM θ ∧ qbM θ ≤ e} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | e ≤ qbM θ ∧ qbM θ ≤ f} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ f} := by
  rw [qbM_band_union_four_chain hab hbc hcd hde]
  exact qbM_band_union_adjacent
    (le_trans (le_trans (le_trans hab hbc) hcd) hde) hef

theorem qbM_band_diff_endpoint_levels {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a} ∪
          {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = b}) =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_union, not_or]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, hne1, hne2⟩
    exact ⟨hθ,
      lt_of_le_of_ne h1 (fun h => hne1 ⟨hθ, h.symm⟩),
      lt_of_le_of_ne h2 (fun h => hne2 ⟨hθ, h⟩)⟩
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, le_of_lt h1, le_of_lt h2⟩,
      fun h => absurd (h.2 ▸ h1) (lt_irrefl _),
      fun h => absurd (h.2 ▸ h2) (lt_irrefl _)⟩

theorem qbM_strict_band_union_level_left {a b : ℝ} (hab : a < b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨hθ, h1, h2⟩ | ⟨hθ, h⟩)
    · exact ⟨hθ, le_of_lt h1, h2⟩
    · exact ⟨hθ, h.ge, h ▸ hab⟩
  · rintro ⟨hθ, h1, h2⟩
    rcases eq_or_lt_of_le h1 with h | h
    · exact Or.inr ⟨hθ, h.symm⟩
    · exact Or.inl ⟨hθ, h, h2⟩

theorem qbM_strict_band_union_level_right {a b : ℝ} (hab : a < b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨hθ, h1, h2⟩ | ⟨hθ, h⟩)
    · exact ⟨hθ, h1, le_of_lt h2⟩
    · exact ⟨hθ, h ▸ hab, h.le⟩
  · rintro ⟨hθ, h1, h2⟩
    rcases eq_or_lt_of_le h2 with h | h
    · exact Or.inr ⟨hθ, h⟩
    · exact Or.inl ⟨hθ, h1, h⟩

theorem qbM_band_inter_sublevel {a b c : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ min b c} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, -, h3⟩
    exact ⟨hθ, h1, le_min h2 h3⟩
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, h1, le_trans h2 (min_le_left b c)⟩,
      hθ, le_trans h2 (min_le_right b c)⟩

theorem qbM_band_inter_superlevel {a b c : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | max a c ≤ qbM θ ∧ qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, -, h3⟩
    exact ⟨hθ, max_le h1 h3, h2⟩
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, le_trans (le_max_left a c) h1, h2⟩,
      hθ, le_trans (le_max_right a c) h1⟩

theorem qbM_strict_band_subset_sublevel {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ b} := by
  rintro θ ⟨hθ, -, h2⟩
  exact ⟨hθ, le_of_lt h2⟩

theorem M_band_union_five_chain_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d e f : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hef : e ≤ f) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ M θ ∧ M θ ≤ c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ M θ ∧ M θ ≤ d} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | d ≤ M θ ∧ M θ ≤ e} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | e ≤ M θ ∧ M θ ≤ f} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ f} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b,
    M_band_eq_qbM_band_of_eq_qbM hM b c,
    M_band_eq_qbM_band_of_eq_qbM hM c d,
    M_band_eq_qbM_band_of_eq_qbM hM d e,
    M_band_eq_qbM_band_of_eq_qbM hM e f,
    M_band_eq_qbM_band_of_eq_qbM hM a f]
  exact qbM_band_union_five_chain hab hbc hcd hde hef

theorem M_band_inter_sublevel_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ ≤ c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ min b c} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, -, h3⟩
    exact ⟨hθ, h1, le_min h2 h3⟩
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, h1, le_trans h2 (min_le_left b c)⟩,
      hθ, le_trans h2 (min_le_right b c)⟩

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_five_chain
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_endpoint_levels
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_union_level_left
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_union_level_right
#print axioms CollatzConjecture.QBMeasure.qbM_band_inter_sublevel
#print axioms CollatzConjecture.QBMeasure.qbM_band_inter_superlevel
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_subset_sublevel
#print axioms CollatzConjecture.QBMeasure.M_band_union_five_chain_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_band_inter_sublevel_of_eq_qbM
