import Collatz.Community.Ledger.QBMeasureBandStage43

/- [lean-e] Q(B) stage 44: further band algebra for the two-sided
level band {a <= qbM <= b} inside [1, 3/2] for the explicit 6-piece
qbM.  A six-band chain unions to the wide band; adjoining the missing
endpoint level to a half-open band gives the closed band; removing a
sublevel or superlevel from a band leaves the stated strict side;
strict inclusions into superlevel and strict sub/superlevels.
M wrappers keep the M = qbM identification as an explicit
hypothesis; it is NOT established here.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_union_six_chain {a b c d e f g : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hef : e ≤ f) (hfg : f ≤ g) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ qbM θ ∧ qbM θ ≤ c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | d ≤ qbM θ ∧ qbM θ ≤ e} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | e ≤ qbM θ ∧ qbM θ ≤ f} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | f ≤ qbM θ ∧ qbM θ ≤ g} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ g} := by
  rw [qbM_band_union_five_chain hab hbc hcd hde hef]
  exact qbM_band_union_adjacent
    (le_trans (le_trans (le_trans (le_trans hab hbc) hcd) hde) hef) hfg

theorem qbM_half_open_left_union_level_right {a b : ℝ} (hab : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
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

theorem qbM_half_open_right_union_level_left {a b : ℝ} (hab : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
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

theorem qbM_band_diff_sublevel {a b c : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b ∧ c < qbM θ} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, h3⟩
    exact ⟨hθ, h1, h2, lt_of_not_ge (fun h => h3 hθ h)⟩
  · rintro ⟨hθ, h1, h2, h3⟩
    exact ⟨⟨hθ, h1, h2⟩, fun _ h => absurd h (not_le_of_gt h3)⟩

theorem qbM_band_diff_superlevel {a b c : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b ∧ qbM θ < c} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, h3⟩
    exact ⟨hθ, h1, h2, lt_of_not_ge (fun h => h3 hθ h)⟩
  · rintro ⟨hθ, h1, h2, h3⟩
    exact ⟨⟨hθ, h1, h2⟩, fun _ h => absurd h (not_le_of_gt h3)⟩

theorem qbM_strict_band_subset_superlevel {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} := by
  rintro θ ⟨hθ, h1, -⟩
  exact ⟨hθ, le_of_lt h1⟩

theorem qbM_band_subset_strict_sublevel_of_lt {a b c : ℝ} (hbc : b < c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < c} := by
  rintro θ ⟨hθ, -, h2⟩
  exact ⟨hθ, lt_of_le_of_lt h2 hbc⟩

theorem qbM_band_subset_strict_superlevel_of_lt {a b c : ℝ} (hca : c < a) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c < qbM θ} := by
  rintro θ ⟨hθ, h1, -⟩
  exact ⟨hθ, lt_of_lt_of_le hca h1⟩

theorem M_band_union_six_chain_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d e f g : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hef : e ≤ f) (hfg : f ≤ g) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ M θ ∧ M θ ≤ c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ M θ ∧ M θ ≤ d} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | d ≤ M θ ∧ M θ ≤ e} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | e ≤ M θ ∧ M θ ≤ f} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | f ≤ M θ ∧ M θ ≤ g} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ g} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b,
    M_band_eq_qbM_band_of_eq_qbM hM b c,
    M_band_eq_qbM_band_of_eq_qbM hM c d,
    M_band_eq_qbM_band_of_eq_qbM hM d e,
    M_band_eq_qbM_band_of_eq_qbM hM e f,
    M_band_eq_qbM_band_of_eq_qbM hM f g,
    M_band_eq_qbM_band_of_eq_qbM hM a g]
  exact qbM_band_union_six_chain hab hbc hcd hde hef hfg

theorem M_band_diff_sublevel_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ ≤ c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b ∧ c < M θ} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, h3⟩
    exact ⟨hθ, h1, h2, lt_of_not_ge (fun h => h3 hθ h)⟩
  · rintro ⟨hθ, h1, h2, h3⟩
    exact ⟨⟨hθ, h1, h2⟩, fun _ h => absurd h (not_le_of_gt h3)⟩

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_six_chain
#print axioms CollatzConjecture.QBMeasure.qbM_half_open_left_union_level_right
#print axioms CollatzConjecture.QBMeasure.qbM_half_open_right_union_level_left
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_sublevel
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_superlevel
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_subset_superlevel
#print axioms CollatzConjecture.QBMeasure.qbM_band_subset_strict_sublevel_of_lt
#print axioms CollatzConjecture.QBMeasure.qbM_band_subset_strict_superlevel_of_lt
#print axioms CollatzConjecture.QBMeasure.M_band_union_six_chain_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_band_diff_sublevel_of_eq_qbM
