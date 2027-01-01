import Collatz.Community.Ledger.QBMeasureBandStage44

/- [lean-e] Q(B) stage 45: further band algebra for the two-sided
level band {a <= qbM <= b} inside [1, 3/2] for the explicit 6-piece
qbM.  A seven-band chain unions to the wide band; deleting an
endpoint level from a band leaves the half-open band; adjoining both
endpoint levels to a strict band gives the closed band; band meets
strict band; deleting a level from a sub/superlevel leaves the
strict sub/superlevel.  M wrappers keep the M = qbM identification
as an explicit hypothesis; it is NOT established here.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_union_seven_chain {a b c d e f g h : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ qbM θ ∧ qbM θ ≤ c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | d ≤ qbM θ ∧ qbM θ ≤ e} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | e ≤ qbM θ ∧ qbM θ ≤ f} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | f ≤ qbM θ ∧ qbM θ ≤ g} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | g ≤ qbM θ ∧ qbM θ ≤ h} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ h} := by
  rw [qbM_band_union_six_chain hab hbc hcd hde hef hfg]
  exact qbM_band_union_adjacent
    (le_trans (le_trans (le_trans (le_trans (le_trans hab hbc) hcd) hde)
      hef) hfg) hgh

theorem qbM_band_diff_level_left {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, h3⟩
    exact ⟨hθ, lt_of_le_of_ne h1 (fun h => h3 hθ h.symm), h2⟩
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, le_of_lt h1, h2⟩, fun _ h => absurd h (ne_of_gt h1)⟩

theorem qbM_band_diff_level_right {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, h3⟩
    exact ⟨hθ, h1, lt_of_le_of_ne h2 (fun h => h3 hθ h)⟩
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, h1, le_of_lt h2⟩, fun _ h => absurd h (ne_of_lt h2)⟩

theorem qbM_strict_band_union_levels {a b : ℝ} (hab : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ((⟨hθ, h1, h2⟩ | ⟨hθ, h⟩) | ⟨hθ, h⟩)
    · exact ⟨hθ, le_of_lt h1, le_of_lt h2⟩
    · exact ⟨hθ, h.ge, h ▸ hab⟩
    · exact ⟨hθ, h ▸ hab, h.le⟩
  · rintro ⟨hθ, h1, h2⟩
    rcases eq_or_lt_of_le h1 with h | h
    · exact Or.inl (Or.inr ⟨hθ, h.symm⟩)
    · rcases eq_or_lt_of_le h2 with h' | h'
      · exact Or.inr ⟨hθ, h'⟩
      · exact Or.inl (Or.inl ⟨hθ, h, h'⟩)

theorem qbM_band_inter_strict_band_left {a b c : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b ∧ qbM θ < c} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hθ, -, h2⟩, ⟨-, h1, h3⟩⟩
    exact ⟨hθ, h1, h2, h3⟩
  · rintro ⟨hθ, h1, h2, h3⟩
    exact ⟨⟨hθ, le_of_lt h1, h2⟩, ⟨hθ, h1, h3⟩⟩

theorem qbM_sublevel_diff_level {a : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ a} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < a} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1⟩, h2⟩
    exact ⟨hθ, lt_of_le_of_ne h1 (fun h => h2 hθ h)⟩
  · rintro ⟨hθ, h1⟩
    exact ⟨⟨hθ, le_of_lt h1⟩, fun _ h => absurd h (ne_of_lt h1)⟩

theorem qbM_superlevel_diff_level {a : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1⟩, h2⟩
    exact ⟨hθ, lt_of_le_of_ne h1 (fun h => h2 hθ h.symm)⟩
  · rintro ⟨hθ, h1⟩
    exact ⟨⟨hθ, le_of_lt h1⟩, fun _ h => absurd h (ne_of_gt h1)⟩

theorem M_band_union_seven_chain_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d e f g h : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ M θ ∧ M θ ≤ c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ M θ ∧ M θ ≤ d} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | d ≤ M θ ∧ M θ ≤ e} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | e ≤ M θ ∧ M θ ≤ f} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | f ≤ M θ ∧ M θ ≤ g} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | g ≤ M θ ∧ M θ ≤ h} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ h} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b,
    M_band_eq_qbM_band_of_eq_qbM hM b c,
    M_band_eq_qbM_band_of_eq_qbM hM c d,
    M_band_eq_qbM_band_of_eq_qbM hM d e,
    M_band_eq_qbM_band_of_eq_qbM hM e f,
    M_band_eq_qbM_band_of_eq_qbM hM f g,
    M_band_eq_qbM_band_of_eq_qbM hM g h,
    M_band_eq_qbM_band_of_eq_qbM hM a h]
  exact qbM_band_union_seven_chain hab hbc hcd hde hef hfg hgh

theorem M_band_diff_level_left_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = a} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < M θ ∧ M θ ≤ b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, h3⟩
    exact ⟨hθ, lt_of_le_of_ne h1 (fun h => h3 hθ h.symm), h2⟩
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, le_of_lt h1, h2⟩, fun _ h => absurd h (ne_of_gt h1)⟩

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_seven_chain
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_level_left
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_level_right
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_union_levels
#print axioms CollatzConjecture.QBMeasure.qbM_band_inter_strict_band_left
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_diff_level
#print axioms CollatzConjecture.QBMeasure.qbM_superlevel_diff_level
#print axioms CollatzConjecture.QBMeasure.M_band_union_seven_chain_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_band_diff_level_left_of_eq_qbM
