import Collatz.Community.Ledger.QBMeasureBandStage49

/- [lean-e] Q(B) stage 50: further band algebra for qbM inside
[1, 3/2].  Twelve adjacent bands union to the wide band; closed and
strict pieces adjacent at an endpoint merge; deleting a strict
outer half-line from a band leaves the band; sub/superlevels meet a
strict band in the conjunction; a half-open band meets a sublevel
in the conjunction.  M wrappers keep M = qbM explicit, not
established here.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_union_twelve_chain {a b c d e f g h i j k l m : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i)
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ qbM θ ∧ qbM θ ≤ c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | d ≤ qbM θ ∧ qbM θ ≤ e} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | e ≤ qbM θ ∧ qbM θ ≤ f} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | f ≤ qbM θ ∧ qbM θ ≤ g} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | g ≤ qbM θ ∧ qbM θ ≤ h} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | h ≤ qbM θ ∧ qbM θ ≤ i} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | i ≤ qbM θ ∧ qbM θ ≤ j} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | j ≤ qbM θ ∧ qbM θ ≤ k} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | k ≤ qbM θ ∧ qbM θ ≤ l} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | l ≤ qbM θ ∧ qbM θ ≤ m} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ m} := by
  rw [qbM_band_union_eleven_chain hab hbc hcd hde hef hfg hgh hhi hij hjk hkl]
  exact qbM_band_union_adjacent (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hab hbc) hcd) hde) hef) hfg) hgh) hhi) hij) hjk) hkl) hlm

theorem qbM_band_union_strict_right {a b c : ℝ}
    (hab : a ≤ b) (hbc : b < c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b < qbM θ ∧ qbM θ < c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < c} := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨hθ, h1, h2⟩ | ⟨hθ, h1, h2⟩)
    · exact ⟨hθ, h1, lt_of_le_of_lt h2 hbc⟩
    · exact ⟨hθ, le_trans hab (le_of_lt h1), h2⟩
  · rintro ⟨hθ, h1, h2⟩
    rcases le_or_gt (qbM θ) b with h | h
    · exact Or.inl ⟨hθ, h1, h⟩
    · exact Or.inr ⟨hθ, h, h2⟩

theorem qbM_strict_band_union_closed_right {a b c : ℝ}
    (hab : a < b) (hbc : b ≤ c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ qbM θ ∧ qbM θ ≤ c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ c} := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨hθ, h1, h2⟩ | ⟨hθ, h1, h2⟩)
    · exact ⟨hθ, h1, le_trans (le_of_lt h2) hbc⟩
    · exact ⟨hθ, lt_of_lt_of_le hab h1, h2⟩
  · rintro ⟨hθ, h1, h2⟩
    rcases lt_or_ge (qbM θ) b with h | h
    · exact Or.inl ⟨hθ, h1, h⟩
    · exact Or.inr ⟨hθ, h, h2⟩

theorem qbM_band_diff_strict_sublevel_left {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < a} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, h1, h2⟩, fun _ hlt => absurd h1 (not_le_of_gt hlt)⟩

theorem qbM_band_diff_strict_superlevel_right {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b < qbM θ} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, h1, h2⟩, fun _ hlt => absurd h2 (not_le_of_gt hlt)⟩

theorem qbM_sublevel_inter_strict_band {a b c : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ c} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ c ∧ a < qbM θ ∧
        qbM θ < b} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hθ, h1⟩, ⟨-, h2, h3⟩⟩
    exact ⟨hθ, h1, h2, h3⟩
  · rintro ⟨hθ, h1, h2, h3⟩
    exact ⟨⟨hθ, h1⟩, ⟨hθ, h2, h3⟩⟩

theorem qbM_superlevel_inter_strict_band {a b c : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ a < qbM θ ∧
        qbM θ < b} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hθ, h1⟩, ⟨-, h2, h3⟩⟩
    exact ⟨hθ, h1, h2, h3⟩
  · rintro ⟨hθ, h1, h2, h3⟩
    exact ⟨⟨hθ, h1⟩, ⟨hθ, h2, h3⟩⟩

theorem qbM_half_open_right_inter_sublevel {a b c : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b ∧
        qbM θ ≤ c} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, ⟨-, h3⟩⟩
    exact ⟨hθ, h1, h2, h3⟩
  · rintro ⟨hθ, h1, h2, h3⟩
    exact ⟨⟨hθ, h1, h2⟩, ⟨hθ, h3⟩⟩

theorem M_band_union_twelve_chain_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d e f g h i j k l m : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i)
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ M θ ∧ M θ ≤ c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ M θ ∧ M θ ≤ d} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | d ≤ M θ ∧ M θ ≤ e} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | e ≤ M θ ∧ M θ ≤ f} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | f ≤ M θ ∧ M θ ≤ g} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | g ≤ M θ ∧ M θ ≤ h} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | h ≤ M θ ∧ M θ ≤ i} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | i ≤ M θ ∧ M θ ≤ j} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | j ≤ M θ ∧ M θ ≤ k} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | k ≤ M θ ∧ M θ ≤ l} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | l ≤ M θ ∧ M θ ≤ m} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ m} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b,
    M_band_eq_qbM_band_of_eq_qbM hM b c,
    M_band_eq_qbM_band_of_eq_qbM hM c d,
    M_band_eq_qbM_band_of_eq_qbM hM d e,
    M_band_eq_qbM_band_of_eq_qbM hM e f,
    M_band_eq_qbM_band_of_eq_qbM hM f g,
    M_band_eq_qbM_band_of_eq_qbM hM g h,
    M_band_eq_qbM_band_of_eq_qbM hM h i,
    M_band_eq_qbM_band_of_eq_qbM hM i j,
    M_band_eq_qbM_band_of_eq_qbM hM j k,
    M_band_eq_qbM_band_of_eq_qbM hM k l,
    M_band_eq_qbM_band_of_eq_qbM hM l m,
    M_band_eq_qbM_band_of_eq_qbM hM a m]
  exact qbM_band_union_twelve_chain hab hbc hcd hde hef hfg hgh hhi hij
    hjk hkl hlm

theorem M_band_diff_strict_sublevel_left_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ < a} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, h1, h2⟩, fun _ hlt => absurd h1 (not_le_of_gt hlt)⟩

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_twelve_chain
#print axioms CollatzConjecture.QBMeasure.qbM_band_union_strict_right
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_union_closed_right
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_strict_sublevel_left
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_strict_superlevel_right
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_inter_strict_band
#print axioms CollatzConjecture.QBMeasure.qbM_superlevel_inter_strict_band
#print axioms CollatzConjecture.QBMeasure.qbM_half_open_right_inter_sublevel
#print axioms CollatzConjecture.QBMeasure.M_band_union_twelve_chain_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_band_diff_strict_sublevel_left_of_eq_qbM
