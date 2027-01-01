import Collatz.Community.Ledger.QBMeasureBandStage48

/- [lean-e] Q(B) stage 49: further band algebra for qbM inside
[1, 3/2].  Eleven adjacent bands union to the wide band; a strict
band adjacent to a half-open band is strict/half-open; deleting a
strict band from a sub/superlevel leaves the remaining part; a level
inside a strict band is absorbed; a strict band inside a band meets
it in itself.  M wrappers keep M = qbM explicit, not established
here.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_union_eleven_chain {a b c d e f g h i j k l : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i)
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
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
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | k ≤ qbM θ ∧ qbM θ ≤ l} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ l} := by
  rw [qbM_band_union_ten_chain hab hbc hcd hde hef hfg hgh hhi hij hjk]
  exact qbM_band_union_adjacent (le_trans (le_trans (le_trans (le_trans
    (le_trans (le_trans (le_trans (le_trans (le_trans hab hbc) hcd) hde)
      hef) hfg) hgh) hhi) hij) hjk) hkl

theorem qbM_strict_band_union_half_open_right {a b c : ℝ}
    (hab : a < b) (hbc : b ≤ c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ qbM θ ∧ qbM θ < c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < c} := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨hθ, h1, h2⟩ | ⟨hθ, h1, h2⟩)
    · exact ⟨hθ, h1, lt_of_lt_of_le h2 hbc⟩
    · exact ⟨hθ, lt_of_lt_of_le hab h1, h2⟩
  · rintro ⟨hθ, h1, h2⟩
    rcases lt_or_ge (qbM θ) b with h | h
    · exact Or.inl ⟨hθ, h1, h⟩
    · exact Or.inr ⟨hθ, h, h2⟩

theorem qbM_half_open_union_strict_band_left {a b c : ℝ}
    (hca : c < a) (hab : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c < qbM θ ∧ qbM θ ≤ a} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c < qbM θ ∧ qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨hθ, h1, h2⟩ | ⟨hθ, h1, h2⟩)
    · exact ⟨hθ, h1, le_trans h2 hab⟩
    · exact ⟨hθ, lt_trans hca h1, h2⟩
  · rintro ⟨hθ, h1, h2⟩
    rcases le_or_gt (qbM θ) a with h | h
    · exact Or.inl ⟨hθ, h1, h⟩
    · exact Or.inr ⟨hθ, h, h2⟩

theorem qbM_sublevel_diff_strict_band {a b : ℝ} (hab : a < b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ a ∨ qbM θ = b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h2⟩, h3⟩
    rcases le_or_gt (qbM θ) a with h | h
    · exact ⟨hθ, Or.inl h⟩
    · rcases eq_or_lt_of_le h2 with h' | h'
      · exact ⟨hθ, Or.inr h'⟩
      · exact absurd h' (h3 hθ h)
  · rintro ⟨hθ, h | h⟩
    · exact ⟨⟨hθ, le_trans h (le_of_lt hab)⟩,
        fun _ hlt _ => absurd h (not_le_of_gt hlt)⟩
    · exact ⟨⟨hθ, h.le⟩, fun _ _ hlt => absurd h (ne_of_lt hlt)⟩

theorem qbM_superlevel_diff_strict_band {a b : ℝ} (hab : a < b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a ∨ b ≤ qbM θ} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1⟩, h3⟩
    rcases le_or_gt b (qbM θ) with h | h
    · exact ⟨hθ, Or.inr h⟩
    · rcases eq_or_lt_of_le h1 with h' | h'
      · exact ⟨hθ, Or.inl h'.symm⟩
      · exact absurd h (h3 hθ h')
  · rintro ⟨hθ, h | h⟩
    · exact ⟨⟨hθ, h.ge⟩, fun _ hlt _ => absurd h (ne_of_gt hlt)⟩
    · exact ⟨⟨hθ, le_trans (le_of_lt hab) h⟩,
        fun _ _ hlt => absurd h (not_le_of_gt hlt)⟩

theorem qbM_level_union_strict_band_of_mem {a b c : ℝ}
    (hac : a < c) (hcb : c < b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = c} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨hθ, h⟩ | h)
    · exact ⟨hθ, h ▸ hac, h ▸ hcb⟩
    · exact h
  · intro h
    exact Or.inr h

theorem qbM_strict_band_inter_band_of_le {a b c : ℝ}
    (hac : a ≤ c) (hcb : b ≤ c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, h1, h2⟩, ⟨hθ, le_of_lt h1, le_trans (le_of_lt h2) hcb⟩⟩

theorem qbM_half_open_left_inter_superlevel {a b c : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ a < qbM θ ∧
        qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, ⟨-, h3⟩⟩
    exact ⟨hθ, h3, h1, h2⟩
  · rintro ⟨hθ, h1, h2, h3⟩
    exact ⟨⟨hθ, h2, h3⟩, ⟨hθ, h1⟩⟩

theorem M_band_union_eleven_chain_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d e f g h i j k l : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i)
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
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
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | k ≤ M θ ∧ M θ ≤ l} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ l} := by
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
    M_band_eq_qbM_band_of_eq_qbM hM a l]
  exact qbM_band_union_eleven_chain hab hbc hcd hde hef hfg hgh hhi hij
    hjk hkl

theorem M_sublevel_diff_strict_band_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b : ℝ} (hab : a < b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < M θ ∧ M θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ ≤ a ∨ M θ = b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h2⟩, h3⟩
    rcases le_or_gt (M θ) a with h | h
    · exact ⟨hθ, Or.inl h⟩
    · rcases eq_or_lt_of_le h2 with h' | h'
      · exact ⟨hθ, Or.inr h'⟩
      · exact absurd h' (h3 hθ h)
  · rintro ⟨hθ, h | h⟩
    · exact ⟨⟨hθ, le_trans h (le_of_lt hab)⟩,
        fun _ hlt _ => absurd h (not_le_of_gt hlt)⟩
    · exact ⟨⟨hθ, h.le⟩, fun _ _ hlt => absurd h (ne_of_lt hlt)⟩

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_eleven_chain
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_union_half_open_right
#print axioms CollatzConjecture.QBMeasure.qbM_half_open_union_strict_band_left
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_diff_strict_band
#print axioms CollatzConjecture.QBMeasure.qbM_superlevel_diff_strict_band
#print axioms CollatzConjecture.QBMeasure.qbM_level_union_strict_band_of_mem
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_inter_band_of_le
#print axioms CollatzConjecture.QBMeasure.qbM_half_open_left_inter_superlevel
#print axioms CollatzConjecture.QBMeasure.M_band_union_eleven_chain_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_sublevel_diff_strict_band_of_eq_qbM
