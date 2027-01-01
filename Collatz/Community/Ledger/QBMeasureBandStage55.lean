import Collatz.Community.Ledger.QBMeasureBandStage54

/- [lean-e] Q(B) stage 55: further band algebra for qbM inside
[1, 3/2].  Seventeen adjacent bands union to the wide band;
half-open bands meet strict bands in conjunctions; deleting a
strict band from a half-open band leaves the closed endpoint
level; deleting a half-open band from a sub/superlevel leaves
the strict opposite side plus the far endpoint level; strict
sub/superlevels are unchanged by deleting a band beyond them.
M wrappers keep M = qbM explicit, not established here.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_union_seventeen_chain {a b c d e f g h i j k l m n o p q r : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) (hno : n ≤ o) (hop : o ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) :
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
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | l ≤ qbM θ ∧ qbM θ ≤ m} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | m ≤ qbM θ ∧ qbM θ ≤ n} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | n ≤ qbM θ ∧ qbM θ ≤ o} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | o ≤ qbM θ ∧ qbM θ ≤ p} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | p ≤ qbM θ ∧ qbM θ ≤ q} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | q ≤ qbM θ ∧ qbM θ ≤ r} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ r} := by
  rw [qbM_band_union_sixteen_chain hab hbc hcd hde hef hfg hgh hhi hij hjk hkl hlm hmn hno hop hpq]
  exact qbM_band_union_adjacent (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hab hbc) hcd) hde) hef) hfg) hgh) hhi) hij) hjk) hkl) hlm) hmn) hno) hop) hpq) hqr

theorem qbM_half_open_left_inter_strict_band {a b c d : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c < qbM θ ∧ qbM θ < d} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b ∧
        c < qbM θ ∧ qbM θ < d} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, ⟨-, h3, h4⟩⟩
    exact ⟨hθ, h1, h2, h3, h4⟩
  · rintro ⟨hθ, h1, h2, h3, h4⟩
    exact ⟨⟨hθ, h1, h2⟩, ⟨hθ, h3, h4⟩⟩

theorem qbM_half_open_right_inter_strict_band {a b c d : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c < qbM θ ∧ qbM θ < d} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b ∧
        c < qbM θ ∧ qbM θ < d} := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, ⟨-, h3, h4⟩⟩
    exact ⟨hθ, h1, h2, h3, h4⟩
  · rintro ⟨hθ, h1, h2, h3, h4⟩
    exact ⟨⟨hθ, h1, h2⟩, ⟨hθ, h3, h4⟩⟩

theorem qbM_half_open_left_diff_strict_band_eq_level_right {a b : ℝ} (hab : a < b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, hnot⟩
    exact ⟨hθ, le_antisymm h2 (le_of_not_gt (fun hlt => hnot hθ h1 hlt))⟩
  · rintro ⟨hθ, rfl⟩
    exact ⟨⟨hθ, hab, le_refl _⟩, fun _ _ hlt => absurd hlt (lt_irrefl _)⟩

theorem qbM_half_open_right_diff_strict_band_eq_level_left {a b : ℝ} (hab : a < b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, hnot⟩
    exact ⟨hθ, le_antisymm (le_of_not_gt (fun hlt => hnot hθ hlt h2)) h1⟩
  · rintro ⟨hθ, rfl⟩
    exact ⟨⟨hθ, le_refl _, hab⟩, fun _ hlt _ => absurd hlt (lt_irrefl _)⟩

theorem qbM_sublevel_diff_half_open_right {a b : ℝ} (hab : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < a} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h2⟩, hnot⟩
    rcases lt_or_eq_of_le h2 with hlt | heq
    · exact Or.inl ⟨hθ, lt_of_not_ge (fun h1 => hnot hθ h1 hlt)⟩
    · exact Or.inr ⟨hθ, heq⟩
  · rintro (⟨hθ, h1⟩ | ⟨hθ, rfl⟩)
    · exact ⟨⟨hθ, le_trans h1.le hab⟩,
        fun _ hge _ => absurd hge (not_le_of_gt h1)⟩
    · exact ⟨⟨hθ, le_refl _⟩, fun _ _ hlt => absurd hlt (lt_irrefl _)⟩

theorem qbM_superlevel_diff_half_open_left {a b : ℝ} (hab : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b < qbM θ} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1⟩, hnot⟩
    rcases lt_or_eq_of_le h1 with hlt | heq
    · exact Or.inr ⟨hθ, lt_of_not_ge (fun h2 => hnot hθ hlt h2)⟩
    · exact Or.inl ⟨hθ, heq.symm⟩
  · rintro (⟨hθ, rfl⟩ | ⟨hθ, h2⟩)
    · exact ⟨⟨hθ, le_refl _⟩, fun _ hlt _ => absurd hlt (lt_irrefl _)⟩
    · exact ⟨⟨hθ, le_trans hab h2.le⟩,
        fun _ _ hle => absurd hle (not_le_of_gt h2)⟩

theorem qbM_strict_sublevel_diff_band {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < a} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < a} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨hθ, h1⟩
    exact ⟨⟨hθ, h1⟩, fun _ hge _ => absurd hge (not_le_of_gt h1)⟩

theorem qbM_strict_superlevel_diff_band {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b < qbM θ} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b < qbM θ} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨hθ, h2⟩
    exact ⟨⟨hθ, h2⟩, fun _ _ hle => absurd hle (not_le_of_gt h2)⟩

theorem M_band_union_seventeen_chain_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d e f g h i j k l m n o p q r : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) (hno : n ≤ o) (hop : o ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) :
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
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | l ≤ M θ ∧ M θ ≤ m} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | m ≤ M θ ∧ M θ ≤ n} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | n ≤ M θ ∧ M θ ≤ o} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | o ≤ M θ ∧ M θ ≤ p} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | p ≤ M θ ∧ M θ ≤ q} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | q ≤ M θ ∧ M θ ≤ r} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ r} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b, M_band_eq_qbM_band_of_eq_qbM hM b c, M_band_eq_qbM_band_of_eq_qbM hM c d, M_band_eq_qbM_band_of_eq_qbM hM d e, M_band_eq_qbM_band_of_eq_qbM hM e f, M_band_eq_qbM_band_of_eq_qbM hM f g, M_band_eq_qbM_band_of_eq_qbM hM g h, M_band_eq_qbM_band_of_eq_qbM hM h i, M_band_eq_qbM_band_of_eq_qbM hM i j, M_band_eq_qbM_band_of_eq_qbM hM j k, M_band_eq_qbM_band_of_eq_qbM hM k l, M_band_eq_qbM_band_of_eq_qbM hM l m, M_band_eq_qbM_band_of_eq_qbM hM m n, M_band_eq_qbM_band_of_eq_qbM hM n o, M_band_eq_qbM_band_of_eq_qbM hM o p, M_band_eq_qbM_band_of_eq_qbM hM p q, M_band_eq_qbM_band_of_eq_qbM hM q r, M_band_eq_qbM_band_of_eq_qbM hM a r]
  exact qbM_band_union_seventeen_chain hab hbc hcd hde hef hfg hgh hhi hij hjk hkl hlm hmn hno hop hpq hqr

theorem M_sublevel_diff_half_open_right_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b : ℝ} (hab : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ < a} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h2⟩, hnot⟩
    rcases lt_or_eq_of_le h2 with hlt | heq
    · exact Or.inl ⟨hθ, lt_of_not_ge (fun h1 => hnot hθ h1 hlt)⟩
    · exact Or.inr ⟨hθ, heq⟩
  · rintro (⟨hθ, h1⟩ | ⟨hθ, rfl⟩)
    · exact ⟨⟨hθ, le_trans h1.le hab⟩,
        fun _ hge _ => absurd hge (not_le_of_gt h1)⟩
    · exact ⟨⟨hθ, le_refl _⟩, fun _ _ hlt => absurd hlt (lt_irrefl _)⟩

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_seventeen_chain
#print axioms CollatzConjecture.QBMeasure.qbM_half_open_left_inter_strict_band
#print axioms CollatzConjecture.QBMeasure.qbM_half_open_right_inter_strict_band
#print axioms CollatzConjecture.QBMeasure.qbM_half_open_left_diff_strict_band_eq_level_right
#print axioms CollatzConjecture.QBMeasure.qbM_half_open_right_diff_strict_band_eq_level_left
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_diff_half_open_right
#print axioms CollatzConjecture.QBMeasure.qbM_superlevel_diff_half_open_left
#print axioms CollatzConjecture.QBMeasure.qbM_strict_sublevel_diff_band
#print axioms CollatzConjecture.QBMeasure.qbM_strict_superlevel_diff_band
#print axioms CollatzConjecture.QBMeasure.M_band_union_seventeen_chain_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_sublevel_diff_half_open_right_of_eq_qbM
