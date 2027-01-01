import Collatz.Community.Ledger.QBMeasureBandStage58

/- [lean-e] Q(B) stage 59: further band algebra for qbM inside
[1, 3/2].  Twenty-one adjacent bands union to the wide band;
nested half-lines/bands/levels differ by empty, a half-open band,
or the level itself; a band is unchanged by deleting the strict
half-lines outside its endpoints.  M wrappers keep M = qbM
explicit, not established here.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_union_twenty_one_chain {a b c d e f g h i j k l m n o p q r s t u v : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) (hno : n ≤ o) (hop : o ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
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
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | q ≤ qbM θ ∧ qbM θ ≤ r} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | r ≤ qbM θ ∧ qbM θ ≤ s} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | s ≤ qbM θ ∧ qbM θ ≤ t} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | t ≤ qbM θ ∧ qbM θ ≤ u} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | u ≤ qbM θ ∧ qbM θ ≤ v} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ v} := by
  rw [qbM_band_union_twenty_chain hab hbc hcd hde hef hfg hgh hhi hij hjk hkl hlm hmn hno hop hpq hqr hrs hst htu]
  exact qbM_band_union_adjacent (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hab hbc) hcd) hde) hef) hfg) hgh) hhi) hij) hjk) hkl) hlm) hmn) hno) hop) hpq) hqr) hrs) hst) htu) huv

theorem qbM_sublevel_diff_sublevel_eq_empty_of_le {b c : ℝ} (h : b ≤ c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ c} =
      ∅ := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hθ, h2⟩ hnot
  exact hnot hθ (le_trans h2 h)

theorem qbM_superlevel_diff_superlevel_eq_empty_of_le {a c : ℝ} (h : c ≤ a) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ} =
      ∅ := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hθ, h1⟩ hnot
  exact hnot hθ (le_trans h h1)

theorem qbM_strict_sublevel_diff_strict_sublevel_eq_empty_of_le {a b : ℝ} (h : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < a} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < b} =
      ∅ := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hθ, h1⟩ hnot
  exact hnot hθ (lt_of_lt_of_le h1 h)

theorem qbM_strict_superlevel_diff_strict_superlevel_eq_empty_of_le {a b : ℝ} (h : b ≤ a) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b < qbM θ} =
      ∅ := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hθ, h1⟩ hnot
  exact hnot hθ (lt_of_le_of_lt h h1)

theorem qbM_band_diff_band_left_eq_half_open_right {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c < qbM θ ∧ qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, hnot⟩
    refine ⟨hθ, ?_, h2⟩
    by_contra hle
    exact hnot hθ h1 (not_lt.mp hle)
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, le_trans hac h1.le, h2⟩, fun _ _ hle => absurd hle (not_le_of_gt h1)⟩

theorem qbM_band_diff_band_right_eq_half_open_left {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < c} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, hnot⟩
    refine ⟨hθ, h1, ?_⟩
    by_contra hle
    push_neg at hle
    exact hnot hθ hle h2
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, h1, le_trans h2.le hcb⟩, fun _ hge _ => absurd hge (not_le_of_gt h2)⟩

theorem qbM_level_diff_level_eq_level_of_ne {a b : ℝ} (h : a ≠ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨h1, -⟩
    exact h1
  · rintro ⟨hθ, rfl⟩
    exact ⟨⟨hθ, rfl⟩, fun _ heq => h heq⟩

theorem qbM_band_diff_strict_sublevel_left_eq_band {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < a} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, h1, h2⟩, fun _ hlt => absurd hlt (not_lt_of_ge h1)⟩

theorem qbM_band_diff_strict_superlevel_right_eq_band {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b < qbM θ} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, h1, h2⟩, fun _ hgt => absurd hgt (not_lt_of_ge h2)⟩

theorem M_band_union_twenty_one_chain_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d e f g h i j k l m n o p q r s t u v : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) (hno : n ≤ o) (hop : o ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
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
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | q ≤ M θ ∧ M θ ≤ r} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | r ≤ M θ ∧ M θ ≤ s} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | s ≤ M θ ∧ M θ ≤ t} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | t ≤ M θ ∧ M θ ≤ u} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | u ≤ M θ ∧ M θ ≤ v} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ v} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b, M_band_eq_qbM_band_of_eq_qbM hM b c, M_band_eq_qbM_band_of_eq_qbM hM c d, M_band_eq_qbM_band_of_eq_qbM hM d e, M_band_eq_qbM_band_of_eq_qbM hM e f, M_band_eq_qbM_band_of_eq_qbM hM f g, M_band_eq_qbM_band_of_eq_qbM hM g h, M_band_eq_qbM_band_of_eq_qbM hM h i, M_band_eq_qbM_band_of_eq_qbM hM i j, M_band_eq_qbM_band_of_eq_qbM hM j k, M_band_eq_qbM_band_of_eq_qbM hM k l, M_band_eq_qbM_band_of_eq_qbM hM l m, M_band_eq_qbM_band_of_eq_qbM hM m n, M_band_eq_qbM_band_of_eq_qbM hM n o, M_band_eq_qbM_band_of_eq_qbM hM o p, M_band_eq_qbM_band_of_eq_qbM hM p q, M_band_eq_qbM_band_of_eq_qbM hM q r, M_band_eq_qbM_band_of_eq_qbM hM r s, M_band_eq_qbM_band_of_eq_qbM hM s t, M_band_eq_qbM_band_of_eq_qbM hM t u, M_band_eq_qbM_band_of_eq_qbM hM u v, M_band_eq_qbM_band_of_eq_qbM hM a v]
  exact qbM_band_union_twenty_one_chain hab hbc hcd hde hef hfg hgh hhi hij hjk hkl hlm hmn hno hop hpq hqr hrs hst htu huv

theorem M_band_diff_strict_sublevel_left_eq_band_of_eq_qbM {M : ℝ → ℝ}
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
    exact ⟨⟨hθ, h1, h2⟩, fun _ hlt => absurd hlt (not_lt_of_ge h1)⟩

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_twenty_one_chain
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_diff_sublevel_eq_empty_of_le
#print axioms CollatzConjecture.QBMeasure.qbM_superlevel_diff_superlevel_eq_empty_of_le
#print axioms CollatzConjecture.QBMeasure.qbM_strict_sublevel_diff_strict_sublevel_eq_empty_of_le
#print axioms CollatzConjecture.QBMeasure.qbM_strict_superlevel_diff_strict_superlevel_eq_empty_of_le
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_band_left_eq_half_open_right
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_band_right_eq_half_open_left
#print axioms CollatzConjecture.QBMeasure.qbM_level_diff_level_eq_level_of_ne
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_strict_sublevel_left_eq_band
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_strict_superlevel_right_eq_band
#print axioms CollatzConjecture.QBMeasure.M_band_union_twenty_one_chain_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_band_diff_strict_sublevel_left_eq_band_of_eq_qbM
