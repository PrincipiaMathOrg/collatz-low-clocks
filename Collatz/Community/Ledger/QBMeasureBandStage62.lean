import Collatz.Community.Ledger.QBMeasureBandStage61

/- [lean-e] Q(B) stage 62: further band algebra for qbM inside
[1, 3/2].  Twenty-four adjacent bands union to the wide band;
closed half-lines minus a band are the outer strict half-line,
a strict band minus a containing half-open band is empty,
half-open bands minus an outer closed half-line are unchanged,
a level minus a closed half-line not containing it is unchanged,
and strict half-lines minus a strict band are the outer closed
half-line.  M wrappers keep M = qbM explicit, not established
here.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_union_twenty_four_chain {a b c d e f g h i j k l m n o p q r s t u v w x y : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) (hno : n ≤ o) (hop : o ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) :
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
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | u ≤ qbM θ ∧ qbM θ ≤ v} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | v ≤ qbM θ ∧ qbM θ ≤ w} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | w ≤ qbM θ ∧ qbM θ ≤ x} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x ≤ qbM θ ∧ qbM θ ≤ y} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ y} := by
  rw [qbM_band_union_twenty_three_chain hab hbc hcd hde hef hfg hgh hhi hij hjk hkl hlm hmn hno hop hpq hqr hrs hst htu huv hvw hwx]
  exact qbM_band_union_adjacent (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hab hbc) hcd) hde) hef) hfg) hgh) hhi) hij) hjk) hkl) hlm) hmn) hno) hop) hpq) hqr) hrs) hst) htu) huv) hvw) hwx) hxy

theorem qbM_sublevel_diff_band_right_eq_strict_sublevel {a b : ℝ} (h : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < a} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, hle⟩, hnot⟩
    exact ⟨hθ, lt_of_not_ge (fun hge => hnot hθ hge hle)⟩
  · rintro ⟨hθ, hlt⟩
    exact ⟨⟨hθ, le_trans hlt.le h⟩, fun _ h1 _ => absurd h1 (not_le_of_gt hlt)⟩

theorem qbM_superlevel_diff_band_left_eq_strict_superlevel {a b : ℝ} (h : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b < qbM θ} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, hge⟩, hnot⟩
    exact ⟨hθ, lt_of_not_ge (fun hle => hnot hθ hge hle)⟩
  · rintro ⟨hθ, hlt⟩
    exact ⟨⟨hθ, le_trans h hlt.le⟩, fun _ _ h2 => absurd h2 (not_le_of_gt hlt)⟩

theorem qbM_strict_band_diff_half_open_left_eq_empty {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} =
      ∅ := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hθ, h1, h2⟩ hnot
  exact hnot hθ h1 h2.le

theorem qbM_strict_band_diff_half_open_right_eq_empty {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} =
      ∅ := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hθ, h1, h2⟩ hnot
  exact hnot hθ h1.le h2

theorem qbM_half_open_left_diff_sublevel_left_eq_half_open_left {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ a} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, h1, h2⟩, fun _ hle => absurd hle (not_le_of_gt h1)⟩

theorem qbM_half_open_right_diff_superlevel_right_eq_half_open_right {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ qbM θ} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨⟨hθ, h1, h2⟩, fun _ hge => absurd hge (not_le_of_gt h2)⟩

theorem qbM_level_diff_sublevel_eq_level_of_lt {b c : ℝ} (h : b < c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = c} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = c} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨hθc, -⟩
    exact hθc
  · rintro ⟨hθ, heq⟩
    exact ⟨⟨hθ, heq⟩, fun _ hle => absurd hle (by rw [heq]; exact not_le_of_gt h)⟩

theorem qbM_level_diff_superlevel_eq_level_of_lt {a c : ℝ} (h : c < a) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = c} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = c} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨hθc, -⟩
    exact hθc
  · rintro ⟨hθ, heq⟩
    exact ⟨⟨hθ, heq⟩, fun _ hge => absurd hge (by rw [heq]; exact not_le_of_gt h)⟩

theorem qbM_strict_sublevel_diff_strict_band_eq_sublevel_left {a b : ℝ} (h : a < b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ a} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, hlt⟩, hnot⟩
    exact ⟨hθ, le_of_not_gt (fun hgt => hnot hθ hgt hlt)⟩
  · rintro ⟨hθ, hle⟩
    exact ⟨⟨hθ, lt_of_le_of_lt hle h⟩, fun _ h1 _ => absurd hle (not_le_of_gt h1)⟩

theorem qbM_strict_superlevel_diff_strict_band_eq_superlevel_right {a b : ℝ} (h : a < b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | b ≤ qbM θ} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, hgt⟩, hnot⟩
    exact ⟨hθ, le_of_not_gt (fun hlt => hnot hθ hgt hlt)⟩
  · rintro ⟨hθ, hge⟩
    exact ⟨⟨hθ, lt_of_lt_of_le h hge⟩, fun _ _ h2 => absurd hge (not_le_of_gt h2)⟩

theorem M_band_union_twenty_four_chain_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d e f g h i j k l m n o p q r s t u v w x y : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) (hno : n ≤ o) (hop : o ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) :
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
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | u ≤ M θ ∧ M θ ≤ v} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | v ≤ M θ ∧ M θ ≤ w} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | w ≤ M θ ∧ M θ ≤ x} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x ≤ M θ ∧ M θ ≤ y} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ y} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b, M_band_eq_qbM_band_of_eq_qbM hM b c, M_band_eq_qbM_band_of_eq_qbM hM c d, M_band_eq_qbM_band_of_eq_qbM hM d e, M_band_eq_qbM_band_of_eq_qbM hM e f, M_band_eq_qbM_band_of_eq_qbM hM f g, M_band_eq_qbM_band_of_eq_qbM hM g h, M_band_eq_qbM_band_of_eq_qbM hM h i, M_band_eq_qbM_band_of_eq_qbM hM i j, M_band_eq_qbM_band_of_eq_qbM hM j k, M_band_eq_qbM_band_of_eq_qbM hM k l, M_band_eq_qbM_band_of_eq_qbM hM l m, M_band_eq_qbM_band_of_eq_qbM hM m n, M_band_eq_qbM_band_of_eq_qbM hM n o, M_band_eq_qbM_band_of_eq_qbM hM o p, M_band_eq_qbM_band_of_eq_qbM hM p q, M_band_eq_qbM_band_of_eq_qbM hM q r, M_band_eq_qbM_band_of_eq_qbM hM r s, M_band_eq_qbM_band_of_eq_qbM hM s t, M_band_eq_qbM_band_of_eq_qbM hM t u, M_band_eq_qbM_band_of_eq_qbM hM u v, M_band_eq_qbM_band_of_eq_qbM hM v w, M_band_eq_qbM_band_of_eq_qbM hM w x, M_band_eq_qbM_band_of_eq_qbM hM x y, M_band_eq_qbM_band_of_eq_qbM hM a y]
  exact qbM_band_union_twenty_four_chain hab hbc hcd hde hef hfg hgh hhi hij hjk hkl hlm hmn hno hop hpq hqr hrs hst htu huv hvw hwx hxy

theorem M_sublevel_diff_band_right_eq_strict_sublevel_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b : ℝ} (h : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ < a} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, hle⟩, hnot⟩
    exact ⟨hθ, lt_of_not_ge (fun hge => hnot hθ hge hle)⟩
  · rintro ⟨hθ, hlt⟩
    exact ⟨⟨hθ, le_trans hlt.le h⟩, fun _ h1 _ => absurd h1 (not_le_of_gt hlt)⟩

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_twenty_four_chain
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_diff_band_right_eq_strict_sublevel
#print axioms CollatzConjecture.QBMeasure.qbM_superlevel_diff_band_left_eq_strict_superlevel
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_diff_half_open_left_eq_empty
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_diff_half_open_right_eq_empty
#print axioms CollatzConjecture.QBMeasure.qbM_half_open_left_diff_sublevel_left_eq_half_open_left
#print axioms CollatzConjecture.QBMeasure.qbM_half_open_right_diff_superlevel_right_eq_half_open_right
#print axioms CollatzConjecture.QBMeasure.qbM_level_diff_sublevel_eq_level_of_lt
#print axioms CollatzConjecture.QBMeasure.qbM_level_diff_superlevel_eq_level_of_lt
#print axioms CollatzConjecture.QBMeasure.qbM_strict_sublevel_diff_strict_band_eq_sublevel_left
#print axioms CollatzConjecture.QBMeasure.qbM_strict_superlevel_diff_strict_band_eq_superlevel_right
#print axioms CollatzConjecture.QBMeasure.M_band_union_twenty_four_chain_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_sublevel_diff_band_right_eq_strict_sublevel_of_eq_qbM
