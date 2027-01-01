import Collatz.Community.Ledger.QBMeasureBandStage64

/- [lean-e] Q(B) stage 65: further band algebra for qbM inside
[1, 3/2].  Twenty-seven adjacent bands union to the wide band;
bands and strict bands minus a containing closed half-line are
empty, a level inside a half-open band minus that band is empty,
a band minus a half-open band is the remaining endpoint level,
and closed half-lines minus an outside level are unchanged.
M wrappers keep M = qbM explicit, not established here.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_union_twenty_seven_chain {a b c d e f g h i j k l m n o p q r s t u v w x y z aa ab : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) (hno : n ≤ o) (hop : o ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) (haaab : aa ≤ ab) :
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
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x ≤ qbM θ ∧ qbM θ ≤ y} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ qbM θ ∧ qbM θ ≤ z} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | z ≤ qbM θ ∧ qbM θ ≤ aa} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | aa ≤ qbM θ ∧ qbM θ ≤ ab} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ ab} := by
  rw [qbM_band_union_twenty_six_chain hab hbc hcd hde hef hfg hgh hhi hij hjk hkl hlm hmn hno hop hpq hqr hrs hst htu huv hvw hwx hxy hyz hzaa]
  exact qbM_band_union_adjacent (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hab hbc) hcd) hde) hef) hfg) hgh) hhi) hij) hjk) hkl) hlm) hmn) hno) hop) hpq) hqr) hrs) hst) htu) huv) hvw) hwx) hxy) hyz) hzaa) haaab

theorem qbM_band_diff_sublevel_at_right_eq_empty {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ b} =
      ∅ := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hθ, h1, h2⟩ hnot
  exact hnot hθ h2

theorem qbM_band_diff_superlevel_at_left_eq_empty {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} =
      ∅ := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hθ, h1, h2⟩ hnot
  exact hnot hθ h1

theorem qbM_strict_band_diff_sublevel_at_right_eq_empty {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ b} =
      ∅ := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hθ, h1, h2⟩ hnot
  exact hnot hθ (le_of_lt h2)

theorem qbM_strict_band_diff_superlevel_at_left_eq_empty {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} =
      ∅ := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hθ, h1, h2⟩ hnot
  exact hnot hθ (le_of_lt h1)

theorem qbM_level_diff_half_open_left_eq_empty_of_mem {a b c : ℝ} (ha : a < c) (hb : c ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = c} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} =
      ∅ := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hθ, heq⟩ hnot
  exact hnot hθ (by rw [heq]; exact ha) (by rw [heq]; exact hb)

theorem qbM_level_diff_half_open_right_eq_empty_of_mem {a b c : ℝ} (ha : a ≤ c) (hb : c < b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = c} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} =
      ∅ := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hθ, heq⟩ hnot
  exact hnot hθ (by rw [heq]; exact ha) (by rw [heq]; exact hb)

theorem qbM_band_diff_half_open_left_eq_level_left_of_le {a b : ℝ} (hab : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = a} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, hnot⟩
    exact ⟨hθ, le_antisymm (not_lt.mp (fun hlt => hnot hθ hlt h2)) h1⟩
  · rintro ⟨hθ, heq⟩
    exact ⟨⟨hθ, le_of_eq heq.symm, by rw [heq]; exact hab⟩,
      fun _ hlt => absurd (heq ▸ hlt) (lt_irrefl a)⟩

theorem qbM_band_diff_half_open_right_eq_level_right_of_le {a b : ℝ} (hab : a ≤ b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨⟨hθ, h1, h2⟩, hnot⟩
    exact ⟨hθ, le_antisymm h2 (not_lt.mp (fun hlt => hnot hθ h1 hlt))⟩
  · rintro ⟨hθ, heq⟩
    exact ⟨⟨hθ, by rw [heq]; exact hab, le_of_eq heq⟩,
      fun _ _ hlt => absurd (heq ▸ hlt) (lt_irrefl b)⟩

theorem qbM_sublevel_diff_level_outside_eq_sublevel {b c : ℝ} (h : b < c) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨hθ, h1⟩
    exact ⟨⟨hθ, h1⟩, fun _ heq => absurd heq (ne_of_lt (lt_of_le_of_lt h1 h))⟩

theorem qbM_superlevel_diff_level_outside_eq_superlevel {a c : ℝ} (h : c < a) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = c} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨hθ, h1⟩
    exact ⟨⟨hθ, h1⟩, fun _ heq => absurd heq (ne_of_gt (lt_of_lt_of_le h h1))⟩

theorem M_band_union_twenty_seven_chain_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d e f g h i j k l m n o p q r s t u v w x y z aa ab : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) (hno : n ≤ o) (hop : o ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) (haaab : aa ≤ ab) :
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
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x ≤ M θ ∧ M θ ≤ y} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ M θ ∧ M θ ≤ z} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | z ≤ M θ ∧ M θ ≤ aa} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | aa ≤ M θ ∧ M θ ≤ ab} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ ab} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b, M_band_eq_qbM_band_of_eq_qbM hM b c, M_band_eq_qbM_band_of_eq_qbM hM c d, M_band_eq_qbM_band_of_eq_qbM hM d e, M_band_eq_qbM_band_of_eq_qbM hM e f, M_band_eq_qbM_band_of_eq_qbM hM f g, M_band_eq_qbM_band_of_eq_qbM hM g h, M_band_eq_qbM_band_of_eq_qbM hM h i, M_band_eq_qbM_band_of_eq_qbM hM i j, M_band_eq_qbM_band_of_eq_qbM hM j k, M_band_eq_qbM_band_of_eq_qbM hM k l, M_band_eq_qbM_band_of_eq_qbM hM l m, M_band_eq_qbM_band_of_eq_qbM hM m n, M_band_eq_qbM_band_of_eq_qbM hM n o, M_band_eq_qbM_band_of_eq_qbM hM o p, M_band_eq_qbM_band_of_eq_qbM hM p q, M_band_eq_qbM_band_of_eq_qbM hM q r, M_band_eq_qbM_band_of_eq_qbM hM r s, M_band_eq_qbM_band_of_eq_qbM hM s t, M_band_eq_qbM_band_of_eq_qbM hM t u, M_band_eq_qbM_band_of_eq_qbM hM u v, M_band_eq_qbM_band_of_eq_qbM hM v w, M_band_eq_qbM_band_of_eq_qbM hM w x, M_band_eq_qbM_band_of_eq_qbM hM x y, M_band_eq_qbM_band_of_eq_qbM hM y z, M_band_eq_qbM_band_of_eq_qbM hM z aa, M_band_eq_qbM_band_of_eq_qbM hM aa ab, M_band_eq_qbM_band_of_eq_qbM hM a ab]
  exact qbM_band_union_twenty_seven_chain hab hbc hcd hde hef hfg hgh hhi hij hjk hkl hlm hmn hno hop hpq hqr hrs hst htu huv hvw hwx hxy hyz hzaa haaab

theorem M_band_diff_sublevel_at_right_eq_empty_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ ≤ b} =
      ∅ := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hθ, h1, h2⟩ hnot
  exact hnot hθ h2

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_twenty_seven_chain
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_sublevel_at_right_eq_empty
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_superlevel_at_left_eq_empty
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_diff_sublevel_at_right_eq_empty
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_diff_superlevel_at_left_eq_empty
#print axioms CollatzConjecture.QBMeasure.qbM_level_diff_half_open_left_eq_empty_of_mem
#print axioms CollatzConjecture.QBMeasure.qbM_level_diff_half_open_right_eq_empty_of_mem
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_half_open_left_eq_level_left_of_le
#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_half_open_right_eq_level_right_of_le
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_diff_level_outside_eq_sublevel
#print axioms CollatzConjecture.QBMeasure.qbM_superlevel_diff_level_outside_eq_superlevel
#print axioms CollatzConjecture.QBMeasure.M_band_union_twenty_seven_chain_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_band_diff_sublevel_at_right_eq_empty_of_eq_qbM
