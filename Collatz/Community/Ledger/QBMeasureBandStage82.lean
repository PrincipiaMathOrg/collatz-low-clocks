import Collatz.Community.Ledger.QBMeasureBandStage81


/- [lean-e] Q(B) stage 82: further band algebra for qbM inside
[1, 3/2].  Forty-four adjacent bands union to the wide band;
distributive laws for closed, strict and half-open bands.
M wrappers keep M = qbM explicit, not established here.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasure


theorem qbM_band_union_forty_four_chain {a b c d e f g h i j k l m n o p q r s t u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) (hno : n ≤ o) (hop : o ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) (haaab : aa ≤ ab) (habac : ab ≤ ac) (hacad : ac ≤ ad) (hadae : ad ≤ ae) (haeaf : ae ≤ af) (hafag : af ≤ ag) (hagah : ag ≤ ah) (hahai : ah ≤ ai) (haiaj : ai ≤ aj) (hajak : aj ≤ ak) (hakal : ak ≤ al) (halam : al ≤ am) (haman : am ≤ an) (hanao : an ≤ ao) (haoap : ao ≤ ap) (hapaq : ap ≤ aq) (haqar : aq ≤ ar) (haras : ar ≤ as) :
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
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | aa ≤ qbM θ ∧ qbM θ ≤ ab} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ab ≤ qbM θ ∧ qbM θ ≤ ac} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ac ≤ qbM θ ∧ qbM θ ≤ ad} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ad ≤ qbM θ ∧ qbM θ ≤ ae} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ae ≤ qbM θ ∧ qbM θ ≤ af} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | af ≤ qbM θ ∧ qbM θ ≤ ag} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ag ≤ qbM θ ∧ qbM θ ≤ ah} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ah ≤ qbM θ ∧ qbM θ ≤ ai} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ai ≤ qbM θ ∧ qbM θ ≤ aj} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | aj ≤ qbM θ ∧ qbM θ ≤ ak} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ak ≤ qbM θ ∧ qbM θ ≤ al} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | al ≤ qbM θ ∧ qbM θ ≤ am} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | am ≤ qbM θ ∧ qbM θ ≤ an} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | an ≤ qbM θ ∧ qbM θ ≤ ao} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ao ≤ qbM θ ∧ qbM θ ≤ ap} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ap ≤ qbM θ ∧ qbM θ ≤ aq} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | aq ≤ qbM θ ∧ qbM θ ≤ ar} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ar ≤ qbM θ ∧ qbM θ ≤ as} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ as} := by

  rw [qbM_band_union_forty_three_chain hab hbc hcd hde hef hfg hgh hhi hij hjk hkl hlm hmn hno hop hpq hqr hrs hst htu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag hagah hahai haiaj hajak hakal halam haman hanao haoap hapaq haqar]

  exact qbM_band_union_adjacent (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hab hbc) hcd) hde) hef) hfg) hgh) hhi) hij) hjk) hkl) hlm) hmn) hno) hop) hpq) hqr) hrs) hst) htu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj) hajak) hakal) halam) haman) hanao) haoap) hapaq) haqar) haras

theorem qbM_band_inter_strict_union_strict_distrib {a b : ℝ}:
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∪ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b}) =
      ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b}) ∪
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b}) := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
  tauto

theorem qbM_band_union_strict_inter_strict_distrib {a b : ℝ}:
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b}) =
      ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b}) ∩
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b}) := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
  tauto

theorem qbM_band_inter_half_open_left_union_half_open_left_distrib {a b : ℝ}:
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} ∪ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b}) =
      ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b}) ∪
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b}) := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
  tauto

theorem qbM_band_union_half_open_left_inter_half_open_left_distrib {a b : ℝ}:
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b}) =
      ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b}) ∩
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b}) := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
  tauto

theorem qbM_band_inter_half_open_right_union_half_open_right_distrib {a b : ℝ}:
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} ∪ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b}) =
      ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b}) ∪
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b}) := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
  tauto

theorem qbM_band_union_half_open_right_inter_half_open_right_distrib {a b : ℝ}:
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b}) =
      ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b}) ∩
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b}) := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
  tauto

theorem qbM_strict_band_inter_band_union_band_distrib {a b : ℝ}:
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∩
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b}) =
      ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b}) ∪
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b}) := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
  tauto

theorem qbM_strict_band_union_band_inter_band_distrib {a b : ℝ}:
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∪
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b}) =
      ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∪ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b}) ∩
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ∪ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b}) := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
  tauto

theorem M_band_union_forty_four_chain_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d e f g h i j k l m n o p q r s t u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) (hhi : h ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) (hno : n ≤ o) (hop : o ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) (haaab : aa ≤ ab) (habac : ab ≤ ac) (hacad : ac ≤ ad) (hadae : ad ≤ ae) (haeaf : ae ≤ af) (hafag : af ≤ ag) (hagah : ag ≤ ah) (hahai : ah ≤ ai) (haiaj : ai ≤ aj) (hajak : aj ≤ ak) (hakal : ak ≤ al) (halam : al ≤ am) (haman : am ≤ an) (hanao : an ≤ ao) (haoap : ao ≤ ap) (hapaq : ap ≤ aq) (haqar : aq ≤ ar) (haras : ar ≤ as) :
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
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | aa ≤ M θ ∧ M θ ≤ ab} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ab ≤ M θ ∧ M θ ≤ ac} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ac ≤ M θ ∧ M θ ≤ ad} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ad ≤ M θ ∧ M θ ≤ ae} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ae ≤ M θ ∧ M θ ≤ af} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | af ≤ M θ ∧ M θ ≤ ag} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ag ≤ M θ ∧ M θ ≤ ah} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ah ≤ M θ ∧ M θ ≤ ai} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ai ≤ M θ ∧ M θ ≤ aj} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | aj ≤ M θ ∧ M θ ≤ ak} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ak ≤ M θ ∧ M θ ≤ al} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | al ≤ M θ ∧ M θ ≤ am} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | am ≤ M θ ∧ M θ ≤ an} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | an ≤ M θ ∧ M θ ≤ ao} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ao ≤ M θ ∧ M θ ≤ ap} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ap ≤ M θ ∧ M θ ≤ aq} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | aq ≤ M θ ∧ M θ ≤ ar} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | ar ≤ M θ ∧ M θ ≤ as} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ as} := by

  rw [M_band_eq_qbM_band_of_eq_qbM hM a b, M_band_eq_qbM_band_of_eq_qbM hM b c, M_band_eq_qbM_band_of_eq_qbM hM c d, M_band_eq_qbM_band_of_eq_qbM hM d e, M_band_eq_qbM_band_of_eq_qbM hM e f, M_band_eq_qbM_band_of_eq_qbM hM f g, M_band_eq_qbM_band_of_eq_qbM hM g h, M_band_eq_qbM_band_of_eq_qbM hM h i, M_band_eq_qbM_band_of_eq_qbM hM i j, M_band_eq_qbM_band_of_eq_qbM hM j k, M_band_eq_qbM_band_of_eq_qbM hM k l, M_band_eq_qbM_band_of_eq_qbM hM l m, M_band_eq_qbM_band_of_eq_qbM hM m n, M_band_eq_qbM_band_of_eq_qbM hM n o, M_band_eq_qbM_band_of_eq_qbM hM o p, M_band_eq_qbM_band_of_eq_qbM hM p q, M_band_eq_qbM_band_of_eq_qbM hM q r, M_band_eq_qbM_band_of_eq_qbM hM r s, M_band_eq_qbM_band_of_eq_qbM hM s t, M_band_eq_qbM_band_of_eq_qbM hM t u, M_band_eq_qbM_band_of_eq_qbM hM u v, M_band_eq_qbM_band_of_eq_qbM hM v w, M_band_eq_qbM_band_of_eq_qbM hM w x, M_band_eq_qbM_band_of_eq_qbM hM x y, M_band_eq_qbM_band_of_eq_qbM hM y z, M_band_eq_qbM_band_of_eq_qbM hM z aa, M_band_eq_qbM_band_of_eq_qbM hM aa ab, M_band_eq_qbM_band_of_eq_qbM hM ab ac, M_band_eq_qbM_band_of_eq_qbM hM ac ad, M_band_eq_qbM_band_of_eq_qbM hM ad ae, M_band_eq_qbM_band_of_eq_qbM hM ae af, M_band_eq_qbM_band_of_eq_qbM hM af ag, M_band_eq_qbM_band_of_eq_qbM hM ag ah, M_band_eq_qbM_band_of_eq_qbM hM ah ai, M_band_eq_qbM_band_of_eq_qbM hM ai aj, M_band_eq_qbM_band_of_eq_qbM hM aj ak, M_band_eq_qbM_band_of_eq_qbM hM ak al, M_band_eq_qbM_band_of_eq_qbM hM al am, M_band_eq_qbM_band_of_eq_qbM hM am an, M_band_eq_qbM_band_of_eq_qbM hM an ao, M_band_eq_qbM_band_of_eq_qbM hM ao ap, M_band_eq_qbM_band_of_eq_qbM hM ap aq, M_band_eq_qbM_band_of_eq_qbM hM aq ar, M_band_eq_qbM_band_of_eq_qbM hM ar as, M_band_eq_qbM_band_of_eq_qbM hM a as]

  exact qbM_band_union_forty_four_chain hab hbc hcd hde hef hfg hgh hhi hij hjk hkl hlm hmn hno hop hpq hqr hrs hst htu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag hagah hahai haiaj hajak hakal halam haman hanao haoap hapaq haqar haras

theorem M_band_inter_strict_union_strict_distrib_of_eq_qbM
    {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b : ℝ} :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∩
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < M θ ∧ M θ < b} ∪ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < M θ ∧ M θ < b}) =
      ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < M θ ∧ M θ < b}) ∪
        ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∩ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < M θ ∧ M θ < b}) := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
  tauto

end CollatzConjecture.QBMeasure


#print axioms CollatzConjecture.QBMeasure.qbM_band_union_forty_four_chain

#print axioms CollatzConjecture.QBMeasure.qbM_band_inter_strict_union_strict_distrib

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_strict_inter_strict_distrib

#print axioms CollatzConjecture.QBMeasure.qbM_band_inter_half_open_left_union_half_open_left_distrib

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_half_open_left_inter_half_open_left_distrib

#print axioms CollatzConjecture.QBMeasure.qbM_band_inter_half_open_right_union_half_open_right_distrib

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_half_open_right_inter_half_open_right_distrib

#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_inter_band_union_band_distrib

#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_union_band_inter_band_distrib

#print axioms CollatzConjecture.QBMeasure.M_band_union_forty_four_chain_of_eq_qbM

#print axioms CollatzConjecture.QBMeasure.M_band_inter_strict_union_strict_distrib_of_eq_qbM
