import Collatz.Community.Ledger.J8CycleWordsBase

/-!
# `J = 8` cycle words: generated case analysis, part 3

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
--+--+--, --+--+-+, --+--++-, --+--+++, --+-+---, --+-+--+, --+-+-+-, --+-+-++, --+-++--, --+-++-+, --+-+++-, --+-++++, --++----, --++---+, --++--+-, --++--++, --++-+--, --++-+-+ of the labels `(v 0, …, v 7)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J8CycleWords

set_option maxHeartbeats 4000000

theorem sub669 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A670 := loc2t (s 2 + q)
  have w671 := Wc (s 2) (s 2 + q) (by ring)
  have w672 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs673 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j6 j7 p1 p2 p3 p4 p6 p7 p0 g0 g1 g2 g3 g4 g6 g7 w671 w672 A670; rcases A670 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A670
  rcases hs673 with hs673 | hs673 | hs673
  ·
    have l674 := L3 (0) (s 2 + q) (by clear * - hs673; omega) (by clear * - hs673; omega)
    have l675 := L3 (0) (s 2 + q - 1) (by clear * - hs673; omega) (by clear * - hs673; omega)
    have A676 := loc2t (s 5 + q)
    have w677 := Wc (s 5) (s 5 + q) (by ring)
    have w678 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m4 m5 m6 m7 hlast j0 j1 j4 j6 j7 p1 p2 p4 p5 p6 p7 p0 g0 g1 g4 g6 g7 w671 w672 hs673 l674 l675 w677 w678 A676; rcases A676 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l679 := L5 (0) (s 2 + q) (by clear * - hs673; omega) (by clear * - m5 hs673; omega)
    have l680 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs673; omega) (by clear * - hs673; omega)
    have A681 := loc2t (s 0 + q)
    have w682 := Wc (s 0) (s 0 + q) (by ring)
    have w683 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs684 : s 0 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j3 j4 j6 j7 k3 k4 p1 p2 p3 p4 p6 p7 p0 g1 g6 g7 w671 w672 hs673 l679 l680 w682 w683 A681; rcases A681 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A681
    have l685 := L4 (0) (s 0 + q) (by clear * - hs684; omega) (by clear * - m0 m1 hs673; omega)
    have l686 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs684; omega) (by clear * - hs684; omega)
    have A687 := loc2t (s 1 + q)
    have w688 := Wc (s 1) (s 1 + q) (by ring)
    have w689 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs690 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs673 hs684; omega
    clear A687
    have l691 := L4 (0) (s 1 + q) (by clear * - hs690; omega) (by clear * - hs690; omega)
    have l692 := L4 (0) (s 1 + q - 1) (by clear * - hs690; omega) (by clear * - hs690; omega)
    have A693 := loc2t (s 3 + q)
    have w694 := Wc (s 3) (s 3 + q) (by ring)
    have w695 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs696 : s 3 + q = (s 7 + 0 * K) := by clear * - hq1 m1 m2 m3 m5 j0 j1 j4 j6 j7 k4 p1 p2 p3 p4 p6 p7 p0 g1 g6 g7 w671 w672 l679 l680 hs684 hs690 w694 w695 A693; rcases A693 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A693
    have l697 := L7 (0) (s 3 + q) (by clear * - hs696; omega) (by clear * - hq1 m3 hs684; omega)
    have l698 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs696; omega) (by clear * - hs696; omega)
    have A699 := loc2t (s 4 + q)
    have w700 := Wc (s 4) (s 4 + q) (by ring)
    have w701 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 j0 j1 j3 j4 j6 j7 k3 k4 p1 p2 p3 p4 p6 p7 p0 g1 g6 g7 w671 w672 l679 l680 hs684 hs690 w700 w701 A699; rcases A699 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l702 := L0 (1) (s 2 + q) (by clear * - hs673; omega) (by clear * - hs673; omega)
    have l703 := L0 (1) (s 2 + q - 1) (by clear * - hs673; omega) (by clear * - hs673; omega)
    have A704 := loc2t (s 5 + q)
    have w705 := Wc (s 5) (s 5 + q) (by ring)
    have w706 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j6 j7 p1 p6 p7 p0 g0 g1 g6 g7 hs673 w705 A704; rcases A704 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub707 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A708 := loc2t (s 2 + q)
  have w709 := Wc (s 2) (s 2 + q) (by ring)
  have w710 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs711 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j6 p1 p2 p3 p4 p6 p0 g0 g1 g2 g3 g4 g6 w709 w710 A708; rcases A708 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A708
  rcases hs711 with hs711 | hs711 | hs711 | hs711 | hs711 | hs711
  ·
    have l712 := L3 (0) (s 2 + q) (by clear * - hs711; omega) (by clear * - hs711; omega)
    have l713 := L3 (0) (s 2 + q - 1) (by clear * - hs711; omega) (by clear * - hs711; omega)
    have A714 := loc2u (s 5 - q)
    have w715 := Wc (s 5 - q) (s 5) (by ring)
    have w716 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs717 : ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 hlast j2 j4 j5 p4 p5 g2 g4 g5 w710 hs711 l713 w715 w716 A714; rcases A714 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A714
    have l718 := L3 (0) (s 5 - q) (by clear * - hs717; omega) (by clear * - hs717; omega)
    have l719 := L3 (0) (s 5 - q - 1) (by clear * - hs717; omega) (by clear * - hs717; omega)
    have A720 := loc2t (s 7 + q)
    have w721 := Wc (s 7) (s 7 + q) (by ring)
    have w722 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs723 : s 7 + q = (s 2 + 1 * K) := by clear * - hA m0 m1 m4 m5 m6 m7 hlast j0 j1 j6 p1 p2 p6 p7 p0 g0 g1 g6 w710 hs711 l713 w715 l718 w721 w722 A720; rcases A720 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A720
    have l724 := L2 (1) (s 7 + q) (by clear * - hs723; omega) (by clear * - m2 hs723; omega)
    have l725 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs723; omega) (by clear * - hs723; omega)
    have A726 := loc2t (s 5 + q)
    have w727 := Wc (s 5) (s 5 + q) (by ring)
    have w728 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs729 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hA m0 m1 m2 m4 m5 m6 m7 hlast j0 j1 j4 p1 p2 p4 p5 p0 g0 g1 g4 w710 hs711 l713 hs723 w728 A726; rcases A726 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A726
    have l730 := L1 (1) (s 5 + q) (by clear * - hs729; omega) (by clear * - hs729; omega)
    have l731 := L1 (1) (s 5 + q - 1) (by clear * - hs729; omega) (by clear * - hs729; omega)
    have A732 := loc2t (s 6 + q)
    have w733 := Wc (s 6) (s 6 + q) (by ring)
    have w734 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs735 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - m5 m6 hs723 hs729; omega
    clear A732
    have l736 := L1 (1) (s 6 + q) (by clear * - hs735; omega) (by clear * - hs735; omega)
    have l737 := L1 (1) (s 6 + q - 1) (by clear * - hs735; omega) (by clear * - hs735; omega)
    have A738 := loc2u (s 0 - q)
    have w739 := Wc (s 0 - q) (s 0) (by ring)
    have w740 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - m0 m2 m5 m7 hlast j0 j1 j4 p1 p2 p4 g0 g1 g4 w710 l713 hs717 hs723 hs729 w740 A738; rcases A738 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l741 := L5 (0) (s 2 + q) (by clear * - hs711; omega) (by clear * - m5 hs711; omega)
    have l742 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs711; omega) (by clear * - hs711; omega)
    have A743 := loc2u (s 5 - q)
    have w744 := Wc (s 5 - q) (s 5) (by ring)
    have w745 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs746 : s 5 - q = (s 2 + 0 * K) := by clear * - hs711; omega
    clear A743
    have l747 := L2 (0) (s 5 - q) (by clear * - hs711; omega) (by clear * - m2 hs711; omega)
    have l748 := L1 (0) (s 5 - q - 1) (by clear * - m1 hs711; omega) (by clear * - hs711; omega)
    have A749 := loc2t (s 5 + q)
    have w750 := Wc (s 5) (s 5 + q) (by ring)
    have w751 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs752 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 7 + 0 * K) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j5 j6 j7 k6 p1 p2 p5 p6 p7 p0 g1 g5 g7 w710 hs711 l742 w750 w751 A749; rcases A749 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A749
    rcases hs752 with hs752 | hs752 | hs752 | hs752
    ·
      have l753 := L6 (0) (s 5 + q) (by clear * - hs752; omega) (by clear * - hs752; omega)
      have l754 := L6 (0) (s 5 + q - 1) (by clear * - hs752; omega) (by clear * - hs752; omega)
      have A755 := loc2t (s 7 + q)
      have w756 := Wc (s 7) (s 7 + q) (by ring)
      have w757 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs758 : ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by clear * - hA m0 m1 m7 hlast j0 j1 j3 j4 p1 p2 p3 p4 p5 p7 p0 g0 g1 g3 g4 w710 hs711 l742 w751 hs752 l754 w756 w757 A755; rcases A755 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A755
      have l759 := L3 (1) (s 7 + q) (by clear * - hs758; omega) (by clear * - hs758; omega)
      have l760 := L3 (1) (s 7 + q - 1) (by clear * - hs758; omega) (by clear * - hs758; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p5 p7 p0 g0 g1 w710 l742 w751 l754 w756 w757 l759 l760; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p5 p7 p0 g1 w710 l742 w751 l754 w756 w757 l759 l760; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p5 p0 g0 g1 g3 w709 w710 l741 l742 w750 w751 l753 l754 w756 l759; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p5 p7 p0 g1 g3 w710 l742 w751 l754 w756 w757 l759 l760; omega
      have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 p5 p7 p0 g1 g4 w710 l742 w751 l754 w756 w757 l759 l760; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w750 w751 l753 l754; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p5 p7 p0 g1 g6 w710 l742 w751 l754 w756 w757 l759 l760; omega
      have e7 : v 7 = 1 := by clear * - j3 j7 p3 p7 g3 g7 w709 l741 w750 l753 w756 l759; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T2
    ·
      have l761 := L7 (0) (s 5 + q) (by clear * - hs752; omega) (by clear * - m7 hlast hs752; omega)
      have l762 := L6 (0) (s 5 + q - 1) (by clear * - m6 hs752; omega) (by clear * - hs752; omega)
      have A763 := loc2t (s 7 + q)
      have w764 := Wc (s 7) (s 7 + q) (by ring)
      have w765 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs766 : ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by clear * - hq2 m0 m1 m6 m7 hlast j0 j1 j3 j4 p1 p2 p3 p4 p5 p7 p0 g0 g1 g3 g4 w710 hs711 l742 w751 hs752 l762 w764 w765 A763; rcases A763 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A763
      have l767 := L3 (1) (s 7 + q) (by clear * - hs766; omega) (by clear * - hs766; omega)
      have l768 := L3 (1) (s 7 + q - 1) (by clear * - hs766; omega) (by clear * - hs766; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p5 p7 p0 g0 g1 w710 l742 w751 l762 w764 w765 l767 l768; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p5 p7 p0 g1 w710 l742 w751 l762 w764 w765 l767 l768; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p5 p7 p0 g1 g3 w710 l742 w751 l762 w764 w765 l767 l768; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p5 p7 p0 g1 g3 w710 l742 w751 l762 w764 w765 l767 l768; omega
      have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 p5 p7 p0 g1 g4 w710 l742 w751 l762 w764 w765 l767 l768; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j5 j6 k6 p1 p2 p5 p6 p7 p0 g1 g5 w710 l742 w751 l762 w764 w765 l767 l768; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p5 p7 p0 g1 g6 w710 l742 w751 l762 w764 w765 l767 l768; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w764 w765 l767 l768; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T2
    ·
      have l769 := L0 (1) (s 5 + q) (by clear * - hs752; omega) (by clear * - hs752; omega)
      have l770 := L0 (1) (s 5 + q - 1) (by clear * - hs752; omega) (by clear * - hs752; omega)
      have A771 := loc2t (s 0 + q)
      have w772 := Wc (s 0) (s 0 + q) (by ring)
      have w773 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs774 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m1 m2 m5 m6 m7 hlast j0 j1 j3 j4 j5 j6 j7 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g7 w710 l742 w751 hs752 l770 w772 w773 A771; rcases A771 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A771
      rcases hs774 with hs774 | hs774 | hs774 | hs774 | hs774
      ·
        have l775 := L0 (0) (s 0 + q) (by clear * - hs774; omega) (by clear * - hs774; omega)
        have l776 := L0 (0) (s 0 + q - 1) (by clear * - hs774; omega) (by clear * - hs774; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w773 l776; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w773 l776; omega
        have e2 : v 2 = 2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w709 w710 l741 l742 w750 w751 l769 l770; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w773 l776; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w773 l776; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w750 w751 l769 l770; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w773 l776; omega
        have e7 : v 7 = 1 := by clear * - j0 j3 j4 j6 j7 k6 p3 p4 p5 p6 p7 p0 g3 g4 g7 w709 l741 w751 l770 w773 l776; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T2
      ·
        have l777 := L1 (0) (s 0 + q) (by clear * - hs774; omega) (by clear * - m1 hs774; omega)
        have l778 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs774; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w773 l778; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w773 l778; omega
        have e2 : v 2 = 2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w709 w710 l741 l742 w750 w751 l769 l770; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w773 l778; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w773 l778; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w750 w751 l769 l770; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w773 l778; omega
        have e7 : v 7 = 1 := by clear * - j0 j3 j4 j6 j7 k6 p3 p4 p5 p6 p7 p0 g3 g4 g7 w709 l741 w751 l770 w773 l778; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T2
      ·
        have l779 := L3 (0) (s 0 + q) (by clear * - hs774; omega) (by clear * - m3 hs774; omega)
        have l780 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs774; omega) (by clear * - hs774; omega)
        have A781 := loc2t (s 7 + q)
        have w782 := Wc (s 7) (s 7 + q) (by ring)
        have w783 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs784 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 2 + 1 * K) := by clear * - hq1 m3 m5 m6 m7 hlast j0 j1 j3 j4 j6 p1 p3 p4 p5 p6 p7 p0 g0 g1 g3 g4 g6 hs711 w750 w751 hs752 l769 l770 hs774 w782 w783 A781; rcases A781 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A781
        rcases hs784 with hs784 | hs784
        ·
          have l785 := L0 (1) (s 7 + q) (by clear * - hs784; omega) (by clear * - hs784; omega)
          have l786 := L0 (1) (s 7 + q - 1) (by clear * - hs784; omega) (by clear * - hs784; omega)
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w782 l785; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w782 l785; omega
          have e2 : v 2 = 2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w709 w710 l741 l742 w750 w751 l769 l770; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w782 l785; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w782 l785; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w750 w751 l769 l770; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w782 l785; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w782 w783 l785 l786; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T2
        ·
          have l787 := L2 (1) (s 7 + q) (by clear * - hs784; omega) (by clear * - m7 hlast hs774; omega)
          have l788 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs784; omega) (by clear * - hs784; omega)
          have A789 := loc2u (s 0 - q)
          have w790 := Wc (s 0 - q) (s 0) (by ring)
          have w791 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
          have hs792 : ((s 3 - 1 * K) < s 0 - q ∧ s 0 - q < (s 4 - 1 * K)) ∨ s 0 - q = (s 4 - 1 * K) := by clear * - hq1 m1 m2 m5 m6 j0 j1 p1 p2 g0 g1 w710 l742 hs752 hs774 w790 w791 A789; rcases A789 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          clear A789
          rcases hs792 with hs792 | hs792
          ·
            have l793 := L3 (-1) (s 0 - q) (by clear * - hs792; omega) (by clear * - hs792; omega)
            have l794 := L3 (-1) (s 0 - q - 1) (by clear * - hs792; omega) (by clear * - hs792; omega)
            have e0 : v 0 = -1 := by clear * - j0 g0 w772 l779 w791 l794; omega
            have e1 : v 1 = -1 := by clear * - j0 k1 g1 w772 l779 w791 l794; omega
            have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p5 g0 g1 g3 w709 w710 l741 l742 w750 w751 l769 l770 w791 l794; omega
            have e3 : v 3 = -1 := by clear * - j0 k3 g3 w772 l779 w791 l794; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 g4 w772 l779 w791 l794; omega
            have e5 : v 5 = 1 := by clear * - j5 g5 w750 w751 l769 l770; omega
            have e6 : v 6 = -1 := by clear * - j0 k6 g6 w772 l779 w791 l794; omega
            have e7 : v 7 = 1 := by clear * - j0 j3 j6 j7 k6 p3 p6 p7 p0 g3 g7 w709 l741 w750 l769 w791 l794; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T2
          ·
            have l795 := L4 (-1) (s 0 - q) (by clear * - hs792; omega) (by clear * - hs752; omega)
            have l796 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs792; omega) (by clear * - hs792; omega)
            have e0 : v 0 = -1 := by clear * - j0 g0 w772 l779 w791 l796; omega
            have e1 : v 1 = -1 := by clear * - j0 k1 g1 w772 l779 w791 l796; omega
            have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p5 g0 g1 g3 w709 w710 l741 l742 w750 w751 l769 l770 w791 l796; omega
            have e3 : v 3 = -1 := by clear * - j0 k3 g3 w772 l779 w791 l796; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 g4 w772 l779 w791 l796; omega
            have e5 : v 5 = 1 := by clear * - j5 g5 w750 w751 l769 l770; omega
            have e6 : v 6 = -1 := by clear * - j0 k6 g6 w772 l779 w791 l796; omega
            have e7 : v 7 = 1 := by clear * - j0 j3 j6 j7 k6 p3 p6 p7 p0 g3 g7 w709 l741 w750 l769 w791 l796; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T2
      ·
        have l797 := L3 (0) (s 0 + q) (by clear * - hs774; omega) (by clear * - hs774; omega)
        have l798 := L3 (0) (s 0 + q - 1) (by clear * - hs774; omega) (by clear * - hs774; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w772 w773 l797 l798; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w772 w773 l797 l798; omega
        have e2 : v 2 = 2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w709 w710 l741 l742 w750 w751 l769 l770; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w772 w773 l797 l798; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w772 w773 l797 l798; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w750 w751 l769 l770; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w772 w773 l797 l798; omega
        have e7 : v 7 = 1 := by clear * - j0 j3 j6 j7 k6 p3 p6 p7 p0 g3 g7 w709 l741 w750 l769 w773 l798; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T2
      ·
        have l799 := L4 (0) (s 0 + q) (by clear * - hs774; omega) (by clear * - hq1 hs752; omega)
        have l800 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs774; omega) (by clear * - hs774; omega)
        have e0 : v 0 = -1 := by clear * - j0 j3 p3 g0 g3 w709 l741 w750 l769 w773 l800; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 p5 g1 w710 l742 w751 l770; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p5 g0 g1 g3 w709 w710 l741 l742 w750 w751 l769 l770 w773 l800; omega
        have e3 : v 3 = -1 := by clear * - j0 j3 k3 p3 g3 w709 l741 w750 l769 w773 l800; omega
        have e4 : v 4 = -1 := by clear * - j0 j3 k4 p3 g3 g4 w709 l741 w750 l769 w773 l800; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w750 w751 l769 l770; omega
        have e6 : v 6 = -1 := by clear * - j0 j3 k6 p3 g3 g6 w709 l741 w750 l769 w773 l800; omega
        have e7 : v 7 = 1 := by clear * - j0 j3 j6 j7 k6 p3 p6 p7 p0 g3 g7 w709 l741 w750 l769 w773 l800; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T2
    ·
      have l801 := L1 (1) (s 5 + q) (by clear * - hs752; omega) (by clear * - hs752; omega)
      have l802 := L1 (1) (s 5 + q - 1) (by clear * - hs752; omega) (by clear * - hs752; omega)
      have A803 := loc2t (s 7 + q)
      have w804 := Wc (s 7) (s 7 + q) (by ring)
      have w805 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs806 : s 7 + q = (s 2 + 1 * K) := by clear * - hq1 m0 m5 m6 m7 hlast j0 j1 j2 j4 j6 p1 p2 p4 p6 p7 p0 g0 g1 g2 g4 g6 w750 hs752 l801 w804 w805 A803; rcases A803 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A803
      have l807 := L2 (1) (s 7 + q) (by clear * - hs806; omega) (by clear * - m2 hs806; omega)
      have l808 := L1 (1) (s 7 + q - 1) (by clear * - m5 m6 hs752; omega) (by clear * - hs806; omega)
      have A809 := loc2t (s 6 + q)
      have w810 := Wc (s 6) (s 6 + q) (by ring)
      have w811 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs812 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - m5 m6 hs752 hs806; omega
      clear A809
      have l813 := L1 (1) (s 6 + q) (by clear * - hs812; omega) (by clear * - hs812; omega)
      have l814 := L1 (1) (s 6 + q - 1) (by clear * - hs812; omega) (by clear * - hs812; omega)
      have A815 := loc2u (s 2 - q)
      have w816 := Wc (s 2 - q) (s 2) (by ring)
      have w817 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs818 : s 2 - q = (s 7 - 1 * K) := by clear * - hs806; omega
      clear A815
      have l819 := L7 (-1) (s 2 - q) (by clear * - hs806; omega) (by clear * - m7 hlast hs818; omega)
      have l820 := L6 (-1) (s 2 - q - 1) (by clear * - hs812; omega) (by clear * - hs806; omega)
      have A821 := loc2u (s 7 - q)
      have w822 := Wc (s 7 - q) (s 7) (by ring)
      have w823 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
      exfalso; (clear * - m0 m5 m6 m7 hlast j0 j1 j3 j5 j6 p1 p3 p5 p6 p7 p0 g0 g1 g3 g5 g6 hs711 w750 l801 hs812 w822 w823 A821; rcases A821 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l824 := L5 (0) (s 2 + q) (by clear * - hs711; omega) (by clear * - hs711; omega)
    have l825 := L5 (0) (s 2 + q - 1) (by clear * - hs711; omega) (by clear * - hs711; omega)
    have A826 := loc2t (s 7 + q)
    have w827 := Wc (s 7) (s 7 + q) (by ring)
    have w828 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs829 : s 7 + q = (s 2 + 1 * K) := by clear * - hA m0 m1 m6 m7 hlast j0 j1 j3 j5 j6 p1 p2 p3 p5 p6 p7 p0 g0 g1 g3 g5 g6 w710 hs711 l825 w827 w828 A826; rcases A826 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A826
    have l830 := L2 (1) (s 7 + q) (by clear * - hs829; omega) (by clear * - m2 hs829; omega)
    have l831 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs829; omega) (by clear * - hs829; omega)
    have A832 := loc2u (s 2 - q)
    have w833 := Wc (s 2 - q) (s 2) (by ring)
    have w834 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs835 : s 2 - q = (s 7 - 1 * K) := by clear * - hs829; omega
    clear A832
    have l836 := L7 (-1) (s 2 - q) (by clear * - hs835; omega) (by clear * - m7 hlast hs829; omega)
    have l837 := L6 (-1) (s 2 - q - 1) (by clear * - m6 hs829; omega) (by clear * - hs829; omega)
    have A838 := loc2u (s 5 - q)
    have w839 := Wc (s 5 - q) (s 5) (by ring)
    have w840 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs841 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m7 hlast j0 j1 j5 p1 p2 p0 g0 g1 g5 w710 hs711 l825 hs829 w840 A838; rcases A838 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A838
    have l842 := L1 (0) (s 5 - q) (by clear * - hs841; omega) (by clear * - hs711; omega)
    have l843 := L1 (0) (s 5 - q - 1) (by clear * - hs841; omega) (by clear * - hs711; omega)
    have A844 := loc2u (s 7 - q)
    have w845 := Wc (s 7 - q) (s 7) (by ring)
    have w846 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    exfalso; (clear * - m0 m2 m3 m4 m6 m7 hlast j0 j1 j4 j5 j6 k4 p1 p2 p4 p5 p6 p7 p0 g0 g1 g5 g6 w710 hs711 l825 hs841 w845 w846 A844; rcases A844 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l847 := L6 (0) (s 2 + q) (by clear * - hs711; omega) (by clear * - hs711; omega)
    have l848 := L6 (0) (s 2 + q - 1) (by clear * - hs711; omega) (by clear * - hs711; omega)
    have A849 := loc2t (s 5 + q)
    have w850 := Wc (s 5) (s 5 + q) (by ring)
    have w851 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m7 hlast j0 j1 j3 j4 j6 p1 p3 p4 p5 p6 p0 g0 g1 g3 g4 g6 w709 hs711 l847 w850 w851 A849; rcases A849 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l852 := L7 (0) (s 2 + q) (by clear * - hs711; omega) (by clear * - m7 hlast hs711; omega)
    have l853 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs711; omega) (by clear * - hs711; omega)
    have A854 := loc2t (s 7 + q)
    have w855 := Wc (s 7) (s 7 + q) (by ring)
    have w856 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs857 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 p1 p2 p7 p0 g0 g1 w710 hs711 l853 w855 w856 A854; rcases A854 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A854
    have l858 := L0 (1) (s 7 + q) (by clear * - hs857; omega) (by clear * - hs857; omega)
    have l859 := L0 (1) (s 7 + q - 1) (by clear * - hs857; omega) (by clear * - hs857; omega)
    have A860 := loc2t (s 4 + q)
    have w861 := Wc (s 4) (s 4 + q) (by ring)
    have w862 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs863 : s 4 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m6 j0 j1 j5 j6 k6 p1 p2 p5 p6 p0 g1 g5 w710 hs711 l853 hs857 w861 A860; rcases A860 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A860
    rcases hs863 with hs863 | hs863
    ·
      have l864 := L0 (1) (s 4 + q) (by clear * - hs863; omega) (by clear * - m4 m5 m6 hs857; omega)
      have l865 := L7 (0) (s 4 + q - 1) (by clear * - m7 hlast hs863; omega) (by clear * - hs863; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w855 l858; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w855 l858; omega
      have e2 : v 2 = 2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 p7 g1 g3 g4 w709 w710 l852 l853 w855 w856 l858 l859 w861 l864; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w855 l858; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w855 l858; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j5 j6 k6 p1 p2 p5 p6 p0 g1 g5 w710 l853 w855 l858 w861 l864; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w855 l858; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w855 w856 l858 l859; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T2
    ·
      have l866 := L0 (1) (s 4 + q) (by clear * - hs863; omega) (by clear * - hs863; omega)
      have l867 := L0 (1) (s 4 + q - 1) (by clear * - hs863; omega) (by clear * - hs863; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w855 l858; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w855 l858; omega
      have e2 : v 2 = 2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 p7 g1 g3 g4 w709 w710 l852 l853 w855 w856 l858 l859 w861 l866; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w855 l858; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w855 l858; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j5 j6 k6 p1 p2 p5 p6 p0 g1 g5 w710 l853 w855 l858 w861 l866; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w855 l858; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w855 w856 l858 l859; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T2
  ·
    have l868 := L0 (1) (s 2 + q) (by clear * - hs711; omega) (by clear * - hs711; omega)
    have l869 := L0 (1) (s 2 + q - 1) (by clear * - hs711; omega) (by clear * - hs711; omega)
    have A870 := loc2t (s 5 + q)
    have w871 := Wc (s 5) (s 5 + q) (by ring)
    have w872 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs873 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hq1 m2 m3 m4 m5 m6 m7 hlast j3 j4 p3 p4 p5 g3 g4 w709 hs711 l868 w872 A870; rcases A870 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A870
    have l874 := L1 (1) (s 5 + q) (by clear * - hs873; omega) (by clear * - hs873; omega)
    have l875 := L1 (1) (s 5 + q - 1) (by clear * - hs873; omega) (by clear * - hs873; omega)
    have A876 := loc2t (s 0 + q)
    have w877 := Wc (s 0) (s 0 + q) (by ring)
    have w878 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m5 m6 m7 hlast j0 j1 p1 g0 g1 hs711 hs873 w878 A876; rcases A876 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub879 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A880 := loc2t (s 6 + q)
  have w881 := Wc (s 6) (s 6 + q) (by ring)
  have w882 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs883 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) ∨ s 6 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 6 + q ∧ s 6 + q < (s 4 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j3 j5 j6 j7 p1 p3 p5 p6 p7 p0 g0 g1 g3 g5 g6 g7 w881 w882 A880; rcases A880 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A880
  rcases hs883 with hs883 | hs883 | hs883 | hs883
  ·
    have l884 := L7 (0) (s 6 + q) (by clear * - hs883; omega) (by clear * - hs883; omega)
    have l885 := L7 (0) (s 6 + q - 1) (by clear * - hs883; omega) (by clear * - hs883; omega)
    have A886 := loc2t (s 4 + q)
    have w887 := Wc (s 4) (s 4 + q) (by ring)
    have w888 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs889 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j5 j6 p5 p6 g5 g6 w881 hs883 l884 w887 A886; rcases A886 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A886
    have l890 := L4 (0) (s 4 + q) (by clear * - hs889; omega) (by clear * - hs889; omega)
    have l891 := L4 (0) (s 4 + q - 1) (by clear * - hs889; omega) (by clear * - hs889; omega)
    have A892 := loc2t (s 0 + q)
    have w893 := Wc (s 0) (s 0 + q) (by ring)
    have w894 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m5 m6 j5 j6 p5 p6 p0 g5 g6 w881 hs883 l884 hs889 w894 A892; rcases A892 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l895 := L2 (1) (s 6 + q) (by clear * - hs883; omega) (by clear * - m2 hs883; omega)
    have l896 := L1 (1) (s 6 + q - 1) (by clear * - m1 hs883; omega) (by clear * - hs883; omega)
    have A897 := loc2t (s 0 + q)
    have w898 := Wc (s 0) (s 0 + q) (by ring)
    have w899 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs900 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m0 m1 m2 m6 m7 hlast j0 j1 j3 j4 j5 j7 k3 k4 p1 p3 p4 p5 p6 p7 p0 g1 g5 g7 w881 w882 hs883 l895 l896 w898 w899 A897; rcases A897 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A897
    have l901 := L3 (0) (s 0 + q) (by clear * - hs900; omega) (by clear * - m3 hs900; omega)
    have l902 := L2 (0) (s 0 + q - 1) (by clear * - m6 m7 hlast hs883; omega) (by clear * - hs900; omega)
    have A903 := loc2t (s 2 + q)
    have w904 := Wc (s 2) (s 2 + q) (by ring)
    have w905 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 j0 j1 j3 j4 j5 j7 k3 k4 p1 p2 p3 p4 p5 p6 p7 p0 g1 g5 g7 w881 w882 hs883 l895 l896 hs900 w904 w905 A903; rcases A903 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l906 := L2 (1) (s 6 + q) (by clear * - hs883; omega) (by clear * - hs883; omega)
    have l907 := L2 (1) (s 6 + q - 1) (by clear * - hs883; omega) (by clear * - hs883; omega)
    have A908 := loc2t (s 2 + q)
    have w909 := Wc (s 2) (s 2 + q) (by ring)
    have w910 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs911 : s 2 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m3 m4 m6 m7 hlast j0 j1 j3 j7 k3 p1 p2 p3 p7 p0 g1 g3 g7 w881 hs883 l906 w909 w910 A908; rcases A908 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A908
    have l912 := L5 (0) (s 2 + q) (by clear * - hs911; omega) (by clear * - hq1 hs883; omega)
    have l913 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs911; omega) (by clear * - hs911; omega)
    have A914 := loc2t (s 5 + q)
    have w915 := Wc (s 5) (s 5 + q) (by ring)
    have w916 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs917 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m6 m7 hlast j0 j1 j3 j7 k3 k7 p1 p2 p3 p5 p6 p7 p0 g1 g7 w881 w882 hs883 l906 l907 w910 hs911 l913 w915 w916 A914; rcases A914 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A914
    have l918 := L0 (1) (s 5 + q) (by clear * - hs917; omega) (by clear * - hs917; omega)
    have l919 := L0 (1) (s 5 + q - 1) (by clear * - hs917; omega) (by clear * - hs917; omega)
    have A920 := loc2u (s 1 - q)
    have w921 := Wc (s 1 - q) (s 1) (by ring)
    have w922 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (clear * - m1 m3 m4 m6 m7 hlast j1 j3 j4 p1 p3 p4 p5 p6 g1 g3 g4 w882 hs883 l907 w916 hs917 l919 w921 A920; rcases A920 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l923 := L3 (1) (s 6 + q) (by clear * - hs883; omega) (by clear * - hs883; omega)
    have l924 := L3 (1) (s 6 + q - 1) (by clear * - hs883; omega) (by clear * - hs883; omega)
    have A925 := loc2t (s 0 + q)
    have w926 := Wc (s 0) (s 0 + q) (by ring)
    have w927 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs928 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m6 m7 hlast j0 j4 j5 j6 k4 p4 p5 p6 g5 g6 w881 hs883 l923 w926 w927 A925; rcases A925 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A925
    have l929 := L4 (0) (s 0 + q) (by clear * - hs928; omega) (by clear * - m4 hs928; omega)
    have l930 := L3 (0) (s 0 + q - 1) (by clear * - m6 m7 hlast hs883; omega) (by clear * - hs928; omega)
    have A931 := loc2t (s 1 + q)
    have w932 := Wc (s 1) (s 1 + q) (by ring)
    have w933 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m6 j0 j1 j4 j5 j7 k4 p1 p4 p5 p7 p0 g1 g5 g7 w881 hs883 l923 hs928 w932 A931; rcases A931 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub934 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A935 := loc2t (s 0 + q)
  have w936 := Wc (s 0) (s 0 + q) (by ring)
  have w937 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs938 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k4 p1 p2 p3 p4 p5 p6 p7 p0 g2 g5 g6 g7 w936 w937 A935; rcases A935 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A935
  rcases hs938 with hs938 | hs938
  ·
    have l939 := L3 (0) (s 0 + q) (by clear * - hs938; omega) (by clear * - m3 hs938; omega)
    have l940 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs938; omega) (by clear * - hs938; omega)
    have A941 := loc2u (s 0 - q)
    have w942 := Wc (s 0 - q) (s 0) (by ring)
    have w943 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 hq2 j0 j1 j4 j5 j6 j7 k4 p1 p4 p5 p6 p7 p0 g1 g5 g6 g7 w936 hs938 l939 w942 w943 A941; rcases A941 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l944 := L4 (0) (s 0 + q) (by clear * - hs938; omega) (by clear * - m4 hs938; omega)
    have l945 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs938; omega) (by clear * - hs938; omega)
    have A946 := loc2t (s 1 + q)
    have w947 := Wc (s 1) (s 1 + q) (by ring)
    have w948 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs949 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j1 j5 j6 j7 p1 p5 p6 p7 g1 g5 g6 g7 w936 hs938 l944 w947 A946; rcases A946 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A946
    have l950 := L4 (0) (s 1 + q) (by clear * - hs949; omega) (by clear * - hs949; omega)
    have l951 := L4 (0) (s 1 + q - 1) (by clear * - hs949; omega) (by clear * - hs949; omega)
    have A952 := loc2t (s 2 + q)
    have w953 := Wc (s 2) (s 2 + q) (by ring)
    have w954 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 hlast j1 j3 j5 j6 j7 p1 p2 p3 p5 p6 p7 p0 g1 g3 g5 g6 g7 w936 w937 l944 l945 hs949 w953 w954 A952; rcases A952 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub955 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A956 := loc2t (s 2 + q)
  have w957 := Wc (s 2) (s 2 + q) (by ring)
  have w958 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs959 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j5 j6 j7 k3 p1 p2 p3 p5 p6 p7 p0 g0 g1 g2 g5 g6 g7 w957 w958 A956; rcases A956 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A956
  rcases hs959 with hs959 | hs959
  ·
    have l960 := L3 (0) (s 2 + q) (by clear * - hs959; omega) (by clear * - hs959; omega)
    have l961 := L3 (0) (s 2 + q - 1) (by clear * - hs959; omega) (by clear * - hs959; omega)
    have A962 := loc2t (s 4 + q)
    have w963 := Wc (s 4) (s 4 + q) (by ring)
    have w964 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m4 m5 m6 m7 hlast j0 j1 j5 j6 j7 p1 p2 p4 p5 p6 p7 p0 g0 g1 g5 g6 g7 w957 w958 hs959 l960 l961 w963 w964 A962; rcases A962 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l965 := L0 (1) (s 2 + q) (by clear * - hs959; omega) (by clear * - hs959; omega)
    have l966 := L0 (1) (s 2 + q - 1) (by clear * - hs959; omega) (by clear * - hs959; omega)
    have A967 := loc2t (s 4 + q)
    have w968 := Wc (s 4) (s 4 + q) (by ring)
    have w969 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j5 j6 j7 p1 p5 p6 p7 p0 g0 g1 g5 g6 g7 hs959 w968 A967; rcases A967 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub970 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A971 := loc2t (s 7 + q)
  have w972 := Wc (s 7) (s 7 + q) (by ring)
  have w973 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs974 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) ∨ s 7 + q = (s 4 + 1 * K) ∨ ((s 5 + 1 * K) < s 7 + q ∧ s 7 + q < (s 6 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j3 j5 j6 j7 p1 p3 p5 p6 p7 p0 g0 g1 g3 g5 g6 g7 w972 w973 A971; rcases A971 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A971
  rcases hs974 with hs974 | hs974 | hs974 | hs974 | hs974 | hs974
  ·
    have l975 := L0 (1) (s 7 + q) (by clear * - hs974; omega) (by clear * - hs974; omega)
    have l976 := L0 (1) (s 7 + q - 1) (by clear * - hs974; omega) (by clear * - hs974; omega)
    have A977 := loc2u (s 2 - q)
    have w978 := Wc (s 2 - q) (s 2) (by ring)
    have w979 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs980 : ((s 0 + 0 * K) < s 2 - q ∧ s 2 - q < (s 1 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 p1 p2 p0 g0 g1 g2 hs974 w978 w979 A977; rcases A977 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A977
    have l981 := L0 (0) (s 2 - q) (by clear * - hs980; omega) (by clear * - hs980; omega)
    have l982 := L0 (0) (s 2 - q - 1) (by clear * - hs980; omega) (by clear * - hs980; omega)
    have A983 := loc2t (s 4 + q)
    have w984 := Wc (s 4) (s 4 + q) (by ring)
    have w985 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs986 : s 4 + q = (s 7 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 m7 hlast j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w973 hs974 l976 w978 l981 w984 w985 A983; rcases A983 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A983
    have l987 := L7 (0) (s 4 + q) (by clear * - hs986; omega) (by clear * - m7 hlast hs986; omega)
    have l988 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs986; omega) (by clear * - hs986; omega)
    have A989 := loc2t (s 2 + q)
    have w990 := Wc (s 2) (s 2 + q) (by ring)
    have w991 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs992 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m2 m3 m4 m7 hlast j1 j5 j6 p1 p2 p5 p6 p7 g1 g5 g6 w973 l976 hs980 hs986 w991 A989; rcases A989 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A989
    have l993 := L6 (0) (s 2 + q) (by clear * - hs992; omega) (by clear * - hs992; omega)
    have l994 := L6 (0) (s 2 + q - 1) (by clear * - hs992; omega) (by clear * - hs992; omega)
    have A995 := loc2t (s 3 + q)
    have w996 := Wc (s 3) (s 3 + q) (by ring)
    have w997 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs998 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m2 m3 hs986 hs992; omega
    clear A995
    have l999 := L6 (0) (s 3 + q) (by clear * - hs998; omega) (by clear * - hs998; omega)
    have l1000 := L6 (0) (s 3 + q - 1) (by clear * - hs998; omega) (by clear * - hs998; omega)
    have A1001 := loc2u (s 3 - q)
    have w1002 := Wc (s 3 - q) (s 3) (by ring)
    have w1003 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1004 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - hA m1 m2 hs974 hs980 hs998; omega
    clear A1001
    have l1005 := L0 (0) (s 3 - q) (by clear * - hs1004; omega) (by clear * - hs1004; omega)
    have l1006 := L0 (0) (s 3 - q - 1) (by clear * - hs1004; omega) (by clear * - hs1004; omega)
    have A1007 := loc2u (s 4 - q)
    have w1008 := Wc (s 4 - q) (s 4) (by ring)
    have w1009 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m7 hlast j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w973 hs974 l976 w978 l981 hs986 w1008 w1009 A1007; rcases A1007 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1010 := L2 (1) (s 7 + q) (by clear * - hs974; omega) (by clear * - m2 hs974; omega)
    have l1011 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs974; omega) (by clear * - hs974; omega)
    have A1012 := loc2u (s 2 - q)
    have w1013 := Wc (s 2 - q) (s 2) (by ring)
    have w1014 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1015 : s 2 - q = (s 7 - 1 * K) := by clear * - hs974; omega
    clear A1012
    have l1016 := L7 (-1) (s 2 - q) (by clear * - hs974; omega) (by clear * - m7 hlast hs1015; omega)
    have l1017 := L6 (-1) (s 2 - q - 1) (by clear * - m6 hs974; omega) (by clear * - hs974; omega)
    have A1018 := loc2t (s 2 + q)
    have w1019 := Wc (s 2) (s 2 + q) (by ring)
    have w1020 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1021 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m7 hlast j0 j1 j3 j4 j6 k3 p1 p2 p3 p4 p6 p0 g0 g1 g4 g6 w972 hs974 l1010 w1019 w1020 A1018; rcases A1018 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1018
    rcases hs1021 with hs1021 | hs1021 | hs1021 | hs1021
    ·
      have l1022 := L3 (0) (s 2 + q) (by clear * - hs1021; omega) (by clear * - hs1021; omega)
      have l1023 := L3 (0) (s 2 + q - 1) (by clear * - hs1021; omega) (by clear * - hs1021; omega)
      have A1024 := loc2t (s 4 + q)
      have w1025 := Wc (s 4) (s 4 + q) (by ring)
      have w1026 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1027 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 hlast j0 j1 j4 p1 p2 p4 p0 g0 g1 g4 w972 hs974 l1010 w1019 w1020 hs1021 l1022 l1023 w1025 w1026 A1024; rcases A1024 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A1024
      have l1028 := L0 (1) (s 4 + q) (by clear * - hs1027; omega) (by clear * - hs1027; omega)
      have l1029 := L0 (1) (s 4 + q - 1) (by clear * - hs1027; omega) (by clear * - hs1027; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p0 g0 g1 w972 l1010 w1019 w1020 l1022 l1023; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p0 g1 w972 l1010 w1019 w1020 l1022 l1023; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1019 w1020 l1022 l1023; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p0 g1 g3 w972 l1010 w1019 w1020 l1022 l1023; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w1025 w1026 l1028 l1029; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p0 g1 g5 w972 l1010 w1019 w1020 l1022 l1023; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p0 g1 g6 w972 l1010 w1019 w1020 l1022 l1023; omega
      have e7 : v 7 = 2 := by clear * - j0 j5 j6 j7 p2 p5 p6 p7 p0 g0 g5 g6 w972 w973 l1010 l1011 w1019 w1020 l1022 l1023 w1025 l1028; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T1
    ·
      have l1030 := L4 (0) (s 2 + q) (by clear * - hs1021; omega) (by clear * - m4 hs1021; omega)
      have l1031 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs1021; omega) (by clear * - hs1021; omega)
      have A1032 := loc2t (s 0 + q)
      have w1033 := Wc (s 0) (s 0 + q) (by ring)
      have w1034 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1035 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) := by clear * - m0 m1 m4 m5 m6 m7 hlast j0 j1 p1 p2 g0 g1 hs974 w1020 hs1021 l1031 w1033 w1034 A1032; rcases A1032 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A1032
      rcases hs1035 with hs1035 | hs1035
      ·
        have l1036 := L2 (0) (s 0 + q) (by clear * - hs1035; omega) (by clear * - hs1035; omega)
        have l1037 := L2 (0) (s 0 + q - 1) (by clear * - hs1035; omega) (by clear * - hs1035; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w972 l1010 w1033 l1036; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w972 l1010 w1033 l1036; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 k1 p1 p2 p0 g2 w972 l1010 w1033 l1036; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w972 l1010 w1033 l1036; omega
        have e4 : v 4 = 1 := by clear * - j0 j3 j4 k3 p3 p4 p0 g4 w972 l1010 w1019 l1030 w1033 l1036; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w972 l1010 w1033 l1036; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w972 l1010 w1033 l1036; omega
        have e7 : v 7 = 2 := by clear * - j0 j3 j5 j6 j7 k3 p2 p3 p5 p6 p7 p0 g5 g6 w972 w973 l1010 l1011 w1019 w1020 l1030 l1031 w1033 l1036; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T1
      ·
        have l1038 := L3 (0) (s 0 + q) (by clear * - hs1035; omega) (by clear * - m0 m1 hs1021; omega)
        have l1039 := L2 (0) (s 0 + q - 1) (by clear * - m7 hlast hs974; omega) (by clear * - hs1035; omega)
        have A1040 := loc2t (s 1 + q)
        have w1041 := Wc (s 1) (s 1 + q) (by ring)
        have w1042 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs1043 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 hs1021 hs1035; omega
        clear A1040
        have l1044 := L3 (0) (s 1 + q) (by clear * - hs1043; omega) (by clear * - hs1043; omega)
        have l1045 := L3 (0) (s 1 + q - 1) (by clear * - hs1043; omega) (by clear * - hs1043; omega)
        have A1046 := loc2t (s 4 + q)
        have w1047 := Wc (s 4) (s 4 + q) (by ring)
        have w1048 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
        have hs1049 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hA m0 m4 m5 m6 m7 hlast j0 j1 j3 j4 k3 p1 p2 p3 p4 p0 g0 g1 g4 hs974 w1020 hs1021 l1031 w1034 l1039 hs1043 w1047 w1048 A1046; rcases A1046 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A1046
        have l1050 := L0 (1) (s 4 + q) (by clear * - hs1049; omega) (by clear * - hs1049; omega)
        have l1051 := L0 (1) (s 4 + q - 1) (by clear * - hs1049; omega) (by clear * - hs1049; omega)
        have A1052 := loc2t (s 3 + q)
        have w1053 := Wc (s 3) (s 3 + q) (by ring)
        have w1054 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs1055 : s 3 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ s 3 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m2 m4 j0 j3 j5 j6 k3 p2 p3 p5 p6 p7 p0 g5 g6 w973 hs974 l1011 w1019 w1020 hs1021 l1030 l1031 hs1035 w1047 l1050 w1053 w1054 A1052; rcases A1052 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A1052
        rcases hs1055 with hs1055 | hs1055 | hs1055
        ·
          have l1056 := L5 (0) (s 3 + q) (by clear * - hs1055; omega) (by clear * - m5 hs1055; omega)
          have l1057 := L4 (0) (s 3 + q - 1) (by clear * - m2 hs1021; omega) (by clear * - hs1055; omega)
          have A1058 := loc2u (s 0 - q)
          have w1059 := Wc (s 0 - q) (s 0) (by ring)
          have w1060 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
          exfalso; (clear * - m5 m7 hlast j0 j1 p1 p2 g0 g1 hs974 w1020 hs1021 l1031 hs1035 hs1043 hs1049 hs1055 w1060 A1058; rcases A1058 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
        ·
          have l1061 := L5 (0) (s 3 + q) (by clear * - hs1055; omega) (by clear * - hs1055; omega)
          have l1062 := L5 (0) (s 3 + q - 1) (by clear * - hs1055; omega) (by clear * - hs1055; omega)
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p3 p0 g0 g1 w972 l1010 w1020 l1031 w1053 w1054 l1061 l1062; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1020 l1031 w1033 l1038; omega
          have e2 : v 2 = 1 := by clear * - j2 p3 g2 w1020 l1031 w1053 w1054 l1061 l1062; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p3 p0 g1 g3 w972 l1010 w1020 l1031 w1053 w1054 l1061 l1062; omega
          have e4 : v 4 = 1 := by clear * - j4 p4 g4 w1033 l1038 w1047 l1050; omega
          have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p3 p0 g1 g5 w972 l1010 w1020 l1031 w1053 w1054 l1061 l1062; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p3 p0 g1 g6 w972 l1010 w1020 l1031 w1053 w1054 l1061 l1062; omega
          have e7 : v 7 = 2 := by clear * - j0 j1 j6 j7 p1 p2 p3 p6 p7 p0 g0 g1 g6 w972 w973 l1010 l1011 w1020 l1031 w1053 w1054 l1061 l1062; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T1
        ·
          have l1063 := L6 (0) (s 3 + q) (by clear * - hs1055; omega) (by clear * - m6 hs1055; omega)
          have l1064 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs1055; omega) (by clear * - hs1055; omega)
          have e0 : v 0 = -1 := by clear * - j0 j5 p3 p5 p0 g0 g5 w972 l1010 w1047 l1050 w1054 l1064; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1020 l1031 w1033 l1038; omega
          have e2 : v 2 = 1 := by clear * - j0 j2 j3 j5 k3 p3 p5 p0 g2 g5 w972 l1010 w1020 l1031 w1047 l1050 w1054 l1064; omega
          have e3 : v 3 = -1 := by clear * - j0 j5 k3 p3 p5 p0 g3 g5 w972 l1010 w1047 l1050 w1054 l1064; omega
          have e4 : v 4 = 1 := by clear * - j4 p4 g4 w1033 l1038 w1047 l1050; omega
          have e5 : v 5 = -1 := by clear * - j0 j5 k5 p3 p5 p0 g5 w972 l1010 w1047 l1050 w1054 l1064; omega
          have e6 : v 6 = -1 := by clear * - j0 j5 k6 p3 p5 p0 g5 g6 w972 l1010 w1047 l1050 w1054 l1064; omega
          have e7 : v 7 = 2 := by clear * - j0 j5 j6 j7 p2 p3 p5 p6 p7 p0 g0 g5 g6 w972 w973 l1010 l1011 w1020 l1031 w1033 l1038 w1047 l1050 w1054 l1064; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T1
    ·
      have l1065 := L5 (0) (s 2 + q) (by clear * - hs1021; omega) (by clear * - hs1021; omega)
      have l1066 := L5 (0) (s 2 + q - 1) (by clear * - hs1021; omega) (by clear * - hs1021; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p0 g0 g1 w972 l1010 w1019 w1020 l1065 l1066; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p0 g1 w972 l1010 w1019 w1020 l1065 l1066; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1019 w1020 l1065 l1066; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p0 g1 g3 w972 l1010 w1019 w1020 l1065 l1066; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p0 g1 g4 w972 l1010 w1019 w1020 l1065 l1066; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p0 g1 g5 w972 l1010 w1019 w1020 l1065 l1066; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p0 g1 g6 w972 l1010 w1019 w1020 l1065 l1066; omega
      have e7 : v 7 = 2 := by clear * - j0 j1 j6 j7 p1 p2 p6 p7 p0 g0 g1 g6 w972 w973 l1010 l1011 w1019 w1020 l1065 l1066; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T1
    ·
      have l1067 := L6 (0) (s 2 + q) (by clear * - hs1021; omega) (by clear * - hs1021; omega)
      have l1068 := L6 (0) (s 2 + q - 1) (by clear * - hs1021; omega) (by clear * - hs1021; omega)
      have A1069 := loc2t (s 4 + q)
      have w1070 := Wc (s 4) (s 4 + q) (by ring)
      have w1071 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1072 : s 4 + q = (s 7 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m7 hlast j1 j3 j5 j6 j7 p1 p3 p4 p5 p6 p7 g1 g3 g5 g6 g7 w1019 hs1021 l1067 w1070 w1071 A1069; rcases A1069 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A1069
      have l1073 := L7 (0) (s 4 + q) (by clear * - hs1072; omega) (by clear * - m7 hlast hs1072; omega)
      have l1074 := L6 (0) (s 4 + q - 1) (by clear * - m2 m3 hs1021; omega) (by clear * - hs1072; omega)
      have A1075 := loc2t (s 3 + q)
      have w1076 := Wc (s 3) (s 3 + q) (by ring)
      have w1077 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1078 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m2 m3 hs1021 hs1072; omega
      clear A1075
      have l1079 := L6 (0) (s 3 + q) (by clear * - hs1078; omega) (by clear * - hs1078; omega)
      have l1080 := L6 (0) (s 3 + q - 1) (by clear * - hs1078; omega) (by clear * - hs1078; omega)
      have A1081 := loc2u (s 4 - q)
      have w1082 := Wc (s 4 - q) (s 4) (by ring)
      have w1083 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m7 hlast j0 j1 j3 j5 j6 p1 p3 p4 p5 p6 p0 g0 g1 g3 g5 g6 hs1015 w1019 l1067 hs1072 w1082 w1083 A1081; rcases A1081 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1084 := L2 (1) (s 7 + q) (by clear * - hs974; omega) (by clear * - hs974; omega)
    have l1085 := L2 (1) (s 7 + q - 1) (by clear * - hs974; omega) (by clear * - hs974; omega)
    have A1086 := loc2t (s 4 + q)
    have w1087 := Wc (s 4) (s 4 + q) (by ring)
    have w1088 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1089 : s 4 + q = (s 7 + 0 * K) := by clear * - m0 m1 m3 m4 m5 m6 m7 hlast j2 j3 j5 j6 j7 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 g7 w973 hs974 l1085 w1087 w1088 A1086; rcases A1086 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1086
    have l1090 := L7 (0) (s 4 + q) (by clear * - hs1089; omega) (by clear * - m7 hlast hs1089; omega)
    have l1091 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs1089; omega) (by clear * - hs1089; omega)
    have A1092 := loc2u (s 2 - q)
    have w1093 := Wc (s 2 - q) (s 2) (by ring)
    have w1094 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1095 : ((s 6 - 1 * K) < s 2 - q ∧ s 2 - q < (s 7 - 1 * K)) := by clear * - m0 m1 m3 m4 m7 hlast j0 j1 j5 j6 p1 p2 p5 p6 p7 p0 g0 g1 g5 g6 w972 w973 hs974 l1084 l1085 hs1089 w1094 A1092; rcases A1092 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1092
    have l1096 := L6 (-1) (s 2 - q) (by clear * - hs1095; omega) (by clear * - hs974; omega)
    have l1097 := L6 (-1) (s 2 - q - 1) (by clear * - hs1095; omega) (by clear * - hs974; omega)
    have A1098 := loc2u (s 4 - q)
    have w1099 := Wc (s 4 - q) (s 4) (by ring)
    have w1100 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (clear * - m0 m1 m3 m7 hlast j0 j2 j3 j5 j6 p2 p3 p4 p5 p6 p7 p0 g0 g2 g3 g5 g6 w973 hs974 l1085 hs1089 w1099 w1100 A1098; rcases A1098 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1101 := L3 (1) (s 7 + q) (by clear * - hs974; omega) (by clear * - hs974; omega)
    have l1102 := L3 (1) (s 7 + q - 1) (by clear * - hs974; omega) (by clear * - hs974; omega)
    have A1103 := loc2t (s 2 + q)
    have w1104 := Wc (s 2) (s 2 + q) (by ring)
    have w1105 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m7 hlast j0 j1 j3 j4 j5 k5 p1 p2 p3 p4 p5 p7 p0 g0 g1 g3 g4 w972 w973 hs974 l1101 l1102 w1104 w1105 A1103; rcases A1103 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1106 := L4 (1) (s 7 + q) (by clear * - hs974; omega) (by clear * - m4 hs974; omega)
    have l1107 := L3 (1) (s 7 + q - 1) (by clear * - m3 hs974; omega) (by clear * - hs974; omega)
    have A1108 := loc2t (s 4 + q)
    have w1109 := Wc (s 4) (s 4 + q) (by ring)
    have w1110 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1111 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m7 hlast j4 j5 j6 p5 p6 g4 g5 g6 hs974 w1109 w1110 A1108; rcases A1108 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1108
    have l1112 := L5 (0) (s 4 + q) (by clear * - hs1111; omega) (by clear * - hs1111; omega)
    have l1113 := L5 (0) (s 4 + q - 1) (by clear * - hs1111; omega) (by clear * - hs1111; omega)
    have A1114 := loc2t (s 1 + q)
    have w1115 := Wc (s 1) (s 1 + q) (by ring)
    have w1116 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1117 : s 1 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m6 m7 hlast j0 j2 j3 j4 k3 p1 p2 p3 p4 p0 g2 g4 w972 hs974 l1106 hs1111 w1115 w1116 A1114; rcases A1114 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1114
    rcases hs1117 with hs1117 | hs1117
    ·
      have l1118 := L5 (0) (s 1 + q) (by clear * - hs1117; omega) (by clear * - m1 m2 m3 hs1111; omega)
      have l1119 := L4 (0) (s 1 + q - 1) (by clear * - m0 m7 hlast hs974; omega) (by clear * - hs1117; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w972 l1106 w1116 l1119; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p1 p0 g1 w972 l1106 w1116 l1119; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w972 l1106 w1109 l1112 w1115 l1118; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w972 l1106 w1116 l1119; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w1109 w1110 l1112 l1113; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w972 l1106 w1116 l1119; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p1 p0 g6 w972 l1106 w1116 l1119; omega
      have e7 : v 7 = 2 := by clear * - j0 j1 j6 j7 p1 p4 p6 p7 p0 g0 g1 g6 w972 w973 l1106 l1107 w1109 w1110 l1112 l1113 w1115 l1118; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T1
    ·
      have l1120 := L5 (0) (s 1 + q) (by clear * - hs1117; omega) (by clear * - hs1117; omega)
      have l1121 := L5 (0) (s 1 + q - 1) (by clear * - hs1117; omega) (by clear * - hs1117; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p0 g0 g1 w972 l1106 w1109 l1112 w1115 l1120; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p0 g1 w972 l1106 w1109 l1112 w1115 l1120; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w972 l1106 w1109 l1112 w1115 l1120; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p0 g1 g3 w972 l1106 w1109 l1112 w1115 l1120; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w1109 w1110 l1112 l1113; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p0 g1 g5 w972 l1106 w1109 l1112 w1115 l1120; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p0 g1 g6 w972 l1106 w1109 l1112 w1115 l1120; omega
      have e7 : v 7 = 2 := by clear * - j0 j1 j6 j7 p1 p4 p6 p7 p0 g0 g1 g6 w972 w973 l1106 l1107 w1109 w1110 l1112 l1113 w1115 l1120; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T1
  ·
    have l1122 := L5 (1) (s 7 + q) (by clear * - hs974; omega) (by clear * - hs974; omega)
    have l1123 := L5 (1) (s 7 + q - 1) (by clear * - hs974; omega) (by clear * - hs974; omega)
    have A1124 := loc2t (s 2 + q)
    have w1125 := Wc (s 2) (s 2 + q) (by ring)
    have w1126 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1127 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m7 hlast j0 j1 p1 p2 p0 g0 g1 w972 hs974 l1122 w1126 A1124; rcases A1124 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1124
    have l1128 := L6 (0) (s 2 + q) (by clear * - hs1127; omega) (by clear * - hs1127; omega)
    have l1129 := L6 (0) (s 2 + q - 1) (by clear * - hs1127; omega) (by clear * - hs1127; omega)
    have A1130 := loc2t (s 3 + q)
    have w1131 := Wc (s 3) (s 3 + q) (by ring)
    have w1132 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1133 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m2 m3 m4 hs974 hs1127; omega
    clear A1130
    have l1134 := L6 (0) (s 3 + q) (by clear * - hs1133; omega) (by clear * - hs1133; omega)
    have l1135 := L6 (0) (s 3 + q - 1) (by clear * - hs1133; omega) (by clear * - hs1133; omega)
    have A1136 := loc2t (s 4 + q)
    have w1137 := Wc (s 4) (s 4 + q) (by ring)
    have w1138 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m7 hlast j0 j1 j5 p1 p2 p5 p0 g0 g1 g5 w972 hs974 l1122 w1126 hs1127 l1129 w1137 A1136; rcases A1136 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1139 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1140 := loc2t (s 2 + q)
  have w1141 := Wc (s 2) (s 2 + q) (by ring)
  have w1142 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1143 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j5 j7 p1 p2 p5 p7 p0 g0 g1 g2 g5 g7 w1141 w1142 A1140; rcases A1140 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1140
  rcases hs1143 with hs1143 | hs1143 | hs1143 | hs1143 | hs1143 | hs1143
  ·
    have l1144 := L3 (0) (s 2 + q) (by clear * - hs1143; omega) (by clear * - hs1143; omega)
    have l1145 := L3 (0) (s 2 + q - 1) (by clear * - hs1143; omega) (by clear * - hs1143; omega)
    have A1146 := loc2t (s 6 + q)
    have w1147 := Wc (s 6) (s 6 + q) (by ring)
    have w1148 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1149 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 hlast j0 j1 j6 j7 p1 p2 p7 p0 g0 g1 g6 g7 w1141 w1142 hs1143 l1144 l1145 w1147 w1148 A1146; rcases A1146 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1146
    have l1150 := L7 (0) (s 6 + q) (by clear * - hs1149; omega) (by clear * - hs1149; omega)
    have l1151 := L7 (0) (s 6 + q - 1) (by clear * - hs1149; omega) (by clear * - hs1149; omega)
    have A1152 := loc2t (s 3 + q)
    have w1153 := Wc (s 3) (s 3 + q) (by ring)
    have w1154 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1155 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m4 m5 m6 j0 j1 j5 j6 p1 p2 p5 p6 p0 g0 g1 g5 g6 w1142 hs1143 l1145 w1148 hs1149 l1151 w1153 A1152; rcases A1152 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1152
    have l1156 := L3 (0) (s 3 + q) (by clear * - hs1155; omega) (by clear * - hs1155; omega)
    have l1157 := L3 (0) (s 3 + q - 1) (by clear * - hs1155; omega) (by clear * - hs1155; omega)
    have A1158 := loc2t (s 0 + q)
    have w1159 := Wc (s 0) (s 0 + q) (by ring)
    have w1160 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m6 j0 j1 p1 p2 g0 g1 w1142 l1145 hs1149 hs1155 w1160 A1158; rcases A1158 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1161 := L4 (0) (s 2 + q) (by clear * - hs1143; omega) (by clear * - m4 hs1143; omega)
    have l1162 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs1143; omega) (by clear * - hs1143; omega)
    have A1163 := loc2t (s 6 + q)
    have w1164 := Wc (s 6) (s 6 + q) (by ring)
    have w1165 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq2 m0 m1 m4 m5 m6 m7 hlast j0 j1 j3 j5 j7 k3 p1 p2 p3 p5 p6 p7 p0 g0 g1 g5 g7 w1141 w1142 hs1143 l1161 l1162 w1164 w1165 A1163; rcases A1163 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1166 := L4 (0) (s 2 + q) (by clear * - hs1143; omega) (by clear * - hs1143; omega)
    have l1167 := L4 (0) (s 2 + q - 1) (by clear * - hs1143; omega) (by clear * - hs1143; omega)
    have A1168 := loc2t (s 0 + q)
    have w1169 := Wc (s 0) (s 0 + q) (by ring)
    have w1170 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m5 m6 m7 hlast j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w1142 hs1143 l1167 w1170 A1168; rcases A1168 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1171 := L5 (0) (s 2 + q) (by clear * - hs1143; omega) (by clear * - hs1143; omega)
    have l1172 := L5 (0) (s 2 + q - 1) (by clear * - hs1143; omega) (by clear * - hs1143; omega)
    have A1173 := loc2t (s 6 + q)
    have w1174 := Wc (s 6) (s 6 + q) (by ring)
    have w1175 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 hlast j0 j1 j4 j5 j7 k1 k5 p1 p2 p4 p5 p6 p7 p0 g1 g4 g7 w1141 w1142 hs1143 l1171 l1172 w1174 w1175 A1173; rcases A1173 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1176 := L6 (0) (s 2 + q) (by clear * - hs1143; omega) (by clear * - m6 hs1143; omega)
    have l1177 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1143; omega) (by clear * - hs1143; omega)
    have A1178 := loc2t (s 3 + q)
    have w1179 := Wc (s 3) (s 3 + q) (by ring)
    have w1180 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1181 : s 3 + q = (s 0 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j3 j4 j5 j7 k3 k5 p1 p2 p3 p4 p5 p7 p0 g1 g4 g7 w1141 w1142 hs1143 l1176 l1177 w1179 w1180 A1178; rcases A1178 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1178
    have l1182 := L0 (1) (s 3 + q) (by clear * - hs1181; omega) (by clear * - m0 hs1181; omega)
    have l1183 := L7 (0) (s 3 + q - 1) (by clear * - m7 hlast hs1181; omega) (by clear * - hs1181; omega)
    have A1184 := loc2t (s 0 + q)
    have w1185 := Wc (s 0) (s 0 + q) (by ring)
    have w1186 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m4 m5 m6 m7 hlast j0 j1 j3 j4 j5 j7 k3 k5 p1 p2 p3 p4 p5 p7 p0 g1 g4 g7 w1141 w1142 l1176 l1177 hs1181 w1185 w1186 A1184; rcases A1184 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1187 := L0 (1) (s 2 + q) (by clear * - hs1143; omega) (by clear * - hs1143; omega)
    have l1188 := L0 (1) (s 2 + q - 1) (by clear * - hs1143; omega) (by clear * - hs1143; omega)
    have A1189 := loc2t (s 6 + q)
    have w1190 := Wc (s 6) (s 6 + q) (by ring)
    have w1191 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j7 p1 p7 p0 g0 g1 g7 hs1143 w1190 A1189; rcases A1189 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1192 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1193 := loc2t (s 0 + q)
  have w1194 := Wc (s 0) (s 0 + q) (by ring)
  have w1195 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1196 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 p1 p2 p3 p4 p5 p6 p7 p0 g2 g4 g6 g7 w1194 w1195 A1193; rcases A1193 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1193
  rcases hs1196 with hs1196 | hs1196
  ·
    have l1197 := L3 (0) (s 0 + q) (by clear * - hs1196; omega) (by clear * - m3 hs1196; omega)
    have l1198 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1196; omega) (by clear * - hs1196; omega)
    have A1199 := loc2u (s 0 - q)
    have w1200 := Wc (s 0 - q) (s 0) (by ring)
    have w1201 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1202 : s 0 - q = (s 5 - 1 * K) := by clear * - hq1 hq2 m3 m4 j0 j1 j4 j5 j6 j7 k5 p1 p4 p5 p6 p7 p0 g1 g4 g6 g7 w1194 hs1196 l1197 w1200 w1201 A1199; rcases A1199 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1199
    have l1203 := L5 (-1) (s 0 - q) (by clear * - hs1202; omega) (by clear * - m5 hs1202; omega)
    have l1204 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs1202; omega) (by clear * - hs1202; omega)
    have A1205 := loc2t (s 3 + q)
    have w1206 := Wc (s 3) (s 3 + q) (by ring)
    have w1207 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1208 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq2 m0 m1 m2 m3 m4 m5 m6 j6 j7 p3 p6 p7 p0 g6 g7 w1194 w1195 hs1196 l1197 l1198 w1200 hs1202 l1203 w1206 w1207 A1205; rcases A1205 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1205
    have l1209 := L6 (0) (s 3 + q) (by clear * - hs1208; omega) (by clear * - hs1208; omega)
    have l1210 := L6 (0) (s 3 + q - 1) (by clear * - hs1208; omega) (by clear * - hs1208; omega)
    have A1211 := loc2t (s 1 + q)
    have w1212 := Wc (s 1) (s 1 + q) (by ring)
    have w1213 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1214 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 j1 j4 j6 p1 p4 p6 g1 g4 g6 hs1196 w1200 hs1202 l1203 w1206 hs1208 l1209 w1212 w1213 A1211; rcases A1211 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1211
    have l1215 := L5 (0) (s 1 + q) (by clear * - hs1214; omega) (by clear * - hs1214; omega)
    have l1216 := L5 (0) (s 1 + q - 1) (by clear * - hs1214; omega) (by clear * - hs1214; omega)
    have A1217 := loc2t (s 2 + q)
    have w1218 := Wc (s 2) (s 2 + q) (by ring)
    have w1219 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1220 : s 2 + q = (s 6 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 j0 j1 j4 j5 j6 k5 p1 p2 p4 p5 p6 g1 g4 g6 w1195 hs1196 l1198 w1206 hs1208 l1209 hs1214 w1218 w1219 A1217; rcases A1217 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1217
    have l1221 := L6 (0) (s 2 + q) (by clear * - hs1220; omega) (by clear * - m2 hs1208; omega)
    have l1222 := L5 (0) (s 2 + q - 1) (by clear * - m1 hs1214; omega) (by clear * - hs1220; omega)
    have A1223 := loc2t (s 5 + q)
    have w1224 := Wc (s 5) (s 5 + q) (by ring)
    have w1225 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1226 : s 5 + q = (s 0 + 1 * K) := by clear * - hs1202; omega
    clear A1223
    have l1227 := L0 (1) (s 5 + q) (by clear * - hs1202; omega) (by clear * - hq1 hs1214; omega)
    have l1228 := L7 (0) (s 5 + q - 1) (by clear * - m7 hlast hs1202; omega) (by clear * - hs1202; omega)
    have A1229 := loc2t (s 6 + q)
    have w1230 := Wc (s 6) (s 6 + q) (by ring)
    have w1231 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1232 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hq1 m3 m4 j0 j1 j4 j5 j6 k5 p1 p3 p4 p5 p6 g1 g4 g6 w1195 l1198 hs1202 w1206 w1207 hs1208 l1209 l1210 hs1214 hs1220 w1230 w1231 A1229; rcases A1229 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1229
    have l1233 := L0 (1) (s 6 + q) (by clear * - hs1232; omega) (by clear * - hs1232; omega)
    have l1234 := L0 (1) (s 6 + q - 1) (by clear * - hs1232; omega) (by clear * - hs1232; omega)
    have A1235 := loc2t (s 7 + q)
    have w1236 := Wc (s 7) (s 7 + q) (by ring)
    have w1237 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1238 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by clear * - m3 m4 m7 hlast j1 j6 j7 p1 p6 p7 g1 g6 g7 hs1196 w1200 l1203 hs1208 hs1214 hs1220 w1236 w1237 A1235; rcases A1235 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1235
    have l1239 := L2 (1) (s 7 + q) (by clear * - hs1238; omega) (by clear * - hs1238; omega)
    have l1240 := L2 (1) (s 7 + q - 1) (by clear * - hs1238; omega) (by clear * - hs1238; omega)
    have A1241 := loc2u (s 1 - q)
    have w1242 := Wc (s 1 - q) (s 1) (by ring)
    have w1243 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (clear * - m1 j1 j4 j6 p1 p4 p6 g1 g4 g6 hs1196 w1200 hs1202 l1203 w1206 l1209 hs1214 hs1232 hs1238 w1242 A1241; rcases A1241 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1244 := L5 (0) (s 0 + q) (by clear * - hs1196; omega) (by clear * - m5 hs1196; omega)
    have l1245 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1196; omega) (by clear * - hs1196; omega)
    have A1246 := loc2t (s 1 + q)
    have w1247 := Wc (s 1) (s 1 + q) (by ring)
    have w1248 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1249 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j6 j7 p1 p6 p7 g1 g6 g7 w1194 hs1196 l1244 w1247 A1246; rcases A1246 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1246
    have l1250 := L5 (0) (s 1 + q) (by clear * - hs1249; omega) (by clear * - hs1249; omega)
    have l1251 := L5 (0) (s 1 + q - 1) (by clear * - hs1249; omega) (by clear * - hs1249; omega)
    have A1252 := loc2t (s 5 + q)
    have w1253 := Wc (s 5) (s 5 + q) (by ring)
    have w1254 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 j6 j7 p5 p6 p7 p0 g6 g7 w1195 hs1196 l1245 hs1249 w1253 w1254 A1252; rcases A1252 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1255 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1256 := loc2t (s 5 + q)
  have w1257 := Wc (s 5) (s 5 + q) (by ring)
  have w1258 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs1259 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ ((s 2 + 1 * K) < s 5 + q ∧ s 5 + q < (s 3 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j3 j4 j5 j6 j7 k1 k3 p1 p3 p4 p5 p6 p7 p0 g1 g4 g5 g6 g7 w1257 w1258 A1256; rcases A1256 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1256
  rcases hs1259 with hs1259 | hs1259
  ·
    have l1260 := L6 (0) (s 5 + q) (by clear * - hs1259; omega) (by clear * - hs1259; omega)
    have l1261 := L6 (0) (s 5 + q - 1) (by clear * - hs1259; omega) (by clear * - hs1259; omega)
    have A1262 := loc2t (s 2 + q)
    have w1263 := Wc (s 2) (s 2 + q) (by ring)
    have w1264 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1265 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m7 hlast j0 j1 j2 j3 j5 j7 k3 p1 p2 p3 p5 p7 p0 g0 g1 g2 g5 g7 w1258 hs1259 l1261 w1263 w1264 A1262; rcases A1262 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1262
    have l1266 := L3 (0) (s 2 + q) (by clear * - hs1265; omega) (by clear * - hs1265; omega)
    have l1267 := L3 (0) (s 2 + q - 1) (by clear * - hs1265; omega) (by clear * - hs1265; omega)
    have A1268 := loc2t (s 3 + q)
    have w1269 := Wc (s 3) (s 3 + q) (by ring)
    have w1270 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1271 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by clear * - hA m0 m1 m4 m7 hlast j0 j1 j4 j7 p1 p2 p4 p7 p0 g0 g1 g4 g7 w1257 hs1259 l1260 w1264 hs1265 l1267 w1269 A1268; rcases A1268 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1268
    have l1272 := L3 (0) (s 3 + q) (by clear * - hs1271; omega) (by clear * - hs1271; omega)
    have l1273 := L3 (0) (s 3 + q - 1) (by clear * - hs1271; omega) (by clear * - hs1271; omega)
    have A1274 := loc2t (s 0 + q)
    have w1275 := Wc (s 0) (s 0 + q) (by ring)
    have w1276 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m7 hlast j0 j1 p1 p2 g0 g1 hs1259 w1264 l1267 hs1271 w1276 A1274; rcases A1274 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1277 := L2 (1) (s 5 + q) (by clear * - hs1259; omega) (by clear * - hs1259; omega)
    have l1278 := L2 (1) (s 5 + q - 1) (by clear * - hs1259; omega) (by clear * - hs1259; omega)
    have A1279 := loc2t (s 0 + q)
    have w1280 := Wc (s 0) (s 0 + q) (by ring)
    have w1281 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m5 m6 m7 hlast j0 j3 j4 j5 j6 j7 k3 p3 p4 p5 p6 p7 p0 g4 g5 g6 g7 w1257 hs1259 l1277 w1280 A1279; rcases A1279 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1282 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1283 := loc2t (s 0 + q)
  have w1284 := Wc (s 0) (s 0 + q) (by ring)
  have w1285 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1286 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k6 p1 p2 p3 p4 p5 p6 p7 p0 g2 g4 g5 g7 w1284 w1285 A1283; rcases A1283 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1283
  rcases hs1286 with hs1286 | hs1286
  ·
    have l1287 := L3 (0) (s 0 + q) (by clear * - hs1286; omega) (by clear * - m3 hs1286; omega)
    have l1288 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1286; omega) (by clear * - hs1286; omega)
    have A1289 := loc2u (s 0 - q)
    have w1290 := Wc (s 0 - q) (s 0) (by ring)
    have w1291 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1292 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p0 g4 g5 g7 w1284 hs1286 l1287 w1290 w1291 A1289; rcases A1289 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1289
    have l1293 := L6 (-1) (s 0 - q) (by clear * - hs1292; omega) (by clear * - m6 hs1292; omega)
    have l1294 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1292; omega) (by clear * - hs1292; omega)
    have A1295 := loc2t (s 3 + q)
    have w1296 := Wc (s 3) (s 3 + q) (by ring)
    have w1297 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1298 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p0 g4 g5 g7 w1284 hs1286 l1287 hs1292 w1296 A1295; rcases A1295 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1295
    have l1299 := L6 (0) (s 3 + q) (by clear * - hs1298; omega) (by clear * - hs1298; omega)
    have l1300 := L6 (0) (s 3 + q - 1) (by clear * - hs1298; omega) (by clear * - hs1298; omega)
    have A1301 := loc2t (s 1 + q)
    have w1302 := Wc (s 1) (s 1 + q) (by ring)
    have w1303 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 j0 j1 j4 j5 j6 k6 p1 p3 p4 p5 p6 p0 g1 g4 g5 w1285 hs1286 l1288 hs1292 w1296 w1297 l1299 l1300 w1302 A1301; rcases A1301 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1304 := L6 (0) (s 0 + q) (by clear * - hs1286; omega) (by clear * - m6 hs1286; omega)
    have l1305 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1286; omega) (by clear * - hs1286; omega)
    have A1306 := loc2t (s 1 + q)
    have w1307 := Wc (s 1) (s 1 + q) (by ring)
    have w1308 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1309 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 k1 p1 p0 g1 hs1286 w1307 A1306; rcases A1306 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1306
    have l1310 := L6 (0) (s 1 + q) (by clear * - hs1309; omega) (by clear * - hs1309; omega)
    have l1311 := L6 (0) (s 1 + q - 1) (by clear * - hs1309; omega) (by clear * - hs1309; omega)
    have A1312 := loc2t (s 3 + q)
    have w1313 := Wc (s 3) (s 3 + q) (by ring)
    have w1314 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1315 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 j0 j1 j4 j5 j6 k6 p1 p4 p5 p6 p0 g1 g4 g5 hs1286 w1307 hs1309 l1310 w1313 A1312; rcases A1312 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1312
    have l1316 := L6 (0) (s 3 + q) (by clear * - hs1315; omega) (by clear * - hs1315; omega)
    have l1317 := L6 (0) (s 3 + q - 1) (by clear * - hs1315; omega) (by clear * - hs1315; omega)
    have A1318 := loc2t (s 2 + q)
    have w1319 := Wc (s 2) (s 2 + q) (by ring)
    have w1320 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1321 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 hs1309 hs1315; omega
    clear A1318
    have l1322 := L6 (0) (s 2 + q) (by clear * - hs1321; omega) (by clear * - hs1321; omega)
    have l1323 := L6 (0) (s 2 + q - 1) (by clear * - hs1321; omega) (by clear * - hs1321; omega)
    have A1324 := loc2t (s 4 + q)
    have w1325 := Wc (s 4) (s 4 + q) (by ring)
    have w1326 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1327 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 j0 j1 j5 j6 k6 p1 p5 p6 p0 g1 g5 hs1286 w1307 hs1309 l1310 w1325 A1324; rcases A1324 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1324
    have l1328 := L6 (0) (s 4 + q) (by clear * - hs1327; omega) (by clear * - hs1327; omega)
    have l1329 := L6 (0) (s 4 + q - 1) (by clear * - hs1327; omega) (by clear * - hs1327; omega)
    have A1330 := loc2t (s 5 + q)
    have w1331 := Wc (s 5) (s 5 + q) (by ring)
    have w1332 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1333 : s 5 + q = (s 7 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 m5 j0 j1 j4 j5 j6 k6 p1 p4 p5 p6 p0 g1 g4 g5 hs1286 w1307 hs1309 l1310 w1313 l1316 w1331 w1332 A1330; rcases A1330 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1330
    have l1334 := L7 (0) (s 5 + q) (by clear * - hs1333; omega) (by clear * - hq1 m5 hs1286; omega)
    have l1335 := L6 (0) (s 5 + q - 1) (by clear * - m1 m2 m3 m4 hs1309; omega) (by clear * - hs1333; omega)
    have A1336 := loc2t (s 6 + q)
    have w1337 := Wc (s 6) (s 6 + q) (by ring)
    have w1338 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j4 j5 p4 p5 p6 g4 g5 hs1286 hs1309 w1313 l1316 w1337 w1338 A1336; rcases A1336 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1339 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1340 := loc2t (s 0 + q)
  have w1341 := Wc (s 0) (s 0 + q) (by ring)
  have w1342 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1343 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g4 g5 g6 w1341 w1342 A1340; rcases A1340 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1340
  have l1344 := L3 (0) (s 0 + q) (by clear * - hs1343; omega) (by clear * - m3 hs1343; omega)
  have l1345 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1343; omega) (by clear * - hs1343; omega)
  have A1346 := loc2t (s 1 + q)
  have w1347 := Wc (s 1) (s 1 + q) (by ring)
  have w1348 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1349 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 j0 j1 j4 j5 j6 j7 k7 p1 p4 p5 p6 p7 p0 g1 g4 g5 g6 w1341 hs1343 l1344 w1347 A1346; rcases A1346 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1346
  have l1350 := L3 (0) (s 1 + q) (by clear * - hs1349; omega) (by clear * - hs1349; omega)
  have l1351 := L3 (0) (s 1 + q - 1) (by clear * - hs1349; omega) (by clear * - hs1349; omega)
  have A1352 := loc2t (s 2 + q)
  have w1353 := Wc (s 2) (s 2 + q) (by ring)
  have w1354 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1355 : s 2 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m4 m5 m6 m7 hlast j0 j1 j4 j5 j6 j7 k7 p1 p2 p4 p5 p6 p7 p0 g1 g4 g5 g6 w1341 w1342 l1344 l1345 hs1349 w1353 w1354 A1352; rcases A1352 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1352
  have l1356 := L4 (0) (s 2 + q) (by clear * - hs1355; omega) (by clear * - m4 hs1355; omega)
  have l1357 := L3 (0) (s 2 + q - 1) (by clear * - m1 hs1349; omega) (by clear * - hs1355; omega)
  have A1358 := loc2t (s 3 + q)
  have w1359 := Wc (s 3) (s 3 + q) (by ring)
  have w1360 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA m4 m5 m6 m7 hlast j0 j1 j4 j5 j6 j7 k7 p1 p3 p4 p5 p6 p7 p0 g1 g4 g5 g6 w1342 hs1343 l1345 w1347 hs1349 l1350 w1359 w1360 A1358; rcases A1358 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1361 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1362 := loc2t (s 0 + q)
  have w1363 := Wc (s 0) (s 0 + q) (by ring)
  have w1364 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1365 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 p1 p2 p3 p4 p5 p6 p7 p0 g2 g4 g5 g6 g7 w1363 w1364 A1362; rcases A1362 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1362
  have l1366 := L3 (0) (s 0 + q) (by clear * - hs1365; omega) (by clear * - m3 hs1365; omega)
  have l1367 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1365; omega) (by clear * - hs1365; omega)
  have A1368 := loc2t (s 1 + q)
  have w1369 := Wc (s 1) (s 1 + q) (by ring)
  have w1370 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1371 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 j1 j4 j5 j6 j7 p1 p4 p5 p6 p7 g1 g4 g5 g6 g7 w1363 hs1365 l1366 w1369 A1368; rcases A1368 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1368
  have l1372 := L3 (0) (s 1 + q) (by clear * - hs1371; omega) (by clear * - hs1371; omega)
  have l1373 := L3 (0) (s 1 + q - 1) (by clear * - hs1371; omega) (by clear * - hs1371; omega)
  have A1374 := loc2t (s 2 + q)
  have w1375 := Wc (s 2) (s 2 + q) (by ring)
  have w1376 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - m0 m1 m2 m4 m5 m6 m7 hlast j4 j5 j6 j7 p2 p4 p5 p6 p7 p0 g4 g5 g6 g7 w1364 l1367 w1369 hs1371 l1372 w1375 w1376 A1374; rcases A1374 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1377 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1378 := loc2t (s 2 + q)
  have w1379 := Wc (s 2) (s 2 + q) (by ring)
  have w1380 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1381 : ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j4 j5 j6 j7 p1 p2 p4 p5 p6 p7 p0 g0 g1 g2 g4 g5 g6 g7 w1379 w1380 A1378; rcases A1378 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1378
  have l1382 := L0 (1) (s 2 + q) (by clear * - hs1381; omega) (by clear * - hs1381; omega)
  have l1383 := L0 (1) (s 2 + q - 1) (by clear * - hs1381; omega) (by clear * - hs1381; omega)
  have A1384 := loc2t (s 3 + q)
  have w1385 := Wc (s 3) (s 3 + q) (by ring)
  have w1386 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 hlast j0 j2 j4 j5 j6 j7 p2 p4 p5 p6 p7 p0 g0 g2 g4 g5 g6 g7 w1379 hs1381 l1382 w1385 A1384; rcases A1384 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1387 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1388 := loc2t (s 3 + q)
  have w1389 := Wc (s 3) (s 3 + q) (by ring)
  have w1390 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1391 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 3 + q ∧ s 3 + q < (s 1 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j6 k1 p1 p2 p3 p4 p5 p6 p0 g2 g3 g4 g5 g6 w1389 w1390 A1388; rcases A1388 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1388
  rcases hs1391 with hs1391 | hs1391 | hs1391 | hs1391
  ·
    have l1392 := L4 (0) (s 3 + q) (by clear * - hs1391; omega) (by clear * - hs1391; omega)
    have l1393 := L4 (0) (s 3 + q - 1) (by clear * - hs1391; omega) (by clear * - hs1391; omega)
    have A1394 := loc2t (s 1 + q)
    have w1395 := Wc (s 1) (s 1 + q) (by ring)
    have w1396 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1397 : ((s 1 + 0 * K) < s 1 + q ∧ s 1 + q < (s 2 + 0 * K)) := by clear * - m0 m1 m2 m3 m5 m6 m7 hlast j2 j3 p2 p3 g2 g3 w1389 hs1391 l1392 w1395 A1394; rcases A1394 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1394
    have l1398 := L1 (0) (s 1 + q) (by clear * - hs1397; omega) (by clear * - hs1397; omega)
    have l1399 := L1 (0) (s 1 + q - 1) (by clear * - hs1397; omega) (by clear * - hs1397; omega)
    have A1400 := loc2t (s 0 + q)
    have w1401 := Wc (s 0) (s 0 + q) (by ring)
    have w1402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m2 m3 m5 m6 m7 hlast j0 j1 p1 g0 g1 hs1391 hs1397 w1402 A1400; rcases A1400 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1403 := L7 (0) (s 3 + q) (by clear * - hs1391; omega) (by clear * - m7 hlast hs1391; omega)
    have l1404 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs1391; omega) (by clear * - hs1391; omega)
    have A1405 := loc2t (s 2 + q)
    have w1406 := Wc (s 2) (s 2 + q) (by ring)
    have w1407 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1408 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq2 m0 m1 m2 m3 m4 m7 hlast j2 j4 j5 j6 p3 p4 p5 p6 g2 g4 g5 g6 w1390 hs1391 l1404 w1407 A1405; rcases A1405 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1405
    have l1409 := L6 (0) (s 2 + q) (by clear * - hs1408; omega) (by clear * - hs1408; omega)
    have l1410 := L6 (0) (s 2 + q - 1) (by clear * - hs1408; omega) (by clear * - hs1408; omega)
    have A1411 := loc2t (s 7 + q)
    have w1412 := Wc (s 7) (s 7 + q) (by ring)
    have w1413 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m3 m4 m5 m7 hlast j2 j4 j5 j6 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 w1389 w1390 hs1391 l1403 l1404 hs1408 w1412 w1413 A1411; rcases A1411 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1414 := L7 (0) (s 3 + q) (by clear * - hs1391; omega) (by clear * - hs1391; omega)
    have l1415 := L7 (0) (s 3 + q - 1) (by clear * - hs1391; omega) (by clear * - hs1391; omega)
    have A1416 := loc2t (s 7 + q)
    have w1417 := Wc (s 7) (s 7 + q) (by ring)
    have w1418 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1419 : s 7 + q = (s 2 + 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j4 j5 j6 p1 p4 p5 p6 p7 g1 g4 g5 g6 w1389 hs1391 l1414 w1417 w1418 A1416; rcases A1416 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1416
    have l1420 := L2 (1) (s 7 + q) (by clear * - hs1419; omega) (by clear * - hq1 hs1391; omega)
    have l1421 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs1419; omega) (by clear * - hs1419; omega)
    have A1422 := loc2t (s 2 + q)
    have w1423 := Wc (s 2) (s 2 + q) (by ring)
    have w1424 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1425 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m3 j0 j1 j3 j4 j5 j6 k4 p1 p2 p3 p4 p5 p6 p0 g1 g3 g4 g5 g6 w1389 w1390 hs1391 l1414 l1415 hs1419 w1423 w1424 A1422; rcases A1422 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1422
    have l1426 := L5 (0) (s 2 + q) (by clear * - hs1425; omega) (by clear * - hs1425; omega)
    have l1427 := L5 (0) (s 2 + q - 1) (by clear * - hs1425; omega) (by clear * - hs1425; omega)
    have A1428 := loc2u (s 2 - q)
    have w1429 := Wc (s 2 - q) (s 2) (by ring)
    have w1430 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1431 : s 2 - q = (s 7 - 1 * K) := by clear * - hs1419; omega
    clear A1428
    have l1432 := L7 (-1) (s 2 - q) (by clear * - hs1431; omega) (by clear * - hs1391 hs1419; omega)
    have l1433 := L6 (-1) (s 2 - q - 1) (by clear * - m6 hs1419; omega) (by clear * - hs1419; omega)
    have A1434 := loc2u (s 3 - q)
    have w1435 := Wc (s 3 - q) (s 3) (by ring)
    have w1436 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1437 : ((s 7 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)) := by clear * - hq1 m1 m3 m4 m6 j0 j1 j3 p1 p0 g0 g1 g3 w1390 hs1391 l1415 hs1425 w1435 A1434; rcases A1434 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1434
    have l1438 := L7 (-1) (s 3 - q) (by clear * - hs1437; omega) (by clear * - hs1437; omega)
    have l1439 := L7 (-1) (s 3 - q - 1) (by clear * - hs1437; omega) (by clear * - hs1437; omega)
    have A1440 := loc2u (s 6 - q)
    have w1441 := Wc (s 6 - q) (s 6) (by ring)
    have w1442 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    exfalso; (clear * - m0 m1 m3 m4 m6 j0 j1 j6 p1 p2 p3 p6 p0 g0 g1 g6 w1390 hs1391 l1415 w1424 hs1425 l1427 w1441 A1440; rcases A1440 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1443 := L0 (1) (s 3 + q) (by clear * - hs1391; omega) (by clear * - hs1391; omega)
    have l1444 := L0 (1) (s 3 + q - 1) (by clear * - hs1391; omega) (by clear * - hs1391; omega)
    have A1445 := loc2t (s 0 + q)
    have w1446 := Wc (s 0) (s 0 + q) (by ring)
    have w1447 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w1389 hs1391 l1443 w1447 A1445; rcases A1445 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1448 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1449 := loc2t (s 2 + q)
  have w1450 := Wc (s 2) (s 2 + q) (by ring)
  have w1451 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1452 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j5 j7 p1 p2 p3 p5 p7 p0 g0 g1 g2 g3 g5 g7 w1450 w1451 A1449; rcases A1449 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1449
  rcases hs1452 with hs1452 | hs1452 | hs1452 | hs1452
  ·
    have l1453 := L4 (0) (s 2 + q) (by clear * - hs1452; omega) (by clear * - hs1452; omega)
    have l1454 := L4 (0) (s 2 + q - 1) (by clear * - hs1452; omega) (by clear * - hs1452; omega)
    have A1455 := loc2t (s 0 + q)
    have w1456 := Wc (s 0) (s 0 + q) (by ring)
    have w1457 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1458 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m5 m6 m7 hlast j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 g1 g2 g3 w1451 hs1452 l1454 w1456 w1457 A1455; rcases A1455 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1455
    have l1459 := L4 (0) (s 0 + q) (by clear * - hs1458; omega) (by clear * - m0 m1 hs1452; omega)
    have l1460 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1458; omega) (by clear * - hs1458; omega)
    have A1461 := loc2t (s 1 + q)
    have w1462 := Wc (s 1) (s 1 + q) (by ring)
    have w1463 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1464 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs1452 hs1458; omega
    clear A1461
    have l1465 := L4 (0) (s 1 + q) (by clear * - hs1464; omega) (by clear * - hs1464; omega)
    have l1466 := L4 (0) (s 1 + q - 1) (by clear * - hs1464; omega) (by clear * - hs1464; omega)
    have A1467 := loc2t (s 3 + q)
    have w1468 := Wc (s 3) (s 3 + q) (by ring)
    have w1469 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j7 k4 p1 p2 p3 p4 p5 p7 p0 g1 g2 g3 g5 g7 w1451 l1454 w1456 l1459 hs1464 w1468 w1469 A1467; rcases A1467 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1470 := L5 (0) (s 2 + q) (by clear * - hs1452; omega) (by clear * - hs1452; omega)
    have l1471 := L5 (0) (s 2 + q - 1) (by clear * - hs1452; omega) (by clear * - hs1452; omega)
    have A1472 := loc2t (s 6 + q)
    have w1473 := Wc (s 6) (s 6 + q) (by ring)
    have w1474 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1475 : s 6 + q = (s 3 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m6 m7 hlast j0 j1 j5 j7 k5 p1 p2 p5 p6 p7 p0 g0 g1 g7 w1450 w1451 hs1452 l1470 l1471 w1473 w1474 A1472; rcases A1472 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1472
    have l1476 := L3 (1) (s 6 + q) (by clear * - hs1475; omega) (by clear * - m3 hs1475; omega)
    have l1477 := L2 (1) (s 6 + q - 1) (by clear * - m2 hs1475; omega) (by clear * - hs1475; omega)
    have A1478 := loc2t (s 3 + q)
    have w1479 := Wc (s 3) (s 3 + q) (by ring)
    have w1480 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m6 m7 hlast j2 j3 p3 g2 g3 w1451 hs1452 l1471 hs1475 w1479 w1480 A1478; rcases A1478 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1481 := L6 (0) (s 2 + q) (by clear * - hs1452; omega) (by clear * - m6 hs1452; omega)
    have l1482 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1452; omega) (by clear * - hs1452; omega)
    have A1483 := loc2t (s 0 + q)
    have w1484 := Wc (s 0) (s 0 + q) (by ring)
    have w1485 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1486 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m6 j0 j1 j3 j4 j5 j7 k4 k5 p1 p2 p3 p4 p5 p7 p0 g1 g3 g7 w1450 w1451 hs1452 l1481 l1482 w1484 w1485 A1483; rcases A1483 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1483
    have l1487 := L5 (0) (s 0 + q) (by clear * - hs1486; omega) (by clear * - m0 m1 hs1452; omega)
    have l1488 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1486; omega) (by clear * - hs1486; omega)
    have A1489 := loc2t (s 1 + q)
    have w1490 := Wc (s 1) (s 1 + q) (by ring)
    have w1491 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1492 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs1452 hs1486; omega
    clear A1489
    have l1493 := L5 (0) (s 1 + q) (by clear * - hs1492; omega) (by clear * - hs1492; omega)
    have l1494 := L5 (0) (s 1 + q - 1) (by clear * - hs1492; omega) (by clear * - hs1492; omega)
    have A1495 := loc2t (s 3 + q)
    have w1496 := Wc (s 3) (s 3 + q) (by ring)
    have w1497 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1498 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m6 m7 hlast j0 j1 j3 j4 j5 j7 k4 k5 p1 p2 p3 p4 p5 p7 p0 g1 g3 g7 w1450 w1451 l1481 l1482 hs1486 hs1492 w1496 w1497 A1495; rcases A1495 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1495
    have l1499 := L6 (0) (s 3 + q) (by clear * - hs1498; omega) (by clear * - hs1498; omega)
    have l1500 := L6 (0) (s 3 + q - 1) (by clear * - hs1498; omega) (by clear * - hs1498; omega)
    have A1501 := loc2t (s 4 + q)
    have w1502 := Wc (s 4) (s 4 + q) (by ring)
    have w1503 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1504 : s 4 + q = (s 7 + 0 * K) := by clear * - hq1 m1 m3 m4 j0 j1 j3 j5 j7 k5 p1 p2 p3 p4 p5 p7 p0 g1 g3 g7 w1450 w1451 l1481 l1482 hs1486 hs1492 hs1498 w1502 w1503 A1501; rcases A1501 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1501
    have l1505 := L7 (0) (s 4 + q) (by clear * - hs1504; omega) (by clear * - hq1 m4 hs1486; omega)
    have l1506 := L6 (0) (s 4 + q - 1) (by clear * - m3 hs1498; omega) (by clear * - hs1504; omega)
    have A1507 := loc2t (s 5 + q)
    have w1508 := Wc (s 5) (s 5 + q) (by ring)
    have w1509 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 j0 j1 j3 j4 j5 j7 k4 k5 p1 p2 p3 p4 p5 p7 p0 g1 g3 g7 w1450 w1451 l1481 l1482 hs1486 hs1492 w1508 w1509 A1507; rcases A1507 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1510 := L0 (1) (s 2 + q) (by clear * - hs1452; omega) (by clear * - hs1452; omega)
    have l1511 := L0 (1) (s 2 + q - 1) (by clear * - hs1452; omega) (by clear * - hs1452; omega)
    have A1512 := loc2t (s 3 + q)
    have w1513 := Wc (s 3) (s 3 + q) (by ring)
    have w1514 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 hlast j2 j3 p2 p3 g2 g3 w1451 hs1452 l1511 w1513 A1512; rcases A1512 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1515 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1516 := loc2t (s 0 + q)
  have w1517 := Wc (s 0) (s 0 + q) (by ring)
  have w1518 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1519 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 k1 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g6 g7 w1517 w1518 A1516; rcases A1516 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1516
  rcases hs1519 with hs1519 | hs1519
  ·
    have l1520 := L4 (0) (s 0 + q) (by clear * - hs1519; omega) (by clear * - m4 hs1519; omega)
    have l1521 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1519; omega) (by clear * - hs1519; omega)
    have A1522 := loc2u (s 0 - q)
    have w1523 := Wc (s 0 - q) (s 0) (by ring)
    have w1524 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 hq2 j0 j1 j2 j3 j4 j5 j6 j7 k1 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g6 g7 w1517 hs1519 l1520 w1523 w1524 A1522; rcases A1522 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1525 := L5 (0) (s 0 + q) (by clear * - hs1519; omega) (by clear * - m5 hs1519; omega)
    have l1526 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1519; omega) (by clear * - hs1519; omega)
    have A1527 := loc2t (s 1 + q)
    have w1528 := Wc (s 1) (s 1 + q) (by ring)
    have w1529 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1530 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j6 j7 p1 p6 p7 g1 g6 g7 w1517 hs1519 l1525 w1528 A1527; rcases A1527 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1527
    have l1531 := L5 (0) (s 1 + q) (by clear * - hs1530; omega) (by clear * - hs1530; omega)
    have l1532 := L5 (0) (s 1 + q - 1) (by clear * - hs1530; omega) (by clear * - hs1530; omega)
    have A1533 := loc2t (s 4 + q)
    have w1534 := Wc (s 4) (s 4 + q) (by ring)
    have w1535 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1536 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 j4 j6 j7 p6 p7 p0 g4 g6 g7 w1518 hs1519 l1526 hs1530 w1535 A1533; rcases A1533 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1533
    have l1537 := L7 (0) (s 4 + q) (by clear * - hs1536; omega) (by clear * - hs1536; omega)
    have l1538 := L7 (0) (s 4 + q - 1) (by clear * - hs1536; omega) (by clear * - hs1536; omega)
    have A1539 := loc2t (s 5 + q)
    have w1540 := Wc (s 5) (s 5 + q) (by ring)
    have w1541 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m6 j6 j7 p6 p7 g6 g7 hs1519 hs1530 hs1536 w1540 A1539; rcases A1539 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1542 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1543 := loc2t (s 2 + q)
  have w1544 := Wc (s 2) (s 2 + q) (by ring)
  have w1545 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1546 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j6 j7 k4 p1 p2 p3 p4 p6 p7 p0 g0 g1 g2 g3 g6 g7 w1544 w1545 A1543; rcases A1543 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1543
  rcases hs1546 with hs1546 | hs1546
  ·
    have l1547 := L4 (0) (s 2 + q) (by clear * - hs1546; omega) (by clear * - hs1546; omega)
    have l1548 := L4 (0) (s 2 + q - 1) (by clear * - hs1546; omega) (by clear * - hs1546; omega)
    have A1549 := loc2t (s 0 + q)
    have w1550 := Wc (s 0) (s 0 + q) (by ring)
    have w1551 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1552 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m5 m6 m7 hlast j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 g1 g2 g3 w1545 hs1546 l1548 w1550 w1551 A1549; rcases A1549 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1549
    have l1553 := L4 (0) (s 0 + q) (by clear * - hs1552; omega) (by clear * - m0 m1 hs1546; omega)
    have l1554 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1552; omega) (by clear * - hs1552; omega)
    have A1555 := loc2t (s 1 + q)
    have w1556 := Wc (s 1) (s 1 + q) (by ring)
    have w1557 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1558 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs1546 hs1552; omega
    clear A1555
    have l1559 := L4 (0) (s 1 + q) (by clear * - hs1558; omega) (by clear * - hs1558; omega)
    have l1560 := L4 (0) (s 1 + q - 1) (by clear * - hs1558; omega) (by clear * - hs1558; omega)
    have A1561 := loc2t (s 3 + q)
    have w1562 := Wc (s 3) (s 3 + q) (by ring)
    have w1563 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m5 m6 j0 j1 j2 j3 j4 j6 j7 k4 p1 p2 p3 p4 p6 p7 p0 g1 g2 g3 g6 g7 w1545 hs1546 l1548 hs1552 w1562 w1563 A1561; rcases A1561 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1564 := L0 (1) (s 2 + q) (by clear * - hs1546; omega) (by clear * - hs1546; omega)
    have l1565 := L0 (1) (s 2 + q - 1) (by clear * - hs1546; omega) (by clear * - hs1546; omega)
    have A1566 := loc2t (s 3 + q)
    have w1567 := Wc (s 3) (s 3 + q) (by ring)
    have w1568 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 hlast j2 j3 p2 p3 g2 g3 w1545 hs1546 l1565 w1567 A1566; rcases A1566 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1569 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1570 := loc2t (s 0 + q)
  have w1571 := Wc (s 0) (s 0 + q) (by ring)
  have w1572 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1573 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k1 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g5 g7 w1571 w1572 A1570; rcases A1570 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1570
  rcases hs1573 with hs1573 | hs1573
  ·
    have l1574 := L4 (0) (s 0 + q) (by clear * - hs1573; omega) (by clear * - m4 hs1573; omega)
    have l1575 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1573; omega) (by clear * - hs1573; omega)
    have A1576 := loc2u (s 0 - q)
    have w1577 := Wc (s 0 - q) (s 0) (by ring)
    have w1578 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1579 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 hq2 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k1 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g5 g7 hs1573 w1577 w1578 A1576; rcases A1576 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1576
    have l1580 := L6 (-1) (s 0 - q) (by clear * - hs1579; omega) (by clear * - m6 hs1579; omega)
    have l1581 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1579; omega) (by clear * - hs1579; omega)
    have A1582 := loc2t (s 4 + q)
    have w1583 := Wc (s 4) (s 4 + q) (by ring)
    have w1584 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1585 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - hq2 m0 m1 m2 m3 m4 m5 m6 j0 j5 j6 j7 k6 p5 p6 p7 p0 g5 g7 w1571 hs1573 l1574 hs1579 w1583 A1582; rcases A1582 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1582
    have l1586 := L6 (0) (s 4 + q) (by clear * - hs1585; omega) (by clear * - hs1585; omega)
    have l1587 := L6 (0) (s 4 + q - 1) (by clear * - hs1585; omega) (by clear * - hs1585; omega)
    have A1588 := loc2t (s 1 + q)
    have w1589 := Wc (s 1) (s 1 + q) (by ring)
    have w1590 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 j2 j3 j6 p2 p3 p4 p6 g2 g3 g6 hs1573 hs1579 w1583 w1584 hs1585 l1586 l1587 w1589 A1588; rcases A1588 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1591 := L6 (0) (s 0 + q) (by clear * - hs1573; omega) (by clear * - m6 hs1573; omega)
    have l1592 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1573; omega) (by clear * - hs1573; omega)
    have A1593 := loc2t (s 1 + q)
    have w1594 := Wc (s 1) (s 1 + q) (by ring)
    have w1595 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1596 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 k1 p1 p0 g1 hs1573 w1594 A1593; rcases A1593 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1593
    have l1597 := L6 (0) (s 1 + q) (by clear * - hs1596; omega) (by clear * - hs1596; omega)
    have l1598 := L6 (0) (s 1 + q - 1) (by clear * - hs1596; omega) (by clear * - hs1596; omega)
    have A1599 := loc2t (s 4 + q)
    have w1600 := Wc (s 4) (s 4 + q) (by ring)
    have w1601 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j0 j1 j2 j3 j5 j6 k6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g3 g5 hs1573 w1594 hs1596 l1597 w1600 w1601 A1599; rcases A1599 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J8CycleWords
