import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 20

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-++-+---+, -++-+--+-, -++-+--++, -++-+-+--, -++-+-+-+, -++-+-++-, -++-+-+++, -++-++---, -++-++--+, -++-++-+-, -++-++-++, -++-+++--, -++-+++-+ of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub12690 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs12669 : s 0 + q = (s 3 + 0 * K))
    (hs12687 : s 3 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w12667 := Wc (s 0) (s 0 + q) (by ring)
  have w12668 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l12681 := L3 (0) (s 0 + q) (by clear * - hs12669; omega) (by clear * - m3 hs12669; omega)
  have l12682 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs12669; omega) (by clear * - hs12669; omega)
  have w12685 := Wc (s 3 - q) (s 3) (by ring)
  have w12686 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l12688 := L0 (0) (s 3 - q) (by clear * - hs12669; omega) (by clear * - m0 hs12669; omega)
  have l12689 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs12669; omega) (by clear * - hs12669; omega)
  have A12691 := loc2t (s 3 + q)
  have w12692 := Wc (s 3) (s 3 + q) (by ring)
  have w12693 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs12694 : s 3 + q = (s 5 + 0 * K) ∨ s 3 + q = (s 6 + 0 * K) ∨ s 3 + q = (s 7 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 p1 p2 p3 p0 g1 g2 w12667 w12668 hs12669 l12681 l12682 w12692 w12693 A12691; rcases A12691 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A12691
  rcases hs12694 with hs12694 | hs12694 | hs12694
  ·
    have l12695 := L5 (0) (s 3 + q) (by clear * - hs12694; omega) (by clear * - m5 hs12694; omega)
    have l12696 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs12694; omega) (by clear * - hs12694; omega)
    have A12697 := loc2t (s 5 + q)
    have w12698 := Wc (s 5) (s 5 + q) (by ring)
    have w12699 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs12700 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p3 p5 g1 g2 w12667 hs12669 l12681 w12692 w12693 hs12694 l12695 l12696 w12698 w12699 A12697; rcases A12697 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12697
    have l12701 := L1 (1) (s 5 + q) (by clear * - hs12700; omega) (by clear * - hs12700; omega)
    have l12702 := L1 (1) (s 5 + q - 1) (by clear * - hs12700; omega) (by clear * - hs12700; omega)
    have A12703 := loc2t (s 6 + q)
    have w12704 := Wc (s 6) (s 6 + q) (by ring)
    have w12705 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - m0 m5 m6 m7 m8 hlast j1 j2 j6 p1 p2 p3 p6 g1 g2 g6 w12667 hs12669 l12681 w12692 w12693 hs12694 l12695 l12696 hs12700 w12704 A12703; rcases A12703 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12706 := L6 (0) (s 3 + q) (by clear * - hs12694; omega) (by clear * - m6 hs12694; omega)
    have l12707 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs12694; omega) (by clear * - hs12694; omega)
    have A12708 := loc2t (s 1 + q)
    have w12709 := Wc (s 1) (s 1 + q) (by ring)
    have w12710 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs12711 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j2 j5 p2 p3 p5 g1 g2 g5 w12693 hs12694 l12707 w12709 w12710 A12708; rcases A12708 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12708
    have l12712 := L3 (0) (s 1 + q) (by clear * - hs12711; omega) (by clear * - hs12711; omega)
    have l12713 := L3 (0) (s 1 + q - 1) (by clear * - hs12711; omega) (by clear * - hs12711; omega)
    have A12714 := loc2t (s 6 + q)
    have w12715 := Wc (s 6) (s 6 + q) (by ring)
    have w12716 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs12717 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - hA m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p3 p6 g1 g2 w12667 hs12669 l12681 w12692 w12693 hs12694 l12706 l12707 hs12711 w12715 w12716 A12714; rcases A12714 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12714
    have l12718 := L1 (1) (s 6 + q) (by clear * - hs12717; omega) (by clear * - hs12717; omega)
    have l12719 := L1 (1) (s 6 + q - 1) (by clear * - hs12717; omega) (by clear * - hs12717; omega)
    have A12720 := loc2t (s 4 + q)
    have w12721 := Wc (s 4) (s 4 + q) (by ring)
    have w12722 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs12723 : s 4 + q = (s 8 + 0 * K) := by clear * - m0 m4 m5 m6 m7 m8 hlast j1 j2 j5 j7 p1 p2 p3 p4 p5 p7 g1 g2 g5 g7 w12667 l12681 w12693 l12707 hs12711 hs12717 w12721 w12722 A12720; rcases A12720 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12720
    have l12724 := L8 (0) (s 4 + q) (by clear * - hs12723; omega) (by clear * - m8 hlast hs12723; omega)
    have l12725 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs12723; omega) (by clear * - hs12723; omega)
    have A12726 := loc2t (s 2 + q)
    have w12727 := Wc (s 2) (s 2 + q) (by ring)
    have w12728 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs12729 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hA m0 m2 m6 m7 m8 hlast j2 j5 p3 p5 g2 g5 hs12669 w12693 hs12694 l12707 hs12717 hs12723 w12728 A12726; rcases A12726 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12726
    have l12730 := L5 (0) (s 2 + q) (by clear * - hs12729; omega) (by clear * - hs12729; omega)
    have l12731 := L5 (0) (s 2 + q - 1) (by clear * - hs12729; omega) (by clear * - hs12729; omega)
    have A12732 := loc2t (s 5 + q)
    have w12733 := Wc (s 5) (s 5 + q) (by ring)
    have w12734 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs12735 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m4 m6 m7 m8 hlast j1 j2 j5 p1 p2 p3 g1 g2 g5 w12693 hs12694 l12707 hs12717 hs12723 hs12729 w12733 w12734 A12732; rcases A12732 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12732
    have l12736 := L8 (0) (s 5 + q) (by clear * - hs12735; omega) (by clear * - hs12735; omega)
    have l12737 := L8 (0) (s 5 + q - 1) (by clear * - hs12735; omega) (by clear * - hs12735; omega)
    have A12738 := loc2t (s 7 + q)
    have w12739 := Wc (s 7) (s 7 + q) (by ring)
    have w12740 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - m0 m6 m7 j1 j2 j7 p1 p2 p7 g1 g2 g7 w12667 hs12669 l12681 w12692 hs12694 l12706 hs12717 hs12723 hs12735 w12739 A12738; rcases A12738 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12741 := L7 (0) (s 3 + q) (by clear * - hs12694; omega) (by clear * - m7 hs12694; omega)
    have l12742 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs12694; omega) (by clear * - hs12694; omega)
    have A12743 := loc2t (s 1 + q)
    have w12744 := Wc (s 1) (s 1 + q) (by ring)
    have w12745 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs12746 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j5 j6 p2 p3 p5 p6 g1 g2 g5 g6 w12693 hs12694 l12742 w12744 w12745 A12743; rcases A12743 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12743
    have l12747 := L3 (0) (s 1 + q) (by clear * - hs12746; omega) (by clear * - hs12746; omega)
    have l12748 := L3 (0) (s 1 + q - 1) (by clear * - hs12746; omega) (by clear * - hs12746; omega)
    have A12749 := loc2t (s 2 + q)
    have w12750 := Wc (s 2) (s 2 + q) (by ring)
    have w12751 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs12752 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m4 m7 m8 hlast j1 j2 j5 j6 p1 p2 p3 p5 p6 g1 g2 g5 g6 w12667 l12681 w12693 hs12694 l12742 hs12746 w12750 w12751 A12749; rcases A12749 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12749
    have l12753 := L6 (0) (s 2 + q) (by clear * - hs12752; omega) (by clear * - hs12752; omega)
    have l12754 := L6 (0) (s 2 + q - 1) (by clear * - hs12752; omega) (by clear * - hs12752; omega)
    have A12755 := loc2t (s 4 + q)
    have w12756 := Wc (s 4) (s 4 + q) (by ring)
    have w12757 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs12758 : s 4 + q = (s 8 + 0 * K) := by clear * - m0 m2 m4 m5 m7 m8 hlast j1 j2 j5 j6 p1 p2 p3 p4 p5 p6 g1 g2 g5 g6 w12667 l12681 w12693 l12742 hs12746 hs12752 w12756 w12757 A12755; rcases A12755 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12755
    have l12759 := L8 (0) (s 4 + q) (by clear * - hs12758; omega) (by clear * - m8 hlast hs12758; omega)
    have l12760 := L7 (0) (s 4 + q - 1) (by clear * - hs12694 hs12746; omega) (by clear * - hs12758; omega)
    have A12761 := loc2t (s 5 + q)
    have w12762 := Wc (s 5) (s 5 + q) (by ring)
    have w12763 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs12764 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m0 m2 m4 m5 m8 hlast j1 j2 j5 j6 p1 p2 p3 p6 g1 g2 g5 g6 w12693 l12742 hs12746 hs12752 hs12758 w12762 w12763 A12761; rcases A12761 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12761
    have l12765 := L8 (0) (s 5 + q) (by clear * - hs12764; omega) (by clear * - hs12764; omega)
    have l12766 := L8 (0) (s 5 + q - 1) (by clear * - hs12764; omega) (by clear * - hs12764; omega)
    have A12767 := loc2t (s 6 + q)
    have w12768 := Wc (s 6) (s 6 + q) (by ring)
    have w12769 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - m5 m7 j1 j2 j5 j6 p1 p2 p3 p5 p6 g1 g2 g5 g6 w12667 hs12669 l12681 w12693 hs12694 l12742 hs12752 w12756 l12759 hs12764 w12768 w12769 A12767; rcases A12767 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub12683 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs12669 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w12667 := Wc (s 0) (s 0 + q) (by ring)
  have w12668 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l12681 := L3 (0) (s 0 + q) (by clear * - hs12669; omega) (by clear * - m3 hs12669; omega)
  have l12682 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs12669; omega) (by clear * - hs12669; omega)
  have A12684 := loc2u (s 3 - q)
  have w12685 := Wc (s 3 - q) (s 3) (by ring)
  have w12686 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs12687 : s 3 - q = (s 0 + 0 * K) := by clear * - hs12669; omega
  clear A12684
  have l12688 := L0 (0) (s 3 - q) (by clear * - hs12669; omega) (by clear * - m0 hs12669; omega)
  have l12689 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs12669; omega) (by clear * - hs12669; omega)
  exact sub12690 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs12669 hs12687

theorem sub12665 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A12666 := loc2t (s 0 + q)
  have w12667 := Wc (s 0) (s 0 + q) (by ring)
  have w12668 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs12669 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k3 k5 p1 p2 p3 p4 p5 p8 p0 g1 g2 g4 g8 w12667 w12668 A12666; rcases A12666 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A12666
  rcases hs12669 with hs12669 | hs12669 | hs12669 | hs12669 | hs12669 | hs12669 | hs12669
  ·
    have l12670 := L0 (0) (s 0 + q) (by clear * - hs12669; omega) (by clear * - hs12669; omega)
    have l12671 := L0 (0) (s 0 + q - 1) (by clear * - hs12669; omega) (by clear * - hs12669; omega)
    have A12672 := loc2t (s 4 + q)
    have w12673 := Wc (s 4) (s 4 + q) (by ring)
    have w12674 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs12675 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 k3 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g5 g6 g7 w12668 hs12669 l12671 w12673 w12674 A12672; rcases A12672 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12672
    have l12676 := L5 (0) (s 4 + q) (by clear * - hs12675; omega) (by clear * - hs12675; omega)
    have l12677 := L5 (0) (s 4 + q - 1) (by clear * - hs12675; omega) (by clear * - hs12675; omega)
    have A12678 := loc2t (s 1 + q)
    have w12679 := Wc (s 1) (s 1 + q) (by ring)
    have w12680 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m6 m7 m8 hlast j0 j1 j2 j3 j4 k3 p2 p3 p4 g1 g2 g4 w12668 hs12669 l12671 w12673 hs12675 l12676 w12680 A12678; rcases A12678 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12681 := L3 (0) (s 0 + q) (by clear * - hs12669; omega) (by clear * - m3 hs12669; omega)
    have l12682 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs12669; omega) (by clear * - hs12669; omega)
    exact sub12683 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs12669
  ·
    have l12770 := L5 (0) (s 0 + q) (by clear * - hs12669; omega) (by clear * - m5 hs12669; omega)
    have l12771 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs12669; omega) (by clear * - hs12669; omega)
    have A12772 := loc2t (s 1 + q)
    have w12773 := Wc (s 1) (s 1 + q) (by ring)
    have w12774 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs12775 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 k3 p1 p2 p3 p4 p6 p7 p0 g1 g2 g4 g6 g7 w12667 w12668 hs12669 l12770 l12771 w12773 w12774 A12772; rcases A12772 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12772
    have l12776 := L5 (0) (s 1 + q) (by clear * - hs12775; omega) (by clear * - hs12775; omega)
    have l12777 := L5 (0) (s 1 + q - 1) (by clear * - hs12775; omega) (by clear * - hs12775; omega)
    have A12778 := loc2t (s 2 + q)
    have w12779 := Wc (s 2) (s 2 + q) (by ring)
    have w12780 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs12781 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 j1 j2 j6 j7 p1 p2 p6 p7 g1 g2 g6 g7 w12667 hs12669 l12770 hs12775 w12779 w12780 A12778; rcases A12778 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12778
    have l12782 := L8 (0) (s 2 + q) (by clear * - hs12781; omega) (by clear * - hs12781; omega)
    have l12783 := L8 (0) (s 2 + q - 1) (by clear * - hs12781; omega) (by clear * - hs12781; omega)
    have A12784 := loc2t (s 3 + q)
    have w12785 := Wc (s 3) (s 3 + q) (by ring)
    have w12786 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12787 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 m4 hs12669 hs12781; omega
    clear A12784
    have l12788 := L8 (0) (s 3 + q) (by clear * - hs12787; omega) (by clear * - hs12787; omega)
    have l12789 := L8 (0) (s 3 + q - 1) (by clear * - hs12787; omega) (by clear * - hs12787; omega)
    have A12790 := loc2t (s 4 + q)
    have w12791 := Wc (s 4) (s 4 + q) (by ring)
    have w12792 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs12793 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 m4 hs12669 hs12781; omega
    clear A12790
    have l12794 := L8 (0) (s 4 + q) (by clear * - hs12793; omega) (by clear * - hs12793; omega)
    have l12795 := L8 (0) (s 4 + q - 1) (by clear * - hs12793; omega) (by clear * - hs12793; omega)
    have A12796 := loc2t (s 5 + q)
    have w12797 := Wc (s 5) (s 5 + q) (by ring)
    have w12798 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m6 m7 j1 j2 p1 p2 g1 g2 w12667 hs12669 l12770 hs12775 w12779 hs12781 l12782 w12797 A12796; rcases A12796 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12799 := L6 (0) (s 0 + q) (by clear * - hs12669; omega) (by clear * - m6 hs12669; omega)
    have l12800 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs12669; omega) (by clear * - hs12669; omega)
    have A12801 := loc2t (s 2 + q)
    have w12802 := Wc (s 2) (s 2 + q) (by ring)
    have w12803 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs12804 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j2 j7 p1 p2 p7 g1 g2 g7 w12667 hs12669 l12799 w12802 w12803 A12801; rcases A12801 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12801
    have l12805 := L8 (0) (s 2 + q) (by clear * - hs12804; omega) (by clear * - hs12804; omega)
    have l12806 := L8 (0) (s 2 + q - 1) (by clear * - hs12804; omega) (by clear * - hs12804; omega)
    have A12807 := loc2t (s 3 + q)
    have w12808 := Wc (s 3) (s 3 + q) (by ring)
    have w12809 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12810 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 m4 m5 hs12669 hs12804; omega
    clear A12807
    have l12811 := L8 (0) (s 3 + q) (by clear * - hs12810; omega) (by clear * - hs12810; omega)
    have l12812 := L8 (0) (s 3 + q - 1) (by clear * - hs12810; omega) (by clear * - hs12810; omega)
    have A12813 := loc2t (s 4 + q)
    have w12814 := Wc (s 4) (s 4 + q) (by ring)
    have w12815 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs12816 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 m4 m5 hs12669 hs12804; omega
    clear A12813
    have l12817 := L8 (0) (s 4 + q) (by clear * - hs12816; omega) (by clear * - hs12816; omega)
    have l12818 := L8 (0) (s 4 + q - 1) (by clear * - hs12816; omega) (by clear * - hs12816; omega)
    have A12819 := loc2t (s 5 + q)
    have w12820 := Wc (s 5) (s 5 + q) (by ring)
    have w12821 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs12822 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 m4 m5 hs12669 hs12804; omega
    clear A12819
    have l12823 := L8 (0) (s 5 + q) (by clear * - hs12822; omega) (by clear * - hs12822; omega)
    have l12824 := L8 (0) (s 5 + q - 1) (by clear * - hs12822; omega) (by clear * - hs12822; omega)
    have A12825 := loc2t (s 6 + q)
    have w12826 := Wc (s 6) (s 6 + q) (by ring)
    have w12827 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 g1 g2 w12667 hs12669 l12799 w12802 hs12804 l12805 w12826 A12825; rcases A12825 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12828 := L6 (0) (s 0 + q) (by clear * - hs12669; omega) (by clear * - hs12669; omega)
    have l12829 := L6 (0) (s 0 + q - 1) (by clear * - hs12669; omega) (by clear * - hs12669; omega)
    have A12830 := loc2t (s 2 + q)
    have w12831 := Wc (s 2) (s 2 + q) (by ring)
    have w12832 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j2 j7 p1 p2 p7 p0 g1 g2 g7 w12667 w12668 hs12669 l12828 l12829 w12831 A12830; rcases A12830 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12833 := L7 (0) (s 0 + q) (by clear * - hs12669; omega) (by clear * - m7 hs12669; omega)
    have l12834 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs12669; omega) (by clear * - hs12669; omega)
    have A12835 := loc2t (s 3 + q)
    have w12836 := Wc (s 3) (s 3 + q) (by ring)
    have w12837 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12838 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 w12667 hs12669 l12833 w12837 A12835; rcases A12835 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12835
    have l12839 := L8 (0) (s 3 + q) (by clear * - hs12838; omega) (by clear * - hs12838; omega)
    have l12840 := L8 (0) (s 3 + q - 1) (by clear * - hs12838; omega) (by clear * - hs12838; omega)
    have A12841 := loc2t (s 4 + q)
    have w12842 := Wc (s 4) (s 4 + q) (by ring)
    have w12843 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j5 j6 p5 p6 p0 g5 g6 w12668 hs12669 l12834 hs12838 w12842 A12841; rcases A12841 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12844 := L8 (0) (s 0 + q) (by clear * - hs12669; omega) (by clear * - hs12669; omega)
    have l12845 := L8 (0) (s 0 + q - 1) (by clear * - hs12669; omega) (by clear * - hs12669; omega)
    have A12846 := loc2t (s 1 + q)
    have w12847 := Wc (s 1) (s 1 + q) (by ring)
    have w12848 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs12849 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hs12669; omega
    clear A12846
    have l12850 := L8 (0) (s 1 + q) (by clear * - hs12849; omega) (by clear * - hs12849; omega)
    have l12851 := L8 (0) (s 1 + q - 1) (by clear * - hs12849; omega) (by clear * - hs12849; omega)
    have A12852 := loc2t (s 2 + q)
    have w12853 := Wc (s 2) (s 2 + q) (by ring)
    have w12854 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 g1 g2 w12667 hs12669 l12844 w12853 A12852; rcases A12852 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub12855 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A12856 := loc2t (s 0 + q)
  have w12857 := Wc (s 0) (s 0 + q) (by ring)
  have w12858 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs12859 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k3 k5 p1 p2 p3 p4 p5 p8 p0 g0 g1 g2 g4 g8 w12857 w12858 A12856; rcases A12856 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A12856
  rcases hs12859 with hs12859 | hs12859 | hs12859 | hs12859 | hs12859 | hs12859 | hs12859
  ·
    have l12860 := L0 (0) (s 0 + q) (by clear * - hs12859; omega) (by clear * - hs12859; omega)
    have l12861 := L0 (0) (s 0 + q - 1) (by clear * - hs12859; omega) (by clear * - hs12859; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w12858 l12861; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g7 w12858 l12861; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g7 w12858 l12861; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12858 l12861; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g7 w12858 l12861; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w12858 l12861; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w12858 l12861; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g7 w12858 l12861; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w12858 l12861; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T41
  ·
    have l12862 := L3 (0) (s 0 + q) (by clear * - hs12859; omega) (by clear * - m3 hs12859; omega)
    have l12863 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs12859; omega) (by clear * - hs12859; omega)
    have A12864 := loc2u (s 3 - q)
    have w12865 := Wc (s 3 - q) (s 3) (by ring)
    have w12866 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs12867 : s 3 - q = (s 0 + 0 * K) := by clear * - hs12859; omega
    clear A12864
    have l12868 := L0 (0) (s 3 - q) (by clear * - hs12859; omega) (by clear * - m0 hs12859; omega)
    have l12869 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs12859; omega) (by clear * - hs12859; omega)
    have A12870 := loc2t (s 3 + q)
    have w12871 := Wc (s 3) (s 3 + q) (by ring)
    have w12872 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12873 : s 3 + q = (s 5 + 0 * K) ∨ s 3 + q = (s 6 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j8 p1 p2 p3 p8 p0 g1 g2 g8 w12857 w12858 hs12859 l12862 l12863 w12871 w12872 A12870; rcases A12870 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12870
    rcases hs12873 with hs12873 | hs12873
    ·
      have l12874 := L5 (0) (s 3 + q) (by clear * - hs12873; omega) (by clear * - m5 hs12873; omega)
      have l12875 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs12873; omega) (by clear * - hs12873; omega)
      have A12876 := loc2t (s 5 + q)
      have w12877 := Wc (s 5) (s 5 + q) (by ring)
      have w12878 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs12879 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p3 p5 g1 g2 w12857 hs12859 l12862 w12871 w12872 hs12873 l12874 l12875 w12877 w12878 A12876; rcases A12876 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12876
      have l12880 := L1 (1) (s 5 + q) (by clear * - hs12879; omega) (by clear * - hs12879; omega)
      have l12881 := L1 (1) (s 5 + q - 1) (by clear * - hs12879; omega) (by clear * - hs12879; omega)
      have A12882 := loc2t (s 6 + q)
      have w12883 := Wc (s 6) (s 6 + q) (by ring)
      have w12884 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (clear * - m0 m3 m5 m6 m7 m8 hlast j1 j2 j6 p1 p2 p5 p6 g1 g2 g6 w12857 hs12859 l12862 w12871 hs12873 l12874 w12878 hs12879 l12881 w12883 A12882; rcases A12882 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l12885 := L6 (0) (s 3 + q) (by clear * - hs12873; omega) (by clear * - m6 hs12873; omega)
      have l12886 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs12873; omega) (by clear * - hs12873; omega)
      have A12887 := loc2t (s 1 + q)
      have w12888 := Wc (s 1) (s 1 + q) (by ring)
      have w12889 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs12890 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j2 j5 p2 p3 p5 g1 g2 g5 hs12859 w12872 hs12873 l12886 w12888 w12889 A12887; rcases A12887 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12887
      have l12891 := L3 (0) (s 1 + q) (by clear * - hs12890; omega) (by clear * - hs12890; omega)
      have l12892 := L3 (0) (s 1 + q - 1) (by clear * - hs12890; omega) (by clear * - hs12890; omega)
      have A12893 := loc2t (s 6 + q)
      have w12894 := Wc (s 6) (s 6 + q) (by ring)
      have w12895 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs12896 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - hA m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p3 p6 g1 g2 w12857 hs12859 l12862 w12871 w12872 hs12873 l12885 l12886 hs12890 w12894 w12895 A12893; rcases A12893 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12893
      have l12897 := L1 (1) (s 6 + q) (by clear * - hs12896; omega) (by clear * - hs12896; omega)
      have l12898 := L1 (1) (s 6 + q - 1) (by clear * - hs12896; omega) (by clear * - hs12896; omega)
      have A12899 := loc2t (s 4 + q)
      have w12900 := Wc (s 4) (s 4 + q) (by ring)
      have w12901 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs12902 : s 4 + q = (s 7 + 0 * K) := by clear * - m0 m2 m3 m4 m5 m6 j1 j2 j5 j8 p1 p2 p3 p4 p5 p8 g1 g2 g5 g8 w12857 hs12859 l12862 w12872 l12886 hs12896 w12900 w12901 A12899; rcases A12899 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12899
      have l12903 := L7 (0) (s 4 + q) (by clear * - hs12902; omega) (by clear * - m7 hs12902; omega)
      have l12904 := L6 (0) (s 4 + q - 1) (by clear * - hs12873 hs12890; omega) (by clear * - hs12902; omega)
      have A12905 := loc2t (s 2 + q)
      have w12906 := Wc (s 2) (s 2 + q) (by ring)
      have w12907 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs12908 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hA m0 m2 m6 m7 m8 hlast j2 j5 p3 p5 g2 g5 hs12859 w12872 hs12873 l12886 hs12896 hs12902 w12907 A12905; rcases A12905 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12905
      have l12909 := L5 (0) (s 2 + q) (by clear * - hs12908; omega) (by clear * - hs12908; omega)
      have l12910 := L5 (0) (s 2 + q - 1) (by clear * - hs12908; omega) (by clear * - hs12908; omega)
      have A12911 := loc2t (s 7 + q)
      have w12912 := Wc (s 7) (s 7 + q) (by ring)
      have w12913 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs12914 : s 7 + q = (s 2 + 1 * K) := by clear * - m0 m4 m6 m7 m8 hlast j1 j2 j8 p1 p2 p7 p8 p0 g1 g2 g8 w12857 w12858 l12862 l12863 w12871 l12885 hs12890 hs12896 hs12908 w12912 w12913 A12911; rcases A12911 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12911
      have l12915 := L2 (1) (s 7 + q) (by clear * - hs12914; omega) (by clear * - m2 hs12914; omega)
      have l12916 := L1 (1) (s 7 + q - 1) (by clear * - m6 hs12896; omega) (by clear * - hs12914; omega)
      have A12917 := loc2t (s 8 + q)
      have w12918 := Wc (s 8) (s 8 + q) (by ring)
      have w12919 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs12920 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 hlast hs12859 hs12914; omega
      clear A12917
      have l12921 := L2 (1) (s 8 + q) (by clear * - hs12920; omega) (by clear * - hs12920; omega)
      have l12922 := L2 (1) (s 8 + q - 1) (by clear * - hs12920; omega) (by clear * - hs12920; omega)
      have A12923 := loc2u (s 0 - q)
      have w12924 := Wc (s 0 - q) (s 0) (by ring)
      have w12925 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (clear * - m0 m4 m6 m7 m8 hlast j1 j2 j5 p1 p2 p3 p5 g1 g2 g5 hs12859 w12872 l12886 hs12896 hs12902 hs12908 w12924 A12923; rcases A12923 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12926 := L5 (0) (s 0 + q) (by clear * - hs12859; omega) (by clear * - m5 hs12859; omega)
    have l12927 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs12859; omega) (by clear * - hs12859; omega)
    have A12928 := loc2u (s 0 - q)
    have w12929 := Wc (s 0 - q) (s 0) (by ring)
    have w12930 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j8 k3 p1 p2 p3 p4 p8 p0 g1 g2 g4 g8 w12857 w12858 hs12859 l12926 l12927 w12929 w12930 A12928; rcases A12928 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12931 := L6 (0) (s 0 + q) (by clear * - hs12859; omega) (by clear * - m6 hs12859; omega)
    have l12932 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs12859; omega) (by clear * - hs12859; omega)
    have A12933 := loc2t (s 6 + q)
    have w12934 := Wc (s 6) (s 6 + q) (by ring)
    have w12935 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs12936 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) ∨ s 6 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j8 p8 p0 g0 g8 w12857 hs12859 l12931 w12934 A12933; rcases A12933 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12933
    rcases hs12936 with hs12936 | hs12936 | hs12936
    ·
      have l12937 := L6 (0) (s 6 + q) (by clear * - hs12936; omega) (by clear * - hs12936; omega)
      have l12938 := L6 (0) (s 6 + q - 1) (by clear * - hs12936; omega) (by clear * - hs12936; omega)
      have A12939 := loc2t (s 1 + q)
      have w12940 := Wc (s 1) (s 1 + q) (by ring)
      have w12941 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs12942 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs12859 hs12936; omega
      clear A12939
      have l12943 := L6 (0) (s 1 + q) (by clear * - hs12942; omega) (by clear * - hs12942; omega)
      have l12944 := L6 (0) (s 1 + q - 1) (by clear * - hs12942; omega) (by clear * - hs12942; omega)
      have A12945 := loc2t (s 2 + q)
      have w12946 := Wc (s 2) (s 2 + q) (by ring)
      have w12947 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j1 j2 p1 p2 g1 g2 w12857 l12931 hs12936 hs12942 w12946 A12945; rcases A12945 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l12948 := L8 (0) (s 6 + q) (by clear * - hs12936; omega) (by clear * - hq1 hs12859; omega)
      have l12949 := L7 (0) (s 6 + q - 1) (by clear * - m7 hs12936; omega) (by clear * - hs12936; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12857 l12931 w12934 l12948; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p0 g1 g2 g4 w12857 w12858 l12931 l12932 w12934 l12948; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p0 g1 g2 g4 w12857 w12858 l12931 l12932 w12934 l12948; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12857 l12931 w12934 l12948; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p0 g1 g2 g4 w12857 w12858 l12931 l12932 w12934 l12948; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w12857 l12931 w12934 l12948; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12857 l12931 w12934 l12948; omega
      have e7 : v 7 = 1 := by clear * - j7 p6 p7 p0 g7 w12858 l12932 w12934 w12935 l12948 l12949; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12857 l12931 w12934 l12948; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T41
    ·
      have l12950 := L8 (0) (s 6 + q) (by clear * - hs12936; omega) (by clear * - hs12936; omega)
      have l12951 := L8 (0) (s 6 + q - 1) (by clear * - hs12936; omega) (by clear * - hs12936; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12857 l12931 w12934 l12950; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p0 g1 g2 g4 w12857 w12858 l12931 l12932 w12934 l12950; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p0 g1 g2 g4 w12857 w12858 l12931 l12932 w12934 l12950; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12857 l12931 w12934 l12950; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p0 g1 g2 g4 w12857 w12858 l12931 l12932 w12934 l12950; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w12857 l12931 w12934 l12950; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12857 l12931 w12934 l12950; omega
      have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w12857 l12931 w12934 l12950; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12857 l12931 w12934 l12950; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T41
  ·
    have l12952 := L6 (0) (s 0 + q) (by clear * - hs12859; omega) (by clear * - hs12859; omega)
    have l12953 := L6 (0) (s 0 + q - 1) (by clear * - hs12859; omega) (by clear * - hs12859; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w12857 w12858 l12952 l12953; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k5 k6 p1 p2 p3 p4 p5 p6 g1 g2 g4 w12857 w12858 l12952 l12953; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k5 k6 p1 p2 p3 p4 p5 p6 g1 g2 g4 w12857 w12858 l12952 l12953; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12857 w12858 l12952 l12953; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k5 k6 p1 p2 p3 p4 p5 p6 g1 g2 g4 w12857 w12858 l12952 l12953; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w12857 w12858 l12952 l12953; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w12857 w12858 l12952 l12953; omega
    have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w12857 w12858 l12952 l12953; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w12857 w12858 l12952 l12953; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T41
  ·
    have l12954 := L8 (0) (s 0 + q) (by clear * - hs12859; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast; omega)
    have l12955 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs12859; omega) (by clear * - hs12859; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12857 l12954; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g7 w12857 w12858 l12954 l12955; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g7 w12857 w12858 l12954 l12955; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12857 l12954; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g7 w12857 w12858 l12954 l12955; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w12857 l12954; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12857 l12954; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g7 w12857 w12858 l12954 l12955; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12857 l12954; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T41
  ·
    have l12956 := L8 (0) (s 0 + q) (by clear * - hs12859; omega) (by clear * - hs12859; omega)
    have l12957 := L8 (0) (s 0 + q - 1) (by clear * - hs12859; omega) (by clear * - hs12859; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12857 l12956; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g7 w12857 l12956; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g7 w12857 l12956; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12857 l12956; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g7 w12857 l12956; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w12857 l12956; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12857 l12956; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g7 w12857 l12956; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12857 l12956; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T41
theorem sub12958 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A12959 := loc2t (s 0 + q)
  have w12960 := Wc (s 0) (s 0 + q) (by ring)
  have w12961 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs12962 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g7 g8 w12960 w12961 A12959; rcases A12959 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A12959
  rcases hs12962 with hs12962 | hs12962 | hs12962
  ·
    have l12963 := L3 (0) (s 0 + q) (by clear * - hs12962; omega) (by clear * - m3 hs12962; omega)
    have l12964 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs12962; omega) (by clear * - hs12962; omega)
    have A12965 := loc2u (s 3 - q)
    have w12966 := Wc (s 3 - q) (s 3) (by ring)
    have w12967 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs12968 : s 3 - q = (s 0 + 0 * K) := by clear * - hs12962; omega
    clear A12965
    have l12969 := L0 (0) (s 3 - q) (by clear * - hs12962; omega) (by clear * - m0 hs12962; omega)
    have l12970 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs12962; omega) (by clear * - hs12962; omega)
    have A12971 := loc2t (s 3 + q)
    have w12972 := Wc (s 3) (s 3 + q) (by ring)
    have w12973 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12974 : s 3 + q = (s 5 + 0 * K) ∨ s 3 + q = (s 6 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j7 p1 p2 p3 p7 p0 g1 g2 g7 w12960 w12961 hs12962 l12963 l12964 w12972 w12973 A12971; rcases A12971 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12971
    rcases hs12974 with hs12974 | hs12974
    ·
      have l12975 := L5 (0) (s 3 + q) (by clear * - hs12974; omega) (by clear * - m5 hs12974; omega)
      have l12976 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs12974; omega) (by clear * - hs12974; omega)
      have A12977 := loc2t (s 5 + q)
      have w12978 := Wc (s 5) (s 5 + q) (by ring)
      have w12979 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs12980 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p3 p5 g1 g2 w12960 hs12962 l12963 w12972 w12973 hs12974 l12975 l12976 w12978 w12979 A12977; rcases A12977 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12977
      have l12981 := L1 (1) (s 5 + q) (by clear * - hs12980; omega) (by clear * - hs12980; omega)
      have l12982 := L1 (1) (s 5 + q - 1) (by clear * - hs12980; omega) (by clear * - hs12980; omega)
      have A12983 := loc2t (s 6 + q)
      have w12984 := Wc (s 6) (s 6 + q) (by ring)
      have w12985 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (clear * - m0 m3 m5 m6 m7 m8 hlast j1 j2 j6 p1 p2 p5 p6 g1 g2 g6 w12960 hs12962 l12963 w12972 hs12974 l12975 w12979 hs12980 l12982 w12984 A12983; rcases A12983 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l12986 := L6 (0) (s 3 + q) (by clear * - hs12974; omega) (by clear * - m6 hs12974; omega)
      have l12987 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs12974; omega) (by clear * - hs12974; omega)
      have A12988 := loc2t (s 1 + q)
      have w12989 := Wc (s 1) (s 1 + q) (by ring)
      have w12990 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs12991 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j2 j5 p2 p3 p5 g1 g2 g5 w12973 hs12974 l12987 w12989 w12990 A12988; rcases A12988 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12988
      have l12992 := L3 (0) (s 1 + q) (by clear * - hs12991; omega) (by clear * - hs12991; omega)
      have l12993 := L3 (0) (s 1 + q - 1) (by clear * - hs12991; omega) (by clear * - hs12991; omega)
      have A12994 := loc2t (s 6 + q)
      have w12995 := Wc (s 6) (s 6 + q) (by ring)
      have w12996 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs12997 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - hA m2 m4 m5 m6 m7 m8 hlast j1 j2 j7 j8 p1 p2 p3 p6 p7 p8 p0 g1 g2 g7 g8 w12961 hs12962 l12964 w12973 hs12974 l12987 hs12991 w12995 w12996 A12994; rcases A12994 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12994
      have l12998 := L1 (1) (s 6 + q) (by clear * - hs12997; omega) (by clear * - hs12997; omega)
      have l12999 := L1 (1) (s 6 + q - 1) (by clear * - hs12997; omega) (by clear * - hs12997; omega)
      have A13000 := loc2t (s 4 + q)
      have w13001 := Wc (s 4) (s 4 + q) (by ring)
      have w13002 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs13003 : s 4 + q = (s 7 + 0 * K) := by clear * - m0 m4 m5 m6 m7 m8 hlast j1 j2 j5 j7 p1 p2 p3 p4 p5 p7 g1 g2 g5 g7 w12960 l12963 w12973 l12987 hs12991 w12995 hs12997 l12998 w13001 w13002 A13000; rcases A13000 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13000
      have l13004 := L7 (0) (s 4 + q) (by clear * - hs13003; omega) (by clear * - m7 hs13003; omega)
      have l13005 := L6 (0) (s 4 + q - 1) (by clear * - hs12974 hs12991; omega) (by clear * - hs13003; omega)
      have A13006 := loc2t (s 2 + q)
      have w13007 := Wc (s 2) (s 2 + q) (by ring)
      have w13008 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs13009 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hA m0 m2 m6 m7 m8 hlast j2 j5 p3 p5 g2 g5 hs12962 w12973 hs12974 l12987 hs12997 hs13003 w13008 A13006; rcases A13006 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13006
      have l13010 := L5 (0) (s 2 + q) (by clear * - hs13009; omega) (by clear * - hs13009; omega)
      have l13011 := L5 (0) (s 2 + q - 1) (by clear * - hs13009; omega) (by clear * - hs13009; omega)
      have A13012 := loc2t (s 5 + q)
      have w13013 := Wc (s 5) (s 5 + q) (by ring)
      have w13014 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs13015 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - m0 m4 m6 m7 m8 hlast j1 j2 j5 j8 p1 p2 p3 p5 p8 g1 g2 g5 g8 w12973 hs12974 l12987 hs12997 w13001 hs13003 l13004 hs13009 w13013 w13014 A13012; rcases A13012 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13012
      have l13016 := L7 (0) (s 5 + q) (by clear * - hs13015; omega) (by clear * - hs13015; omega)
      have l13017 := L7 (0) (s 5 + q - 1) (by clear * - hs13015; omega) (by clear * - hs13015; omega)
      have A13018 := loc2u (s 0 - q)
      have w13019 := Wc (s 0 - q) (s 0) (by ring)
      have w13020 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (clear * - hA j1 j2 j5 j8 p1 p2 p3 p5 p8 p0 g1 g2 g5 g8 w12960 hs12962 l12963 w12972 w12973 l12986 l12987 hs12997 w13001 l13004 hs13009 w13019 w13020 A13018; rcases A13018 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13021 := L5 (0) (s 0 + q) (by clear * - hs12962; omega) (by clear * - m5 hs12962; omega)
    have l13022 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs12962; omega) (by clear * - hs12962; omega)
    have A13023 := loc2u (s 0 - q)
    have w13024 := Wc (s 0 - q) (s 0) (by ring)
    have w13025 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j7 k3 p1 p2 p3 p4 p7 p0 g1 g2 g4 g7 w12960 w12961 hs12962 l13021 l13022 w13024 w13025 A13023; rcases A13023 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13026 := L6 (0) (s 0 + q) (by clear * - hs12962; omega) (by clear * - m6 hs12962; omega)
    have l13027 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs12962; omega) (by clear * - hs12962; omega)
    have A13028 := loc2t (s 5 + q)
    have w13029 := Wc (s 5) (s 5 + q) (by ring)
    have w13030 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs13031 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j5 j7 j8 p7 p8 p0 g5 g7 g8 w12961 hs12962 l13027 w13030 A13028; rcases A13028 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13028
    have l13032 := L8 (0) (s 5 + q) (by clear * - hs13031; omega) (by clear * - hs13031; omega)
    have l13033 := L8 (0) (s 5 + q - 1) (by clear * - hs13031; omega) (by clear * - hs13031; omega)
    have A13034 := loc2t (s 6 + q)
    have w13035 := Wc (s 6) (s 6 + q) (by ring)
    have w13036 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j7 j8 p7 p8 g7 g8 hs12962 hs13031 w13035 A13034; rcases A13034 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13037 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13038 := loc2t (s 0 + q)
  have w13039 := Wc (s 0) (s 0 + q) (by ring)
  have w13040 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13041 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j7 j8 k3 k5 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g4 g7 g8 w13039 w13040 A13038; rcases A13038 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13038
  rcases hs13041 with hs13041 | hs13041 | hs13041 | hs13041 | hs13041
  ·
    have l13042 := L0 (0) (s 0 + q) (by clear * - hs13041; omega) (by clear * - hs13041; omega)
    have l13043 := L0 (0) (s 0 + q - 1) (by clear * - hs13041; omega) (by clear * - hs13041; omega)
    have A13044 := loc2t (s 1 + q)
    have w13045 := Wc (s 1) (s 1 + q) (by ring)
    have w13046 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13047 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 k3 k5 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g4 g7 g8 w13040 hs13041 l13043 w13045 w13046 A13044; rcases A13044 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13044
    have l13048 := L8 (0) (s 1 + q) (by clear * - hs13047; omega) (by clear * - hs13047; omega)
    have l13049 := L8 (0) (s 1 + q - 1) (by clear * - hs13047; omega) (by clear * - hs13047; omega)
    have A13050 := loc2t (s 2 + q)
    have w13051 := Wc (s 2) (s 2 + q) (by ring)
    have w13052 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 p0 g1 g2 w13040 hs13041 l13043 hs13047 w13051 A13050; rcases A13050 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13053 := L3 (0) (s 0 + q) (by clear * - hs13041; omega) (by clear * - m3 hs13041; omega)
    have l13054 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs13041; omega) (by clear * - hs13041; omega)
    have A13055 := loc2t (s 3 + q)
    have w13056 := Wc (s 3) (s 3 + q) (by ring)
    have w13057 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13058 : s 3 + q = (s 5 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j7 j8 p1 p2 p3 p7 p8 p0 g1 g2 g7 g8 w13039 w13040 hs13041 l13053 l13054 w13056 w13057 A13055; rcases A13055 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13055
    have l13059 := L5 (0) (s 3 + q) (by clear * - hs13058; omega) (by clear * - m5 hs13058; omega)
    have l13060 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs13058; omega) (by clear * - hs13058; omega)
    have A13061 := loc2t (s 5 + q)
    have w13062 := Wc (s 5) (s 5 + q) (by ring)
    have w13063 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs13064 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p3 p5 g1 g2 w13039 hs13041 l13053 w13056 w13057 hs13058 l13059 l13060 w13062 w13063 A13061; rcases A13061 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13061
    have l13065 := L1 (1) (s 5 + q) (by clear * - hs13064; omega) (by clear * - hs13064; omega)
    have l13066 := L1 (1) (s 5 + q - 1) (by clear * - hs13064; omega) (by clear * - hs13064; omega)
    have A13067 := loc2t (s 6 + q)
    have w13068 := Wc (s 6) (s 6 + q) (by ring)
    have w13069 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m5 m6 m7 m8 hlast j1 j2 j7 j8 p1 p2 p5 p6 p7 p8 p0 g1 g2 g7 g8 w13039 w13040 l13053 l13054 w13056 l13059 w13063 hs13064 l13066 w13068 w13069 A13067; rcases A13067 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13070 := L5 (0) (s 0 + q) (by clear * - hs13041; omega) (by clear * - m5 hs13041; omega)
    have l13071 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs13041; omega) (by clear * - hs13041; omega)
    have A13072 := loc2t (s 5 + q)
    have w13073 := Wc (s 5) (s 5 + q) (by ring)
    have w13074 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs13075 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j7 j8 k3 p1 p2 p3 p4 p7 p8 p0 g1 g2 g4 g7 g8 w13039 w13040 hs13041 l13070 l13071 w13073 A13072; rcases A13072 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13072
    have l13076 := L5 (0) (s 5 + q) (by clear * - hs13075; omega) (by clear * - hs13075; omega)
    have l13077 := L5 (0) (s 5 + q - 1) (by clear * - hs13075; omega) (by clear * - hs13075; omega)
    have A13078 := loc2t (s 1 + q)
    have w13079 := Wc (s 1) (s 1 + q) (by ring)
    have w13080 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13081 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs13041 hs13075; omega
    clear A13078
    have l13082 := L5 (0) (s 1 + q) (by clear * - hs13081; omega) (by clear * - hs13081; omega)
    have l13083 := L5 (0) (s 1 + q - 1) (by clear * - hs13081; omega) (by clear * - hs13081; omega)
    have A13084 := loc2t (s 2 + q)
    have w13085 := Wc (s 2) (s 2 + q) (by ring)
    have w13086 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j2 p1 p2 g1 g2 w13039 hs13041 l13070 hs13075 w13085 A13084; rcases A13084 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13087 := L8 (0) (s 0 + q) (by clear * - hs13041; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast; omega)
    have l13088 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs13041; omega) (by clear * - hs13041; omega)
    have A13089 := loc2t (s 1 + q)
    have w13090 := Wc (s 1) (s 1 + q) (by ring)
    have w13091 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13092 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hs13041; omega
    clear A13089
    have l13093 := L8 (0) (s 1 + q) (by clear * - hs13092; omega) (by clear * - hs13092; omega)
    have l13094 := L8 (0) (s 1 + q - 1) (by clear * - hs13092; omega) (by clear * - hs13092; omega)
    have A13095 := loc2t (s 2 + q)
    have w13096 := Wc (s 2) (s 2 + q) (by ring)
    have w13097 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 g1 g2 w13039 hs13041 l13087 hs13092 w13096 A13095; rcases A13095 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13098 := L8 (0) (s 0 + q) (by clear * - hs13041; omega) (by clear * - hs13041; omega)
    have l13099 := L8 (0) (s 0 + q - 1) (by clear * - hs13041; omega) (by clear * - hs13041; omega)
    have A13100 := loc2t (s 1 + q)
    have w13101 := Wc (s 1) (s 1 + q) (by ring)
    have w13102 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13103 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hs13041; omega
    clear A13100
    have l13104 := L8 (0) (s 1 + q) (by clear * - hs13103; omega) (by clear * - hs13103; omega)
    have l13105 := L8 (0) (s 1 + q - 1) (by clear * - hs13103; omega) (by clear * - hs13103; omega)
    have A13106 := loc2t (s 2 + q)
    have w13107 := Wc (s 2) (s 2 + q) (by ring)
    have w13108 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 g1 g2 w13039 hs13041 l13098 w13107 A13106; rcases A13106 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13109 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13110 := loc2t (s 0 + q)
  have w13111 := Wc (s 0) (s 0 + q) (by ring)
  have w13112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13113 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g6 g8 w13111 w13112 A13110; rcases A13110 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13110
  rcases hs13113 with hs13113 | hs13113 | hs13113
  ·
    have l13114 := L3 (0) (s 0 + q) (by clear * - hs13113; omega) (by clear * - m3 hs13113; omega)
    have l13115 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs13113; omega) (by clear * - hs13113; omega)
    have A13116 := loc2u (s 3 - q)
    have w13117 := Wc (s 3 - q) (s 3) (by ring)
    have w13118 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs13119 : s 3 - q = (s 0 + 0 * K) := by clear * - hs13113; omega
    clear A13116
    have l13120 := L0 (0) (s 3 - q) (by clear * - hs13113; omega) (by clear * - m0 hs13113; omega)
    have l13121 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs13113; omega) (by clear * - hs13113; omega)
    have A13122 := loc2t (s 3 + q)
    have w13123 := Wc (s 3) (s 3 + q) (by ring)
    have w13124 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13125 : s 3 + q = (s 5 + 0 * K) ∨ s 3 + q = (s 7 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j6 p1 p2 p3 p6 p0 g1 g2 g6 w13111 w13112 hs13113 l13114 l13115 w13123 w13124 A13122; rcases A13122 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13122
    rcases hs13125 with hs13125 | hs13125
    ·
      have l13126 := L5 (0) (s 3 + q) (by clear * - hs13125; omega) (by clear * - m5 hs13125; omega)
      have l13127 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs13125; omega) (by clear * - hs13125; omega)
      have A13128 := loc2t (s 5 + q)
      have w13129 := Wc (s 5) (s 5 + q) (by ring)
      have w13130 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs13131 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p3 p5 g1 g2 w13111 hs13113 l13114 w13123 w13124 hs13125 l13126 l13127 w13129 w13130 A13128; rcases A13128 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13128
      have l13132 := L1 (1) (s 5 + q) (by clear * - hs13131; omega) (by clear * - hs13131; omega)
      have l13133 := L1 (1) (s 5 + q - 1) (by clear * - hs13131; omega) (by clear * - hs13131; omega)
      have A13134 := loc2u (s 0 - q)
      have w13135 := Wc (s 0 - q) (s 0) (by ring)
      have w13136 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (clear * - m0 m2 m5 m6 m7 m8 hlast j1 j2 p1 p2 g1 g2 w13111 w13112 l13114 l13115 hs13125 hs13131 w13135 w13136 A13134; rcases A13134 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l13137 := L7 (0) (s 3 + q) (by clear * - hs13125; omega) (by clear * - m7 hs13125; omega)
      have l13138 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs13125; omega) (by clear * - hs13125; omega)
      have A13139 := loc2t (s 7 + q)
      have w13140 := Wc (s 7) (s 7 + q) (by ring)
      have w13141 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs13142 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p3 p7 g1 g2 w13111 hs13113 l13114 w13123 w13124 hs13125 l13137 l13138 w13140 w13141 A13139; rcases A13139 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13139
      have l13143 := L1 (1) (s 7 + q) (by clear * - hs13142; omega) (by clear * - hs13142; omega)
      have l13144 := L1 (1) (s 7 + q - 1) (by clear * - hs13142; omega) (by clear * - hs13142; omega)
      have A13145 := loc2u (s 0 - q)
      have w13146 := Wc (s 0 - q) (s 0) (by ring)
      have w13147 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      have hs13148 : s 0 - q = (s 5 - 1 * K) := by clear * - m0 m2 m3 m4 m5 m7 m8 hlast j1 j2 j4 j8 p1 p2 p3 p4 p8 p0 g1 g2 g4 g8 w13124 hs13125 l13138 w13140 hs13142 l13143 w13146 w13147 A13145; rcases A13145 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13145
      have l13149 := L5 (-1) (s 0 - q) (by clear * - hs13148; omega) (by clear * - m5 hs13148; omega)
      have l13150 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs13148; omega) (by clear * - hs13148; omega)
      have A13151 := loc2t (s 5 + q)
      have w13152 := Wc (s 5) (s 5 + q) (by ring)
      have w13153 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs13154 : s 5 + q = (s 0 + 1 * K) := by clear * - hs13148; omega
      clear A13151
      have l13155 := L0 (1) (s 5 + q) (by clear * - hs13154; omega) (by clear * - m0 hs13148; omega)
      have l13156 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs13148; omega) (by clear * - hs13148; omega)
      have A13157 := loc2u (s 5 - q)
      have w13158 := Wc (s 5 - q) (s 5) (by ring)
      have w13159 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs13160 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j4 p1 p2 p4 p5 g1 g2 g4 w13123 hs13125 l13137 w13140 hs13142 l13143 w13146 l13149 hs13154 w13158 w13159 A13157; rcases A13157 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13157
      have l13161 := L1 (0) (s 5 - q) (by clear * - hs13160; omega) (by clear * - hs13160; omega)
      have l13162 := L1 (0) (s 5 - q - 1) (by clear * - hs13160; omega) (by clear * - hs13160; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j2 p1 p2 p5 g1 g2 w13111 w13112 l13114 l13115 w13123 l13137 w13140 l13143 w13147 l13150 w13159 l13162; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w13111 l13114 w13123 l13137 w13140 l13143; omega
      have e2 : v 2 = 1 := by clear * - j2 p2 p3 p7 g2 w13124 l13138 w13141 l13144; omega
      have e3 : v 3 = -2 := by clear * - j1 j2 j3 p1 p2 p3 p7 g1 g2 w13111 l13114 w13123 w13124 l13137 l13138 w13140 w13141 l13143 l13144; omega
      have e4 : v 4 = 1 := by clear * - j4 p4 p5 g4 w13123 l13137 w13140 l13143 w13159 l13162; omega
      have e5 : v 5 = -1 := by clear * - j5 g5 w13158 w13159 l13161 l13162; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 p7 g6 w13141 l13144 w13158 l13161; omega
      have e7 : v 7 = -1 := by clear * - j7 g7 w13140 w13141 l13143 l13144; omega
      have e8 : v 8 = 1 := by clear * - j8 p5 p8 p0 g8 w13140 l13143 w13147 l13150 w13159 l13162; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T3
  ·
    have l13163 := L5 (0) (s 0 + q) (by clear * - hs13113; omega) (by clear * - m5 hs13113; omega)
    have l13164 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs13113; omega) (by clear * - hs13113; omega)
    have A13165 := loc2u (s 0 - q)
    have w13166 := Wc (s 0 - q) (s 0) (by ring)
    have w13167 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs13168 : s 0 - q = (s 7 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w13111 w13112 hs13113 l13163 l13164 w13166 w13167 A13165; rcases A13165 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13165
    have l13169 := L7 (-1) (s 0 - q) (by clear * - hs13168; omega) (by clear * - m7 hs13168; omega)
    have l13170 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs13168; omega) (by clear * - hs13168; omega)
    have A13171 := loc2t (s 5 + q)
    have w13172 := Wc (s 5) (s 5 + q) (by ring)
    have w13173 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs13174 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w13111 w13112 hs13113 l13163 l13164 hs13168 w13172 A13171; rcases A13171 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13171
    have l13175 := L7 (0) (s 5 + q) (by clear * - hs13174; omega) (by clear * - hs13174; omega)
    have l13176 := L7 (0) (s 5 + q - 1) (by clear * - hs13174; omega) (by clear * - hs13174; omega)
    have A13177 := loc2t (s 2 + q)
    have w13178 := Wc (s 2) (s 2 + q) (by ring)
    have w13179 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs13180 : s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 g1 g2 w13111 hs13113 l13163 w13166 hs13168 l13169 hs13174 w13178 A13177; rcases A13177 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13177
    rcases hs13180 with hs13180 | hs13180
    ·
      have l13181 := L6 (0) (s 2 + q) (by clear * - hs13180; omega) (by clear * - m6 hs13180; omega)
      have l13182 := L5 (0) (s 2 + q - 1) (by clear * - m0 m1 hs13113; omega) (by clear * - hs13180; omega)
      have A13183 := loc2t (s 1 + q)
      have w13184 := Wc (s 1) (s 1 + q) (by ring)
      have w13185 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs13186 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs13113 hs13180; omega
      clear A13183
      have l13187 := L5 (0) (s 1 + q) (by clear * - hs13186; omega) (by clear * - hs13186; omega)
      have l13188 := L5 (0) (s 1 + q - 1) (by clear * - hs13186; omega) (by clear * - hs13186; omega)
      have A13189 := loc2t (s 3 + q)
      have w13190 := Wc (s 3) (s 3 + q) (by ring)
      have w13191 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs13192 : s 3 + q = (s 7 + 0 * K) := by clear * - m0 m2 m3 m4 m6 j1 j2 j4 p1 p2 p3 p4 p5 g1 g2 g4 w13166 hs13168 l13169 w13173 l13176 hs13180 hs13186 w13190 w13191 A13189; rcases A13189 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13189
      have l13193 := L7 (0) (s 3 + q) (by clear * - hs13192; omega) (by clear * - m3 m4 hs13174; omega)
      have l13194 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs13180; omega) (by clear * - hs13192; omega)
      have A13195 := loc2t (s 4 + q)
      have w13196 := Wc (s 4) (s 4 + q) (by ring)
      have w13197 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs13198 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m3 m4 hs13174 hs13192; omega
      clear A13195
      have l13199 := L7 (0) (s 4 + q) (by clear * - hs13198; omega) (by clear * - hs13198; omega)
      have l13200 := L7 (0) (s 4 + q - 1) (by clear * - hs13198; omega) (by clear * - hs13198; omega)
      have A13201 := loc2t (s 6 + q)
      have w13202 := Wc (s 6) (s 6 + q) (by ring)
      have w13203 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs13204 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 8 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m6 j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 p6 p0 g1 g2 g4 w13111 l13163 w13166 hs13168 l13169 w13173 hs13174 l13176 hs13186 w13203 A13201; rcases A13201 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13201
      rcases hs13204 with hs13204 | hs13204
      ·
        have l13205 := L7 (0) (s 6 + q) (by clear * - hs13204; omega) (by clear * - hs13204; omega)
        have l13206 := L7 (0) (s 6 + q - 1) (by clear * - hs13204; omega) (by clear * - hs13204; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 g1 g2 g4 w13112 l13164 w13166 l13169 w13173 l13176; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w13111 l13163 w13179 l13182; omega
        have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 g1 g2 w13166 l13169 w13178 l13181 w13202 l13205; omega
        have e3 : v 3 = -2 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 g1 g2 g4 w13112 l13164 w13166 l13169 w13173 l13176; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 p5 g4 w13173 l13176 w13190 l13193; omega
        have e5 : v 5 = -1 := by clear * - j5 g5 w13172 w13173 l13175 l13176; omega
        have e6 : v 6 = 1 := by clear * - j6 p6 g6 w13172 l13175 w13202 l13205; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 g7 w13202 l13205; omega
        have e8 : v 8 = 1 := by clear * - j8 p5 p8 p0 g8 w13112 l13164 w13173 l13176; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T3
      ·
        have l13207 := L8 (0) (s 6 + q) (by clear * - hs13204; omega) (by clear * - m6 hs13168; omega)
        have l13208 := L7 (0) (s 6 + q - 1) (by clear * - m4 hs13186 hs13198; omega) (by clear * - hs13204; omega)
        have A13209 := loc2t (s 7 + q)
        have w13210 := Wc (s 7) (s 7 + q) (by ring)
        have w13211 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs13212 : s 7 + q = (s 0 + 1 * K) := by clear * - hs13168; omega
        clear A13209
        have l13213 := L0 (1) (s 7 + q) (by clear * - hs13212; omega) (by clear * - m0 hs13212; omega)
        have l13214 := L8 (0) (s 7 + q - 1) (by clear * - m8 hlast hs13168; omega) (by clear * - hs13212; omega)
        have A13215 := loc2u (s 1 - q)
        have w13216 := Wc (s 1 - q) (s 1) (by ring)
        have w13217 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs13218 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 hs13168 hs13180 hs13204; omega
        clear A13215
        have l13219 := L7 (-1) (s 1 - q) (by clear * - hs13218; omega) (by clear * - hs13218; omega)
        have l13220 := L7 (-1) (s 1 - q - 1) (by clear * - hs13218; omega) (by clear * - hs13218; omega)
        have A13221 := loc2u (s 2 - q)
        have w13222 := Wc (s 2 - q) (s 2) (by ring)
        have w13223 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
        exfalso; (clear * - m0 m1 m3 m4 m6 j1 j2 p1 p2 g1 g2 hs13113 w13166 hs13168 l13169 hs13180 hs13192 hs13204 w13222 A13221; rcases A13221 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l13224 := L6 (0) (s 2 + q) (by clear * - hs13180; omega) (by clear * - hs13180; omega)
      have l13225 := L6 (0) (s 2 + q - 1) (by clear * - hs13180; omega) (by clear * - hs13180; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 g1 g2 g4 w13112 l13164 w13166 l13169 w13173 l13176; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 g1 g2 g4 w13112 l13164 w13166 l13169 w13173 l13176; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w13178 w13179 l13224 l13225; omega
      have e3 : v 3 = -2 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 g1 g2 g4 w13112 l13164 w13166 l13169 w13173 l13176; omega
      have e4 : v 4 = 1 := by clear * - j0 j2 j3 j4 k3 p3 p4 p5 g2 g4 w13166 w13167 l13169 l13170 w13173 l13176 w13179 l13225; omega
      have e5 : v 5 = -1 := by clear * - j5 g5 w13172 w13173 l13175 l13176; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j3 j4 j6 k3 p3 p4 p5 p6 g2 g4 g6 w13112 l13164 w13166 l13169 w13172 w13173 l13175 l13176 w13179 l13225; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 j3 j4 j7 k3 p3 p4 p5 p7 g2 g4 g7 w13112 l13164 w13166 l13169 w13173 l13176 w13179 l13225; omega
      have e8 : v 8 = 1 := by clear * - j8 p5 p8 p0 g8 w13112 l13164 w13173 l13176; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T3
  ·
    have l13226 := L7 (0) (s 0 + q) (by clear * - hs13113; omega) (by clear * - m7 hs13113; omega)
    have l13227 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs13113; omega) (by clear * - hs13113; omega)
    have A13228 := loc2t (s 3 + q)
    have w13229 := Wc (s 3) (s 3 + q) (by ring)
    have w13230 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13231 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 w13111 hs13113 l13226 w13230 A13228; rcases A13228 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13228
    have l13232 := L8 (0) (s 3 + q) (by clear * - hs13231; omega) (by clear * - hs13231; omega)
    have l13233 := L8 (0) (s 3 + q - 1) (by clear * - hs13231; omega) (by clear * - hs13231; omega)
    have A13234 := loc2t (s 4 + q)
    have w13235 := Wc (s 4) (s 4 + q) (by ring)
    have w13236 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs13237 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 m5 m6 hs13113 hs13231; omega
    clear A13234
    have l13238 := L8 (0) (s 4 + q) (by clear * - hs13237; omega) (by clear * - hs13237; omega)
    have l13239 := L8 (0) (s 4 + q - 1) (by clear * - hs13237; omega) (by clear * - hs13237; omega)
    have A13240 := loc2t (s 5 + q)
    have w13241 := Wc (s 5) (s 5 + q) (by ring)
    have w13242 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs13243 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 m5 m6 hs13113 hs13231; omega
    clear A13240
    have l13244 := L8 (0) (s 5 + q) (by clear * - hs13243; omega) (by clear * - hs13243; omega)
    have l13245 := L8 (0) (s 5 + q - 1) (by clear * - hs13243; omega) (by clear * - hs13243; omega)
    have A13246 := loc2t (s 6 + q)
    have w13247 := Wc (s 6) (s 6 + q) (by ring)
    have w13248 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs13249 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 m5 m6 hs13113 hs13231; omega
    clear A13246
    have l13250 := L8 (0) (s 6 + q) (by clear * - hs13249; omega) (by clear * - hs13249; omega)
    have l13251 := L8 (0) (s 6 + q - 1) (by clear * - hs13249; omega) (by clear * - hs13249; omega)
    have A13252 := loc2t (s 7 + q)
    have w13253 := Wc (s 7) (s 7 + q) (by ring)
    have w13254 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 p3 g1 g2 w13111 hs13113 l13226 w13230 hs13231 l13233 w13253 A13252; rcases A13252 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13255 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13256 := loc2t (s 0 + q)
  have w13257 := Wc (s 0) (s 0 + q) (by ring)
  have w13258 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13259 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g6 g7 w13257 w13258 A13256; rcases A13256 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13256
  rcases hs13259 with hs13259 | hs13259
  ·
    have l13260 := L3 (0) (s 0 + q) (by clear * - hs13259; omega) (by clear * - m3 hs13259; omega)
    have l13261 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs13259; omega) (by clear * - hs13259; omega)
    have A13262 := loc2t (s 3 + q)
    have w13263 := Wc (s 3) (s 3 + q) (by ring)
    have w13264 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13265 : s 3 + q = (s 5 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j6 j7 p1 p2 p3 p6 p7 p0 g1 g2 g6 g7 w13257 w13258 hs13259 l13260 l13261 w13263 w13264 A13262; rcases A13262 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13262
    have l13266 := L5 (0) (s 3 + q) (by clear * - hs13265; omega) (by clear * - m5 hs13265; omega)
    have l13267 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs13265; omega) (by clear * - hs13265; omega)
    have A13268 := loc2t (s 5 + q)
    have w13269 := Wc (s 5) (s 5 + q) (by ring)
    have w13270 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs13271 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p3 p5 g1 g2 w13257 hs13259 l13260 w13263 w13264 hs13265 l13266 l13267 w13269 w13270 A13268; rcases A13268 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13268
    have l13272 := L1 (1) (s 5 + q) (by clear * - hs13271; omega) (by clear * - hs13271; omega)
    have l13273 := L1 (1) (s 5 + q - 1) (by clear * - hs13271; omega) (by clear * - hs13271; omega)
    have A13274 := loc2t (s 8 + q)
    have w13275 := Wc (s 8) (s 8 + q) (by ring)
    have w13276 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs13277 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - hq1 m0 m2 m3 m5 m6 m7 m8 hlast j1 j2 j8 p1 p2 p0 g1 g2 g8 w13257 w13258 hs13259 l13260 l13261 hs13271 w13276 A13274; rcases A13274 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13274
    have l13278 := L2 (1) (s 8 + q) (by clear * - hs13277; omega) (by clear * - hs13277; omega)
    have l13279 := L2 (1) (s 8 + q - 1) (by clear * - hs13277; omega) (by clear * - hs13277; omega)
    have A13280 := loc2u (s 0 - q)
    have w13281 := Wc (s 0 - q) (s 0) (by ring)
    have w13282 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 m0 m5 m6 j1 j2 j4 p1 p2 p4 g1 g2 g4 w13258 hs13259 l13261 hs13271 hs13277 w13281 w13282 A13280; rcases A13280 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13283 := L5 (0) (s 0 + q) (by clear * - hs13259; omega) (by clear * - m5 hs13259; omega)
    have l13284 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs13259; omega) (by clear * - hs13259; omega)
    have A13285 := loc2t (s 5 + q)
    have w13286 := Wc (s 5) (s 5 + q) (by ring)
    have w13287 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs13288 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j6 j8 k3 p1 p2 p3 p4 p6 p8 p0 g1 g2 g4 g6 g8 w13257 w13258 hs13259 l13283 l13284 w13286 A13285; rcases A13285 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13285
    have l13289 := L5 (0) (s 5 + q) (by clear * - hs13288; omega) (by clear * - hs13288; omega)
    have l13290 := L5 (0) (s 5 + q - 1) (by clear * - hs13288; omega) (by clear * - hs13288; omega)
    have A13291 := loc2t (s 1 + q)
    have w13292 := Wc (s 1) (s 1 + q) (by ring)
    have w13293 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13294 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs13259 hs13288; omega
    clear A13291
    have l13295 := L5 (0) (s 1 + q) (by clear * - hs13294; omega) (by clear * - hs13294; omega)
    have l13296 := L5 (0) (s 1 + q - 1) (by clear * - hs13294; omega) (by clear * - hs13294; omega)
    have A13297 := loc2t (s 2 + q)
    have w13298 := Wc (s 2) (s 2 + q) (by ring)
    have w13299 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j2 p1 p2 g1 g2 w13257 hs13259 l13283 hs13288 w13298 A13297; rcases A13297 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13300 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13301 := loc2t (s 0 + q)
  have w13302 := Wc (s 0) (s 0 + q) (by ring)
  have w13303 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13304 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g6 g7 g8 w13302 w13303 A13301; rcases A13301 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13301
  rcases hs13304 with hs13304 | hs13304
  ·
    have l13305 := L3 (0) (s 0 + q) (by clear * - hs13304; omega) (by clear * - m3 hs13304; omega)
    have l13306 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs13304; omega) (by clear * - hs13304; omega)
    have A13307 := loc2t (s 3 + q)
    have w13308 := Wc (s 3) (s 3 + q) (by ring)
    have w13309 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13310 : s 3 + q = (s 5 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j6 j7 p1 p2 p3 p6 p7 p0 g1 g2 g6 g7 w13302 w13303 hs13304 l13305 l13306 w13308 w13309 A13307; rcases A13307 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13307
    have l13311 := L5 (0) (s 3 + q) (by clear * - hs13310; omega) (by clear * - m5 hs13310; omega)
    have l13312 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs13310; omega) (by clear * - hs13310; omega)
    have A13313 := loc2t (s 5 + q)
    have w13314 := Wc (s 5) (s 5 + q) (by ring)
    have w13315 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hA m5 m6 m7 m8 hlast j1 j6 j7 j8 p1 p3 p5 p6 p7 p8 p0 g1 g6 g7 g8 w13303 hs13304 l13306 w13309 hs13310 l13312 w13314 w13315 A13313; rcases A13313 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13316 := L5 (0) (s 0 + q) (by clear * - hs13304; omega) (by clear * - m5 hs13304; omega)
    have l13317 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs13304; omega) (by clear * - hs13304; omega)
    have A13318 := loc2t (s 5 + q)
    have w13319 := Wc (s 5) (s 5 + q) (by ring)
    have w13320 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 j6 j7 j8 p5 p6 p7 p8 p0 g6 g7 g8 w13303 hs13304 l13317 w13319 w13320 A13318; rcases A13318 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13321 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13322 := loc2t (s 0 + q)
  have w13323 := Wc (s 0) (s 0 + q) (by ring)
  have w13324 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13325 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j7 j8 k3 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g4 g5 g7 g8 w13323 w13324 A13322; rcases A13322 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13322
  rcases hs13325 with hs13325 | hs13325 | hs13325 | hs13325
  ·
    have l13326 := L0 (0) (s 0 + q) (by clear * - hs13325; omega) (by clear * - hs13325; omega)
    have l13327 := L0 (0) (s 0 + q - 1) (by clear * - hs13325; omega) (by clear * - hs13325; omega)
    have A13328 := loc2t (s 1 + q)
    have w13329 := Wc (s 1) (s 1 + q) (by ring)
    have w13330 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13331 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g4 g5 w13324 hs13325 l13327 w13329 w13330 A13328; rcases A13328 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13328
    have l13332 := L8 (0) (s 1 + q) (by clear * - hs13331; omega) (by clear * - hs13331; omega)
    have l13333 := L8 (0) (s 1 + q - 1) (by clear * - hs13331; omega) (by clear * - hs13331; omega)
    have A13334 := loc2t (s 2 + q)
    have w13335 := Wc (s 2) (s 2 + q) (by ring)
    have w13336 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 p0 g1 g2 w13324 hs13325 l13327 hs13331 w13335 A13334; rcases A13334 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13337 := L3 (0) (s 0 + q) (by clear * - hs13325; omega) (by clear * - m3 hs13325; omega)
    have l13338 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs13325; omega) (by clear * - hs13325; omega)
    have A13339 := loc2t (s 3 + q)
    have w13340 := Wc (s 3) (s 3 + q) (by ring)
    have w13341 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j5 j7 j8 p1 p2 p3 p5 p7 p8 p0 g1 g2 g5 g7 g8 w13323 w13324 hs13325 l13337 l13338 w13340 w13341 A13339; rcases A13339 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13342 := L8 (0) (s 0 + q) (by clear * - hs13325; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast; omega)
    have l13343 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs13325; omega) (by clear * - hs13325; omega)
    have A13344 := loc2t (s 1 + q)
    have w13345 := Wc (s 1) (s 1 + q) (by ring)
    have w13346 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13347 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hs13325; omega
    clear A13344
    have l13348 := L8 (0) (s 1 + q) (by clear * - hs13347; omega) (by clear * - hs13347; omega)
    have l13349 := L8 (0) (s 1 + q - 1) (by clear * - hs13347; omega) (by clear * - hs13347; omega)
    have A13350 := loc2t (s 2 + q)
    have w13351 := Wc (s 2) (s 2 + q) (by ring)
    have w13352 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 g1 g2 w13323 hs13325 l13342 hs13347 w13351 A13350; rcases A13350 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13353 := L8 (0) (s 0 + q) (by clear * - hs13325; omega) (by clear * - hs13325; omega)
    have l13354 := L8 (0) (s 0 + q - 1) (by clear * - hs13325; omega) (by clear * - hs13325; omega)
    have A13355 := loc2t (s 1 + q)
    have w13356 := Wc (s 1) (s 1 + q) (by ring)
    have w13357 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13358 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hs13325; omega
    clear A13355
    have l13359 := L8 (0) (s 1 + q) (by clear * - hs13358; omega) (by clear * - hs13358; omega)
    have l13360 := L8 (0) (s 1 + q - 1) (by clear * - hs13358; omega) (by clear * - hs13358; omega)
    have A13361 := loc2t (s 2 + q)
    have w13362 := Wc (s 2) (s 2 + q) (by ring)
    have w13363 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 g1 g2 w13323 hs13325 l13353 w13362 A13361; rcases A13361 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13364 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13365 := loc2t (s 0 + q)
  have w13366 := Wc (s 0) (s 0 + q) (by ring)
  have w13367 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13368 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g5 g8 w13366 w13367 A13365; rcases A13365 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13365
  rcases hs13368 with hs13368 | hs13368 | hs13368
  ·
    have l13369 := L3 (0) (s 0 + q) (by clear * - hs13368; omega) (by clear * - m3 hs13368; omega)
    have l13370 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs13368; omega) (by clear * - hs13368; omega)
    have A13371 := loc2u (s 3 - q)
    have w13372 := Wc (s 3 - q) (s 3) (by ring)
    have w13373 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs13374 : s 3 - q = (s 0 + 0 * K) := by clear * - hs13368; omega
    clear A13371
    have l13375 := L0 (0) (s 3 - q) (by clear * - hs13368; omega) (by clear * - m0 hs13368; omega)
    have l13376 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs13368; omega) (by clear * - hs13368; omega)
    have A13377 := loc2t (s 3 + q)
    have w13378 := Wc (s 3) (s 3 + q) (by ring)
    have w13379 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13380 : s 3 + q = (s 6 + 0 * K) ∨ s 3 + q = (s 7 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j5 p1 p2 p3 p5 p0 g1 g2 g5 w13366 w13367 hs13368 l13369 l13370 w13378 w13379 A13377; rcases A13377 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13377
    rcases hs13380 with hs13380 | hs13380
    ·
      have l13381 := L6 (0) (s 3 + q) (by clear * - hs13380; omega) (by clear * - m6 hs13380; omega)
      have l13382 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs13380; omega) (by clear * - hs13380; omega)
      have A13383 := loc2t (s 6 + q)
      have w13384 := Wc (s 6) (s 6 + q) (by ring)
      have w13385 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (clear * - hA m1 m2 m6 m7 m8 hlast j4 j5 p3 p4 p5 p6 g4 g5 w13366 hs13368 l13369 w13378 w13379 hs13380 l13381 l13382 w13384 w13385 A13383; rcases A13383 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l13386 := L7 (0) (s 3 + q) (by clear * - hs13380; omega) (by clear * - m7 hs13380; omega)
      have l13387 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs13380; omega) (by clear * - hs13380; omega)
      have A13388 := loc2t (s 7 + q)
      have w13389 := Wc (s 7) (s 7 + q) (by ring)
      have w13390 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs13391 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p3 p7 g1 g2 w13366 hs13368 l13369 w13378 w13379 hs13380 l13386 l13387 w13389 w13390 A13388; rcases A13388 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13388
      have l13392 := L1 (1) (s 7 + q) (by clear * - hs13391; omega) (by clear * - hs13391; omega)
      have l13393 := L1 (1) (s 7 + q - 1) (by clear * - hs13391; omega) (by clear * - hs13391; omega)
      have A13394 := loc2t (s 6 + q)
      have w13395 := Wc (s 6) (s 6 + q) (by ring)
      have w13396 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs13397 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - m0 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j6 p1 p2 p3 g1 g2 g6 w13366 l13369 w13378 w13379 hs13380 l13386 l13387 hs13391 w13395 w13396 A13394; rcases A13394 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13394
      have l13398 := L8 (0) (s 6 + q) (by clear * - hs13397; omega) (by clear * - hs13397; omega)
      have l13399 := L8 (0) (s 6 + q - 1) (by clear * - hs13397; omega) (by clear * - hs13397; omega)
      have A13400 := loc2t (s 2 + q)
      have w13401 := Wc (s 2) (s 2 + q) (by ring)
      have w13402 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs13403 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m2 hs13368 hs13380 hs13391 hs13397; omega
      clear A13400
      have l13404 := L6 (0) (s 2 + q) (by clear * - hs13403; omega) (by clear * - hs13403; omega)
      have l13405 := L6 (0) (s 2 + q - 1) (by clear * - hs13403; omega) (by clear * - hs13403; omega)
      have A13406 := loc2u (s 0 - q)
      have w13407 := Wc (s 0 - q) (s 0) (by ring)
      have w13408 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (clear * - m0 m3 m4 m5 m7 j1 j2 p1 p2 p0 g1 g2 w13367 hs13368 l13370 hs13391 w13395 hs13397 l13398 w13407 A13406; rcases A13406 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13409 := L6 (0) (s 0 + q) (by clear * - hs13368; omega) (by clear * - m6 hs13368; omega)
    have l13410 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs13368; omega) (by clear * - hs13368; omega)
    have A13411 := loc2t (s 2 + q)
    have w13412 := Wc (s 2) (s 2 + q) (by ring)
    have w13413 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs13414 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j2 j7 p1 p2 p7 g1 g2 g7 w13366 hs13368 l13409 w13412 w13413 A13411; rcases A13411 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13411
    have l13415 := L8 (0) (s 2 + q) (by clear * - hs13414; omega) (by clear * - hs13414; omega)
    have l13416 := L8 (0) (s 2 + q - 1) (by clear * - hs13414; omega) (by clear * - hs13414; omega)
    have A13417 := loc2t (s 3 + q)
    have w13418 := Wc (s 3) (s 3 + q) (by ring)
    have w13419 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j4 j5 j6 k6 p4 p5 p6 p0 g4 g5 w13366 hs13368 l13409 hs13414 w13418 A13417; rcases A13417 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13420 := L7 (0) (s 0 + q) (by clear * - hs13368; omega) (by clear * - m7 hs13368; omega)
    have l13421 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs13368; omega) (by clear * - hs13368; omega)
    have A13422 := loc2t (s 3 + q)
    have w13423 := Wc (s 3) (s 3 + q) (by ring)
    have w13424 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13425 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 w13366 hs13368 l13420 w13424 A13422; rcases A13422 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13422
    have l13426 := L8 (0) (s 3 + q) (by clear * - hs13425; omega) (by clear * - hs13425; omega)
    have l13427 := L8 (0) (s 3 + q - 1) (by clear * - hs13425; omega) (by clear * - hs13425; omega)
    have A13428 := loc2t (s 4 + q)
    have w13429 := Wc (s 4) (s 4 + q) (by ring)
    have w13430 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs13431 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 m5 m6 hs13368 hs13425; omega
    clear A13428
    have l13432 := L8 (0) (s 4 + q) (by clear * - hs13431; omega) (by clear * - hs13431; omega)
    have l13433 := L8 (0) (s 4 + q - 1) (by clear * - hs13431; omega) (by clear * - hs13431; omega)
    have A13434 := loc2t (s 5 + q)
    have w13435 := Wc (s 5) (s 5 + q) (by ring)
    have w13436 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j4 j5 p4 p5 g4 g5 hs13368 w13423 hs13425 l13426 w13435 A13434; rcases A13434 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13437 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13438 := loc2t (s 0 + q)
  have w13439 := Wc (s 0) (s 0 + q) (by ring)
  have w13440 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13441 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g5 g7 w13439 w13440 A13438; rcases A13438 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13438
  rcases hs13441 with hs13441 | hs13441
  ·
    have l13442 := L3 (0) (s 0 + q) (by clear * - hs13441; omega) (by clear * - m3 hs13441; omega)
    have l13443 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs13441; omega) (by clear * - hs13441; omega)
    have A13444 := loc2t (s 3 + q)
    have w13445 := Wc (s 3) (s 3 + q) (by ring)
    have w13446 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13447 : s 3 + q = (s 6 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j5 j7 p1 p2 p3 p5 p7 p0 g1 g2 g5 g7 w13439 w13440 hs13441 l13442 l13443 w13445 w13446 A13444; rcases A13444 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13444
    have l13448 := L6 (0) (s 3 + q) (by clear * - hs13447; omega) (by clear * - m6 hs13447; omega)
    have l13449 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs13447; omega) (by clear * - hs13447; omega)
    have A13450 := loc2t (s 6 + q)
    have w13451 := Wc (s 6) (s 6 + q) (by ring)
    have w13452 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m6 m7 m8 hlast j2 j4 j5 p2 p4 p5 p6 g2 g4 g5 w13439 hs13441 l13442 w13445 hs13447 l13448 w13451 w13452 A13450; rcases A13450 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13453 := L6 (0) (s 0 + q) (by clear * - hs13441; omega) (by clear * - m6 hs13441; omega)
    have l13454 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs13441; omega) (by clear * - hs13441; omega)
    have A13455 := loc2t (s 3 + q)
    have w13456 := Wc (s 3) (s 3 + q) (by ring)
    have w13457 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 j4 j5 j8 p1 p2 p3 p4 p5 p8 p0 g1 g2 g4 g5 g8 w13439 w13440 hs13441 l13453 l13454 w13456 w13457 A13455; rcases A13455 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13458 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13459 := loc2t (s 0 + q)
  have w13460 := Wc (s 0) (s 0 + q) (by ring)
  have w13461 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13462 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g5 g7 g8 w13460 w13461 A13459; rcases A13459 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13459
  rcases hs13462 with hs13462 | hs13462
  ·
    have l13463 := L3 (0) (s 0 + q) (by clear * - hs13462; omega) (by clear * - m3 hs13462; omega)
    have l13464 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs13462; omega) (by clear * - hs13462; omega)
    have A13465 := loc2t (s 3 + q)
    have w13466 := Wc (s 3) (s 3 + q) (by ring)
    have w13467 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13468 : s 3 + q = (s 6 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j5 j7 p1 p2 p3 p5 p7 p0 g1 g2 g5 g7 w13460 w13461 hs13462 l13463 l13464 w13466 w13467 A13465; rcases A13465 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13465
    have l13469 := L6 (0) (s 3 + q) (by clear * - hs13468; omega) (by clear * - m6 hs13468; omega)
    have l13470 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs13468; omega) (by clear * - hs13468; omega)
    have A13471 := loc2t (s 6 + q)
    have w13472 := Wc (s 6) (s 6 + q) (by ring)
    have w13473 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m6 m7 m8 hlast j0 j3 j4 j5 j7 j8 k3 p3 p4 p5 p6 p7 p8 p0 g4 g5 g7 g8 w13461 hs13462 l13464 w13466 hs13468 l13469 w13472 w13473 A13471; rcases A13471 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13474 := L6 (0) (s 0 + q) (by clear * - hs13462; omega) (by clear * - m6 hs13462; omega)
    have l13475 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs13462; omega) (by clear * - hs13462; omega)
    have A13476 := loc2t (s 3 + q)
    have w13477 := Wc (s 3) (s 3 + q) (by ring)
    have w13478 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13479 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 j4 j5 p1 p2 p3 p4 p5 p0 g1 g2 g4 g5 w13460 w13461 hs13462 l13474 l13475 w13477 w13478 A13476; rcases A13476 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13476
    have l13480 := L7 (0) (s 3 + q) (by clear * - hs13479; omega) (by clear * - hs13479; omega)
    have l13481 := L7 (0) (s 3 + q - 1) (by clear * - hs13479; omega) (by clear * - hs13479; omega)
    have A13482 := loc2t (s 6 + q)
    have w13483 := Wc (s 6) (s 6 + q) (by ring)
    have w13484 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 j4 j5 p1 p2 p3 p4 p5 p0 g1 g2 g4 g5 w13460 w13461 hs13462 l13474 l13475 w13477 w13478 hs13479 l13480 l13481 w13483 A13482; rcases A13482 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13485 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13486 := loc2t (s 0 + q)
  have w13487 := Wc (s 0) (s 0 + q) (by ring)
  have w13488 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13489 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g5 g6 g8 w13487 w13488 A13486; rcases A13486 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13486
  have l13490 := L3 (0) (s 0 + q) (by clear * - hs13489; omega) (by clear * - m3 hs13489; omega)
  have l13491 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs13489; omega) (by clear * - hs13489; omega)
  have A13492 := loc2t (s 3 + q)
  have w13493 := Wc (s 3) (s 3 + q) (by ring)
  have w13494 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j5 j6 j8 p1 p2 p3 p5 p6 p8 p0 g1 g2 g5 g6 g8 w13487 w13488 hs13489 l13490 l13491 w13493 w13494 A13492; rcases A13492 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13495 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13496 := loc2t (s 0 + q)
  have w13497 := Wc (s 0) (s 0 + q) (by ring)
  have w13498 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13499 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g5 g6 g8 w13497 w13498 A13496; rcases A13496 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13496
  rcases hs13499 with hs13499 | hs13499
  ·
    have l13500 := L3 (0) (s 0 + q) (by clear * - hs13499; omega) (by clear * - m3 hs13499; omega)
    have l13501 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs13499; omega) (by clear * - hs13499; omega)
    have A13502 := loc2t (s 3 + q)
    have w13503 := Wc (s 3) (s 3 + q) (by ring)
    have w13504 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13505 : s 3 + q = (s 7 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j5 j6 p1 p2 p3 p5 p6 p0 g1 g2 g5 g6 w13497 w13498 hs13499 l13500 l13501 w13503 w13504 A13502; rcases A13502 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13502
    have l13506 := L7 (0) (s 3 + q) (by clear * - hs13505; omega) (by clear * - m7 hs13505; omega)
    have l13507 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs13505; omega) (by clear * - hs13505; omega)
    have A13508 := loc2t (s 7 + q)
    have w13509 := Wc (s 7) (s 7 + q) (by ring)
    have w13510 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m7 m8 hlast j0 j3 j4 j5 j6 k3 p3 p4 p5 p6 p7 g4 g5 g6 w13498 hs13499 l13501 w13503 w13504 hs13505 l13506 l13507 w13509 w13510 A13508; rcases A13508 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13511 := L7 (0) (s 0 + q) (by clear * - hs13499; omega) (by clear * - m7 hs13499; omega)
    have l13512 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs13499; omega) (by clear * - hs13499; omega)
    have A13513 := loc2t (s 3 + q)
    have w13514 := Wc (s 3) (s 3 + q) (by ring)
    have w13515 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 j4 j5 j6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g4 g5 g6 w13497 w13498 hs13499 l13511 l13512 w13514 w13515 A13513; rcases A13513 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
