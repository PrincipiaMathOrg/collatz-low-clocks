import Collatz.Community.Ledger.J10CycleWordsLoc3

/-!
# `J = 10` cycle words: generated case analysis, part 16

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-+---++-, -+-+---+++, -+-+--+---, -+-+--+--+, -+-+--+-+- of the labels `(v 0, …, v 9)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J10CycleWords

set_option maxHeartbeats 4000000

theorem sub2006726 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2006668 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    (hs2006692 : s 6 + q = (s 0 + 1 * K))
    (hs2006704 : s 0 - q = (s 6 - 1 * K))
    (hs2006711 : s 3 + q = (s 8 + 0 * K))
    (hs2006723 : s 8 - q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2006666 := Wc (s 7) (s 7 + q) (by ring)
  have w2006667 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2006686 := L0 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have l2006687 := L0 (1) (s 7 + q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have w2006690 := Wc (s 6) (s 6 + q) (by ring)
  have w2006691 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l2006698 := L0 (1) (s 6 + q) (by clear * - hs2006692; omega) (by clear * - m6 hs2006668; omega)
  have l2006699 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs2006692; omega) (by clear * - hs2006692; omega)
  have w2006702 := Wc (s 0 - q) (s 0) (by ring)
  have w2006703 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l2006705 := L6 (-1) (s 0 - q) (by clear * - hs2006704; omega) (by clear * - hs2006668; omega)
  have l2006706 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2006692; omega) (by clear * - hs2006692; omega)
  have w2006709 := Wc (s 3) (s 3 + q) (by ring)
  have w2006710 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l2006717 := L8 (0) (s 3 + q) (by clear * - hs2006711; omega) (by clear * - m8 hs2006711; omega)
  have l2006718 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs2006711; omega) (by clear * - hs2006711; omega)
  have w2006721 := Wc (s 8 - q) (s 8) (by ring)
  have w2006722 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l2006724 := L3 (0) (s 8 - q) (by clear * - hs2006711; omega) (by clear * - m3 hs2006711; omega)
  have l2006725 := L2 (0) (s 8 - q - 1) (by clear * - m2 hs2006711; omega) (by clear * - hs2006711; omega)
  have A2006727 := loc2t (s 4 + q)
  have w2006728 := Wc (s 4) (s 4 + q) (by ring)
  have w2006729 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs2006730 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) ∨ s 4 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006727 (by clear * - m3 hs2006711; omega) (by clear * - m4 m5 hs2006692; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p5 p6 g4 g5 w2006691 l2006699 w2006729 hR; omega)
  clear A2006727
  rcases hs2006730 with hs2006730 | hs2006730
  ·
    have l2006731 := L8 (0) (s 4 + q) (by clear * - hs2006730; omega) (by clear * - hs2006730; omega)
    have l2006732 := L8 (0) (s 4 + q - 1) (by clear * - hs2006730; omega) (by clear * - hs2006730; omega)
    have A2006733 := loc2t (s 5 + q)
    have w2006734 := Wc (s 5) (s 5 + q) (by ring)
    have w2006735 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2006736 : s 5 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006733 (by clear * - m4 hs2006730; omega) (by clear * - m5 hs2006692; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w2006709 l2006717 w2006734 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A2006733
    rcases hs2006736 with hs2006736 | hs2006736
    ·
      have l2006737 := L9 (0) (s 5 + q) (by clear * - hs2006736; omega) (by clear * - m5 hs2006692; omega)
      have l2006738 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs2006730; omega) (by clear * - hs2006736; omega)
      have A2006739 := loc2u (s 9 - q)
      have w2006740 := Wc (s 9 - q) (s 9) (by ring)
      have w2006741 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
      have hs2006742 : s 9 - q = (s 5 + 0 * K) := by clear * - hs2006736; omega
      clear A2006739
      have l2006743 := L5 (0) (s 9 - q) (by clear * - hs2006736; omega) (by clear * - m9 hlast hs2006704; omega)
      have l2006744 := L4 (0) (s 9 - q - 1) (by clear * - hs2006730; omega) (by clear * - hs2006736; omega)
      have A2006745 := loc2u (s 3 - q)
      have w2006746 := Wc (s 3 - q) (s 3) (by ring)
      have w2006747 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs2006748 : ((s 8 - 1 * K) < s 3 - q ∧ s 3 - q < (s 9 - 1 * K)) ∨ ((s 1 + 0 * K) < s 3 - q ∧ s 3 - q < (s 2 + 0 * K)) := by have hR := rU_18_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006745 (by clear * - hq1 hs2006711; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006691 l2006699 w2006746 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006691 l2006699 w2006746 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w2006746 w2006747 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p6 p0 g1 g3 g4 g5 w2006691 l2006699 w2006746 hR; omega); (next => clear * - j0 j2 j4 j5 k2 p2 p3 p4 p5 p6 p0 g4 g5 w2006691 l2006699 w2006746 w2006747 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w2006746 hR; omega); (next => clear * - j3 p3 g3 w2006746 hR; omega)
      clear A2006745
      rcases hs2006748 with hs2006748 | hs2006748
      ·
        have l2006749 := L8 (-1) (s 3 - q) (by clear * - hs2006748; omega) (by clear * - hs2006748; omega)
        have l2006750 := L8 (-1) (s 3 - q - 1) (by clear * - hs2006748; omega) (by clear * - hs2006748; omega)
        have A2006751 := loc2t (s 1 + q)
        have w2006752 := Wc (s 1) (s 1 + q) (by ring)
        have w2006753 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        exfalso; (have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006751 (by clear * - m9 hlast hs2006668 hs2006748; omega) (by clear * - m1 m2 hs2006711; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p6 p0 g1 g3 g4 g5 w2006691 l2006699 w2006753 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2006752 w2006753 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w2006691 l2006699 w2006753 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w2006691 l2006699 w2006753 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2006709 l2006717 w2006747 l2006750 w2006752 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p7 p0 g0 g2 g4 g5 w2006667 l2006687 w2006691 l2006699 w2006709 l2006717 w2006747 l2006750 w2006752 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p7 p0 g0 g2 g4 g5 w2006667 l2006687 w2006691 l2006699 w2006709 l2006717 w2006747 l2006750 w2006752 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p0 g0 g2 g4 g5 w2006666 l2006686 w2006691 l2006699 w2006709 l2006717 w2006747 l2006750 w2006752 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p0 g0 g2 g4 g5 w2006666 l2006686 w2006691 l2006699 w2006709 l2006717 w2006747 l2006750 w2006752 hR; omega))
      ·
        have l2006754 := L1 (0) (s 3 - q) (by clear * - hs2006748; omega) (by clear * - hs2006748; omega)
        have l2006755 := L1 (0) (s 3 - q - 1) (by clear * - hs2006748; omega) (by clear * - hs2006748; omega)
        have A2006756 := loc2t (s 0 + q)
        have w2006757 := Wc (s 0) (s 0 + q) (by ring)
        have w2006758 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
        exfalso; (have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006756 (by clear * - hA m3 m4 m5 m6 m7 m8 m9 hlast hs2006692 hs2006748; omega) (by clear * - hs2006668 hs2006748; omega); rcases hR with hR | hR | hR; (next => clear * - j1 p1 g1 w2006757 hR; omega); (next => clear * - j0 j4 j5 p3 p4 p5 p6 p0 g0 g4 g5 w2006691 l2006699 w2006746 w2006747 l2006754 l2006755 w2006757 hR; omega); (next => clear * - j0 j4 j5 p3 p4 p5 p6 p0 g0 g4 g5 w2006691 l2006699 w2006746 w2006747 l2006754 l2006755 w2006757 hR; omega))
    ·
      have l2006759 := L9 (0) (s 5 + q) (by clear * - hs2006736; omega) (by clear * - hs2006736; omega)
      have l2006760 := L9 (0) (s 5 + q - 1) (by clear * - hs2006736; omega) (by clear * - hs2006736; omega)
      have A2006761 := loc2u (s 9 - q)
      have w2006762 := Wc (s 9 - q) (s 9) (by ring)
      have w2006763 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
      have hs2006764 : ((s 4 + 0 * K) < s 9 - q ∧ s 9 - q < (s 5 + 0 * K)) := by clear * - hs2006730 hs2006736; omega
      clear A2006761
      have l2006765 := L4 (0) (s 9 - q) (by clear * - hs2006730; omega) (by clear * - hs2006736; omega)
      have l2006766 := L4 (0) (s 9 - q - 1) (by clear * - hs2006730; omega) (by clear * - hs2006736; omega)
      have A2006767 := loc2u (s 3 - q)
      have w2006768 := Wc (s 3 - q) (s 3) (by ring)
      have w2006769 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs2006770 : ((s 8 - 1 * K) < s 3 - q ∧ s 3 - q < (s 9 - 1 * K)) ∨ ((s 1 + 0 * K) < s 3 - q ∧ s 3 - q < (s 2 + 0 * K)) := by have hR := rU_18_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006767 (by clear * - hq1 hs2006711; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006691 l2006699 w2006768 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006691 l2006699 w2006768 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w2006768 w2006769 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p5 p0 g1 g3 g4 w2006735 l2006760 w2006768 hR; omega); (next => clear * - j0 j2 j4 j5 k2 p2 p3 p4 p5 p6 p0 g4 g5 w2006691 l2006699 w2006768 w2006769 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w2006768 hR; omega); (next => clear * - j3 p3 g3 w2006768 hR; omega)
      clear A2006767
      rcases hs2006770 with hs2006770 | hs2006770
      ·
        have l2006771 := L8 (-1) (s 3 - q) (by clear * - hs2006770; omega) (by clear * - hs2006770; omega)
        have l2006772 := L8 (-1) (s 3 - q - 1) (by clear * - hs2006770; omega) (by clear * - hs2006770; omega)
        have A2006773 := loc2t (s 1 + q)
        have w2006774 := Wc (s 1) (s 1 + q) (by ring)
        have w2006775 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        exfalso; (have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006773 (by clear * - hs2006668 hs2006736 hs2006770; omega) (by clear * - m1 m2 hs2006711; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p5 p0 g1 g3 w2006728 l2006731 w2006735 l2006760 w2006769 l2006772 w2006775 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p5 p0 g1 g3 w2006728 l2006731 w2006735 l2006760 w2006769 l2006772 w2006775 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w2006691 l2006699 w2006775 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2006774 w2006775 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2006709 l2006717 w2006769 l2006772 w2006774 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p7 p0 g0 g2 g4 g5 w2006667 l2006687 w2006691 l2006699 w2006709 l2006717 w2006769 l2006772 w2006774 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p7 p0 g0 g2 g4 g5 w2006667 l2006687 w2006691 l2006699 w2006709 l2006717 w2006769 l2006772 w2006774 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p0 g0 g2 g4 g5 w2006666 l2006686 w2006691 l2006699 w2006709 l2006717 w2006769 l2006772 w2006774 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p0 g0 g2 g4 g5 w2006666 l2006686 w2006691 l2006699 w2006709 l2006717 w2006769 l2006772 w2006774 hR; omega))
      ·
        have l2006776 := L1 (0) (s 3 - q) (by clear * - hs2006770; omega) (by clear * - hs2006770; omega)
        have l2006777 := L1 (0) (s 3 - q - 1) (by clear * - hs2006770; omega) (by clear * - hs2006770; omega)
        have A2006778 := loc2t (s 0 + q)
        have w2006779 := Wc (s 0) (s 0 + q) (by ring)
        have w2006780 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
        exfalso; (have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006778 (by clear * - hA m3 m9 hlast hs2006668 hs2006730 hs2006770; omega) (by clear * - hs2006668 hs2006770; omega); rcases hR with hR | hR | hR; (next => clear * - j1 p1 g1 w2006779 hR; omega); (next => clear * - j0 j4 j5 p3 p4 p5 p6 p0 g0 g4 g5 w2006691 l2006699 w2006768 w2006769 l2006776 l2006777 w2006779 hR; omega); (next => clear * - j0 j4 j5 p3 p4 p5 p6 p0 g0 g4 g5 w2006691 l2006699 w2006768 w2006769 l2006776 l2006777 w2006779 hR; omega))
  ·
    have l2006781 := L9 (0) (s 4 + q) (by clear * - hs2006730; omega) (by clear * - m4 m5 hs2006692; omega)
    have l2006782 := L8 (0) (s 4 + q - 1) (by clear * - m3 hs2006711; omega) (by clear * - hs2006730; omega)
    have A2006783 := loc2t (s 5 + q)
    have w2006784 := Wc (s 5) (s 5 + q) (by ring)
    have w2006785 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2006786 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m4 m5 hs2006692 hs2006730; omega
    clear A2006783
    have l2006787 := L9 (0) (s 5 + q) (by clear * - hs2006786; omega) (by clear * - hs2006786; omega)
    have l2006788 := L9 (0) (s 5 + q - 1) (by clear * - hs2006786; omega) (by clear * - hs2006786; omega)
    have A2006789 := loc2u (s 9 - q)
    have w2006790 := Wc (s 9 - q) (s 9) (by ring)
    have w2006791 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs2006792 : s 9 - q = (s 4 + 0 * K) := by clear * - hs2006730; omega
    clear A2006789
    have l2006793 := L4 (0) (s 9 - q) (by clear * - hs2006730; omega) (by clear * - hs2006786; omega)
    have l2006794 := L3 (0) (s 9 - q - 1) (by clear * - m8 hs2006711; omega) (by clear * - hs2006730; omega)
    have A2006795 := loc2u (s 3 - q)
    have w2006796 := Wc (s 3 - q) (s 3) (by ring)
    have w2006797 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs2006798 : ((s 8 - 1 * K) < s 3 - q ∧ s 3 - q < (s 9 - 1 * K)) ∨ ((s 1 + 0 * K) < s 3 - q ∧ s 3 - q < (s 2 + 0 * K)) := by have hR := rU_18_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006795 (by clear * - hq1 hs2006711; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006691 l2006699 w2006796 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006691 l2006699 w2006796 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w2006796 w2006797 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w2006728 l2006781 w2006796 hR; omega); (next => clear * - j0 j2 j4 j5 k2 p2 p3 p4 p5 p6 p0 g4 g5 w2006691 l2006699 w2006796 w2006797 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w2006796 hR; omega); (next => clear * - j3 p3 g3 w2006796 hR; omega)
    clear A2006795
    rcases hs2006798 with hs2006798 | hs2006798
    ·
      have l2006799 := L8 (-1) (s 3 - q) (by clear * - hs2006798; omega) (by clear * - hs2006798; omega)
      have l2006800 := L8 (-1) (s 3 - q - 1) (by clear * - hs2006798; omega) (by clear * - hs2006798; omega)
      have A2006801 := loc2t (s 1 + q)
      have w2006802 := Wc (s 1) (s 1 + q) (by ring)
      have w2006803 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006801 (by clear * - hs2006668 hs2006786 hs2006798; omega) (by clear * - m1 m2 hs2006711; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w2006728 l2006781 w2006803 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w2006728 l2006781 w2006803 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w2006691 l2006699 w2006803 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2006802 w2006803 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2006709 l2006717 w2006797 l2006800 w2006802 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p7 p0 g0 g2 g4 g5 w2006667 l2006687 w2006691 l2006699 w2006709 l2006717 w2006797 l2006800 w2006802 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p7 p0 g0 g2 g4 g5 w2006667 l2006687 w2006691 l2006699 w2006709 l2006717 w2006797 l2006800 w2006802 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p0 g0 g2 g4 g5 w2006666 l2006686 w2006691 l2006699 w2006709 l2006717 w2006797 l2006800 w2006802 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p0 g0 g2 g4 g5 w2006666 l2006686 w2006691 l2006699 w2006709 l2006717 w2006797 l2006800 w2006802 hR; omega))
    ·
      have l2006804 := L1 (0) (s 3 - q) (by clear * - hs2006798; omega) (by clear * - hs2006798; omega)
      have l2006805 := L1 (0) (s 3 - q - 1) (by clear * - hs2006798; omega) (by clear * - hs2006798; omega)
      have A2006806 := loc2t (s 0 + q)
      have w2006807 := Wc (s 0) (s 0 + q) (by ring)
      have w2006808 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      exfalso; (have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006806 (by clear * - hA m3 m4 m5 m6 m7 m8 m9 hlast hs2006704 hs2006798; omega) (by clear * - hs2006668 hs2006798; omega); rcases hR with hR | hR | hR; (next => clear * - j1 p1 g1 w2006807 hR; omega); (next => clear * - j0 j4 j5 p3 p4 p5 p6 p0 g0 g4 g5 w2006691 l2006699 w2006796 w2006797 l2006804 l2006805 w2006807 hR; omega); (next => clear * - j0 j4 j5 p3 p4 p5 p6 p0 g0 g4 g5 w2006691 l2006699 w2006796 w2006797 l2006804 l2006805 w2006807 hR; omega))

theorem sub2006719 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2006668 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    (hs2006692 : s 6 + q = (s 0 + 1 * K))
    (hs2006704 : s 0 - q = (s 6 - 1 * K))
    (hs2006711 : s 3 + q = (s 8 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2006666 := Wc (s 7) (s 7 + q) (by ring)
  have w2006667 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2006686 := L0 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have l2006687 := L0 (1) (s 7 + q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have w2006690 := Wc (s 6) (s 6 + q) (by ring)
  have w2006691 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l2006698 := L0 (1) (s 6 + q) (by clear * - hs2006692; omega) (by clear * - m6 hs2006668; omega)
  have l2006699 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs2006692; omega) (by clear * - hs2006692; omega)
  have w2006702 := Wc (s 0 - q) (s 0) (by ring)
  have w2006703 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l2006705 := L6 (-1) (s 0 - q) (by clear * - hs2006704; omega) (by clear * - hs2006668; omega)
  have l2006706 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2006692; omega) (by clear * - hs2006692; omega)
  have w2006709 := Wc (s 3) (s 3 + q) (by ring)
  have w2006710 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l2006717 := L8 (0) (s 3 + q) (by clear * - hs2006711; omega) (by clear * - m8 hs2006711; omega)
  have l2006718 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs2006711; omega) (by clear * - hs2006711; omega)
  have A2006720 := loc2u (s 8 - q)
  have w2006721 := Wc (s 8 - q) (s 8) (by ring)
  have w2006722 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have hs2006723 : s 8 - q = (s 3 + 0 * K) := by clear * - hs2006711; omega
  clear A2006720
  have l2006724 := L3 (0) (s 8 - q) (by clear * - hs2006711; omega) (by clear * - m3 hs2006711; omega)
  have l2006725 := L2 (0) (s 8 - q - 1) (by clear * - m2 hs2006711; omega) (by clear * - hs2006711; omega)
  exact sub2006726 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2006668 hs2006692 hs2006704 hs2006711 hs2006723

theorem sub2006707 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2006668 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    (hs2006692 : s 6 + q = (s 0 + 1 * K))
    (hs2006704 : s 0 - q = (s 6 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2006666 := Wc (s 7) (s 7 + q) (by ring)
  have w2006667 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2006686 := L0 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have l2006687 := L0 (1) (s 7 + q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have w2006690 := Wc (s 6) (s 6 + q) (by ring)
  have w2006691 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l2006698 := L0 (1) (s 6 + q) (by clear * - hs2006692; omega) (by clear * - m6 hs2006668; omega)
  have l2006699 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs2006692; omega) (by clear * - hs2006692; omega)
  have w2006702 := Wc (s 0 - q) (s 0) (by ring)
  have w2006703 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l2006705 := L6 (-1) (s 0 - q) (by clear * - hs2006704; omega) (by clear * - hs2006668; omega)
  have l2006706 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2006692; omega) (by clear * - hs2006692; omega)
  have A2006708 := loc2t (s 3 + q)
  have w2006709 := Wc (s 3) (s 3 + q) (by ring)
  have w2006710 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs2006711 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006708 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 hs2006692; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2006710 hR; omega); (next => clear * - j3 g3 w2006710 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 p5 g3 g5 w2006709 w2006710 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006709 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p6 p7 p0 g0 g4 g5 w2006667 l2006687 w2006691 l2006699 w2006709 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p6 p7 p0 g0 g4 g5 w2006667 l2006687 w2006691 l2006699 w2006709 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p6 p0 g0 g4 g5 w2006666 l2006686 w2006691 l2006699 w2006709 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p6 p0 g0 g4 g5 w2006666 l2006686 w2006691 l2006699 w2006709 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006691 l2006699 w2006709 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006691 l2006699 w2006709 hR; omega)
  clear A2006708
  rcases hs2006711 with hs2006711 | hs2006711 | hs2006711
  ·
    have l2006712 := L4 (0) (s 3 + q) (by clear * - hs2006711; omega) (by clear * - hs2006711; omega)
    have l2006713 := L4 (0) (s 3 + q - 1) (by clear * - hs2006711; omega) (by clear * - hs2006711; omega)
    have A2006714 := loc2t (s 0 + q)
    have w2006715 := Wc (s 0) (s 0 + q) (by ring)
    have w2006716 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006714 (by clear * - hA m1 m2 m5 hs2006668 hs2006704 hs2006711; omega) (by clear * - m1 m2 hs2006668 hs2006711; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2006715 w2006716 hR; omega); (next => clear * - j0 j5 p5 p6 p0 g0 g5 w2006691 l2006699 w2006715 hR; omega); (next => clear * - j0 j5 p5 p6 p0 g0 g5 w2006691 l2006699 w2006715 hR; omega))
  ·
    have l2006717 := L8 (0) (s 3 + q) (by clear * - hs2006711; omega) (by clear * - m8 hs2006711; omega)
    have l2006718 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs2006711; omega) (by clear * - hs2006711; omega)
    exact sub2006719 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2006668 hs2006692 hs2006704 hs2006711
  ·
    have l2006809 := L8 (0) (s 3 + q) (by clear * - hs2006711; omega) (by clear * - hs2006711; omega)
    have l2006810 := L8 (0) (s 3 + q - 1) (by clear * - hs2006711; omega) (by clear * - hs2006711; omega)
    have A2006811 := loc2t (s 1 + q)
    have w2006812 := Wc (s 1) (s 1 + q) (by ring)
    have w2006813 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2006814 : s 1 + q = (s 8 + 0 * K) := by have hR := rT_4_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006811 (by clear * - hq1 hq2; omega) (by clear * - m1 m2 hs2006711; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2006813 hR; omega); (next => clear * - j1 g1 w2006813 hR; omega); (next => clear * - j0 j4 j5 p1 p3 p4 p5 p6 p0 g0 g4 g5 w2006691 l2006699 w2006709 w2006710 l2006809 l2006810 w2006813 hR; omega); (next => clear * - j0 j4 j5 p1 p3 p4 p5 p6 p0 g0 g4 g5 w2006691 l2006699 w2006709 w2006710 l2006809 l2006810 w2006813 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p6 p0 g1 g3 g4 g5 w2006691 l2006699 w2006813 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2006812 w2006813 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w2006691 l2006699 w2006813 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w2006691 l2006699 w2006813 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2006709 w2006710 l2006809 l2006810 w2006812 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p7 p0 g0 g2 g4 g5 w2006667 l2006687 w2006691 l2006699 w2006709 w2006710 l2006809 l2006810 w2006812 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p7 p0 g0 g2 g4 g5 w2006667 l2006687 w2006691 l2006699 w2006709 w2006710 l2006809 l2006810 w2006812 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p0 g0 g2 g4 g5 w2006666 l2006686 w2006691 l2006699 w2006709 w2006710 l2006809 l2006810 w2006812 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p6 p0 g0 g2 g4 g5 w2006666 l2006686 w2006691 l2006699 w2006709 w2006710 l2006809 l2006810 w2006812 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p1 p4 p5 p6 p0 g0 g4 g5 w2006691 l2006699 w2006709 l2006809 w2006813 hR; omega)
    clear A2006811
    have l2006815 := L8 (0) (s 1 + q) (by clear * - hs2006814; omega) (by clear * - m1 m2 hs2006711; omega)
    have l2006816 := L7 (0) (s 1 + q - 1) (by clear * - m7 hs2006814; omega) (by clear * - hs2006814; omega)
    have A2006817 := loc2t (s 2 + q)
    have w2006818 := Wc (s 2) (s 2 + q) (by ring)
    have w2006819 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2006820 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - m1 m2 hs2006711 hs2006814; omega
    clear A2006817
    have l2006821 := L8 (0) (s 2 + q) (by clear * - hs2006820; omega) (by clear * - hs2006820; omega)
    have l2006822 := L8 (0) (s 2 + q - 1) (by clear * - hs2006820; omega) (by clear * - hs2006820; omega)
    have A2006823 := loc2t (s 8 + q)
    have w2006824 := Wc (s 8) (s 8 + q) (by ring)
    have w2006825 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006823 (by clear * - m7 hs2006668; omega) (by clear * - hq1 hs2006814; omega); clear * - j0 j4 j5 p4 p5 p6 p0 g0 g4 g5 w2006691 l2006699 w2006709 l2006809 w2006824 hR; omega)

theorem sub2006700 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2006668 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    (hs2006692 : s 6 + q = (s 0 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2006666 := Wc (s 7) (s 7 + q) (by ring)
  have w2006667 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2006686 := L0 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have l2006687 := L0 (1) (s 7 + q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have w2006690 := Wc (s 6) (s 6 + q) (by ring)
  have w2006691 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l2006698 := L0 (1) (s 6 + q) (by clear * - hs2006692; omega) (by clear * - m6 hs2006668; omega)
  have l2006699 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs2006692; omega) (by clear * - hs2006692; omega)
  have A2006701 := loc2u (s 0 - q)
  have w2006702 := Wc (s 0 - q) (s 0) (by ring)
  have w2006703 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs2006704 : s 0 - q = (s 6 - 1 * K) := by clear * - hs2006692; omega
  clear A2006701
  have l2006705 := L6 (-1) (s 0 - q) (by clear * - hs2006704; omega) (by clear * - hs2006668; omega)
  have l2006706 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2006692; omega) (by clear * - hs2006692; omega)
  exact sub2006707 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2006668 hs2006692 hs2006704

theorem sub2006859 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2006668 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    (hs2006692 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)))
    (hs2006832 : s 1 - q = (s 8 - 1 * K))
    (hs2006856 : s 8 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2006666 := Wc (s 7) (s 7 + q) (by ring)
  have w2006667 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2006686 := L0 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have l2006687 := L0 (1) (s 7 + q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have w2006690 := Wc (s 6) (s 6 + q) (by ring)
  have w2006691 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l2006826 := L0 (1) (s 6 + q) (by clear * - hs2006692; omega) (by clear * - hs2006692; omega)
  have l2006827 := L0 (1) (s 6 + q - 1) (by clear * - hs2006692; omega) (by clear * - hs2006692; omega)
  have w2006830 := Wc (s 1 - q) (s 1) (by ring)
  have w2006831 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l2006850 := L8 (-1) (s 1 - q) (by clear * - hs2006832; omega) (by clear * - m8 hs2006832; omega)
  have l2006851 := L7 (-1) (s 1 - q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006832; omega)
  have w2006854 := Wc (s 8) (s 8 + q) (by ring)
  have w2006855 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l2006857 := L1 (1) (s 8 + q) (by clear * - hs2006832; omega) (by clear * - m1 hs2006832; omega)
  have l2006858 := L0 (1) (s 8 + q - 1) (by clear * - m6 m7 hs2006692; omega) (by clear * - hs2006856; omega)
  have A2006860 := loc2t (s 0 + q)
  have w2006861 := Wc (s 0) (s 0 + q) (by ring)
  have w2006862 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2006863 : s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_4_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006860 (by clear * - m8 m9 hlast hs2006832; omega) (by clear * - hq1 hs2006692; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w2006861 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2006861 w2006862 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2006861 w2006862 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2006667 l2006687 w2006861 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2006667 l2006687 w2006861 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A2006860
  rcases hs2006863 with hs2006863 | hs2006863 | hs2006863 | hs2006863
  ·
    have l2006864 := L2 (0) (s 0 + q) (by clear * - hs2006863; omega) (by clear * - m2 hs2006863; omega)
    have l2006865 := L1 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs2006832; omega) (by clear * - hs2006863; omega)
    have A2006866 := loc2t (s 3 + q)
    have w2006867 := Wc (s 3) (s 3 + q) (by ring)
    have w2006868 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2006869 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_8_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006866 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 m6 hs2006668; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2006868 hR; omega); (next => clear * - j3 g3 w2006868 hR; omega); (next => clear * - j5 j6 p3 p5 p6 p7 g5 g6 w2006667 l2006687 w2006861 l2006864 w2006868 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w2006867 w2006868 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006867 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006867 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006867 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006867 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006867 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w2006667 l2006687 w2006861 l2006864 w2006867 w2006868 hR; omega); (next => clear * - j7 j8 p3 p8 g7 g8 w2006667 l2006687 w2006861 l2006864 w2006868 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w2006667 l2006687 w2006861 l2006864 w2006867 w2006868 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w2006867 w2006868 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006691 l2006827 w2006867 hR; omega)
    clear A2006866
    have l2006870 := L8 (0) (s 3 + q) (by clear * - hs2006869; omega) (by clear * - m8 hs2006869; omega)
    have l2006871 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs2006869; omega) (by clear * - hs2006869; omega)
    have A2006872 := loc2t (s 9 + q)
    have w2006873 := Wc (s 9) (s 9 + q) (by ring)
    have w2006874 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs2006875 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by clear * - m8 m9 hlast hs2006832 hs2006863; omega
    clear A2006872
    have l2006876 := L1 (1) (s 9 + q) (by clear * - hs2006875; omega) (by clear * - hs2006875; omega)
    have l2006877 := L1 (1) (s 9 + q - 1) (by clear * - hs2006875; omega) (by clear * - hs2006875; omega)
    have A2006878 := loc2u (s 2 - q)
    have w2006879 := Wc (s 2 - q) (s 2) (by ring)
    have w2006880 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs2006881 : s 2 - q = (s 0 + 0 * K) := by clear * - hs2006863; omega
    clear A2006878
    have l2006882 := L0 (0) (s 2 - q) (by clear * - hs2006863; omega) (by clear * - hs2006692 hs2006863; omega)
    have l2006883 := L9 (-1) (s 2 - q - 1) (by clear * - hs2006875; omega) (by clear * - hs2006863; omega)
    have A2006884 := loc2u (s 3 - q)
    have w2006885 := Wc (s 3 - q) (s 3) (by ring)
    have w2006886 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006884 (by clear * - m2 hs2006863; omega) (by clear * - hA m3 m4 m5 m6 hs2006668 hs2006832 hs2006869; omega); clear * - j4 j5 p4 p5 p6 g4 g5 w2006691 l2006827 w2006885 hR; omega)
  ·
    have l2006887 := L2 (0) (s 0 + q) (by clear * - hs2006863; omega) (by clear * - hs2006863; omega)
    have l2006888 := L2 (0) (s 0 + q - 1) (by clear * - hs2006863; omega) (by clear * - hs2006863; omega)
    have A2006889 := loc2t (s 3 + q)
    have w2006890 := Wc (s 3) (s 3 + q) (by ring)
    have w2006891 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2006892 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_8_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006889 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 m6 hs2006668; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2006891 hR; omega); (next => clear * - j3 g3 w2006891 hR; omega); (next => clear * - j5 j6 p3 p5 p6 p7 g5 g6 w2006667 l2006687 w2006861 l2006887 w2006891 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w2006890 w2006891 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006890 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006890 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006890 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006890 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006890 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w2006667 l2006687 w2006861 l2006887 w2006890 w2006891 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 p0 g4 g5 g6 w2006667 l2006687 w2006861 w2006862 l2006887 l2006888 w2006890 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 p0 g4 g5 g6 w2006667 l2006687 w2006861 w2006862 l2006887 l2006888 w2006890 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2006862 l2006888 w2006890 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2006862 l2006888 w2006890 hR; omega)
    clear A2006889
    have l2006893 := L8 (0) (s 3 + q) (by clear * - hs2006892; omega) (by clear * - m8 hs2006892; omega)
    have l2006894 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs2006892; omega) (by clear * - hs2006892; omega)
    have A2006895 := loc2u (s 3 - q)
    have w2006896 := Wc (s 3 - q) (s 3) (by ring)
    have w2006897 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006895 (by clear * - hs2006863; omega) (by clear * - hA m3 m4 m5 m6 hs2006668 hs2006832 hs2006892; omega); clear * - j0 j3 p3 g0 g3 w2006862 l2006888 w2006896 hR; omega)
  ·
    have l2006898 := L5 (0) (s 0 + q) (by clear * - hs2006863; omega) (by clear * - hq1 hs2006692; omega)
    have l2006899 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs2006863; omega) (by clear * - hs2006863; omega)
    have A2006900 := loc2u (s 0 - q)
    have w2006901 := Wc (s 0 - q) (s 0) (by ring)
    have w2006902 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2006903 : ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) := by clear * - hq1 hs2006692 hs2006863; omega
    clear A2006900
    have l2006904 := L5 (-1) (s 0 - q) (by clear * - hs2006903; omega) (by clear * - hs2006692; omega)
    have l2006905 := L5 (-1) (s 0 - q - 1) (by clear * - hs2006903; omega) (by clear * - hs2006692; omega)
    have A2006906 := loc2u (s 3 - q)
    have w2006907 := Wc (s 3 - q) (s 3) (by ring)
    have w2006908 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs2006909 : ((s 8 - 1 * K) < s 3 - q ∧ s 3 - q < (s 9 - 1 * K)) := by have hR := rU_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006906 (by clear * - m1 m2 hs2006856; omega) (by clear * - m3 m4 hs2006863; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w2006902 l2006905 w2006907 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w2006902 l2006905 w2006907 hR; omega)
    clear A2006906
    have l2006910 := L8 (-1) (s 3 - q) (by clear * - hs2006909; omega) (by clear * - hs2006909; omega)
    have l2006911 := L8 (-1) (s 3 - q - 1) (by clear * - hs2006909; omega) (by clear * - hs2006909; omega)
    have A2006912 := loc2t (s 1 + q)
    have w2006913 := Wc (s 1) (s 1 + q) (by ring)
    have w2006914 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006912 (by clear * - hs2006692 hs2006863; omega) (by clear * - hq1 hs2006832; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2006907 w2006908 l2006910 l2006911 w2006913 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p7 g0 g2 g4 g5 w2006667 l2006687 w2006902 l2006905 w2006907 w2006908 l2006910 l2006911 w2006913 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p7 g0 g2 g4 g5 w2006667 l2006687 w2006902 l2006905 w2006907 w2006908 l2006910 l2006911 w2006913 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 g0 g2 g4 g5 w2006666 l2006686 w2006902 l2006905 w2006907 w2006908 l2006910 l2006911 w2006913 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 g0 g2 g4 g5 w2006666 l2006686 w2006902 l2006905 w2006907 w2006908 l2006910 l2006911 w2006913 hR; omega))
  ·
    have l2006915 := L5 (0) (s 0 + q) (by clear * - hs2006863; omega) (by clear * - hs2006863; omega)
    have l2006916 := L5 (0) (s 0 + q - 1) (by clear * - hs2006863; omega) (by clear * - hs2006863; omega)
    have A2006917 := loc2u (s 0 - q)
    have w2006918 := Wc (s 0 - q) (s 0) (by ring)
    have w2006919 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2006920 : ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) := by clear * - hq1 hs2006692 hs2006863; omega
    clear A2006917
    have l2006921 := L5 (-1) (s 0 - q) (by clear * - hs2006920; omega) (by clear * - hs2006692; omega)
    have l2006922 := L5 (-1) (s 0 - q - 1) (by clear * - hs2006920; omega) (by clear * - hs2006692; omega)
    have A2006923 := loc2u (s 3 - q)
    have w2006924 := Wc (s 3 - q) (s 3) (by ring)
    have w2006925 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs2006926 : ((s 8 - 1 * K) < s 3 - q ∧ s 3 - q < (s 9 - 1 * K)) := by have hR := rU_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006923 (by clear * - m1 m2 hs2006856; omega) (by clear * - m3 m4 hs2006863; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w2006862 l2006916 w2006924 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w2006862 l2006916 w2006924 hR; omega)
    clear A2006923
    have l2006927 := L8 (-1) (s 3 - q) (by clear * - hs2006926; omega) (by clear * - hs2006926; omega)
    have l2006928 := L8 (-1) (s 3 - q - 1) (by clear * - hs2006926; omega) (by clear * - hs2006926; omega)
    have A2006929 := loc2t (s 1 + q)
    have w2006930 := Wc (s 1) (s 1 + q) (by ring)
    have w2006931 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006929 (by clear * - hs2006692 hs2006863; omega) (by clear * - hq1 hs2006832; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2006924 w2006925 l2006927 l2006928 w2006930 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p7 g0 g2 g4 g5 w2006667 l2006687 w2006862 l2006916 w2006924 w2006925 l2006927 l2006928 w2006930 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 p7 g0 g2 g4 g5 w2006667 l2006687 w2006862 l2006916 w2006924 w2006925 l2006927 l2006928 w2006930 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 g0 g2 g4 g5 w2006666 l2006686 w2006862 l2006916 w2006924 w2006925 l2006927 l2006928 w2006930 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 g0 g2 g4 g5 w2006666 l2006686 w2006862 l2006916 w2006924 w2006925 l2006927 l2006928 w2006930 hR; omega))

theorem sub2006852 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2006668 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    (hs2006692 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)))
    (hs2006832 : s 1 - q = (s 8 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2006666 := Wc (s 7) (s 7 + q) (by ring)
  have w2006667 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2006686 := L0 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have l2006687 := L0 (1) (s 7 + q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have w2006690 := Wc (s 6) (s 6 + q) (by ring)
  have w2006691 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l2006826 := L0 (1) (s 6 + q) (by clear * - hs2006692; omega) (by clear * - hs2006692; omega)
  have l2006827 := L0 (1) (s 6 + q - 1) (by clear * - hs2006692; omega) (by clear * - hs2006692; omega)
  have w2006830 := Wc (s 1 - q) (s 1) (by ring)
  have w2006831 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l2006850 := L8 (-1) (s 1 - q) (by clear * - hs2006832; omega) (by clear * - m8 hs2006832; omega)
  have l2006851 := L7 (-1) (s 1 - q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006832; omega)
  have A2006853 := loc2t (s 8 + q)
  have w2006854 := Wc (s 8) (s 8 + q) (by ring)
  have w2006855 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs2006856 : s 8 + q = (s 1 + 1 * K) := by clear * - hs2006832; omega
  clear A2006853
  have l2006857 := L1 (1) (s 8 + q) (by clear * - hs2006832; omega) (by clear * - m1 hs2006832; omega)
  have l2006858 := L0 (1) (s 8 + q - 1) (by clear * - m6 m7 hs2006692; omega) (by clear * - hs2006856; omega)
  exact sub2006859 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2006668 hs2006692 hs2006832 hs2006856

theorem sub2006828 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2006668 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    (hs2006692 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2006666 := Wc (s 7) (s 7 + q) (by ring)
  have w2006667 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2006686 := L0 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have l2006687 := L0 (1) (s 7 + q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have w2006690 := Wc (s 6) (s 6 + q) (by ring)
  have w2006691 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l2006826 := L0 (1) (s 6 + q) (by clear * - hs2006692; omega) (by clear * - hs2006692; omega)
  have l2006827 := L0 (1) (s 6 + q - 1) (by clear * - hs2006692; omega) (by clear * - hs2006692; omega)
  have A2006829 := loc2u (s 1 - q)
  have w2006830 := Wc (s 1 - q) (s 1) (by ring)
  have w2006831 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs2006832 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) ∨ s 1 - q = (s 8 - 1 * K) ∨ ((s 9 - 1 * K) < s 1 - q ∧ s 1 - q < (s 0 + 0 * K)) := by have hR := rU_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006829 (by clear * - hs2006668; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p1 p8 g7 g8 w2006667 l2006687 w2006831 hR; omega); (next => clear * - j7 j8 p1 p8 g7 g8 w2006667 l2006687 w2006831 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w2006830 hR; omega); (next => clear * - j1 p1 g1 w2006830 hR; omega)
  clear A2006829
  rcases hs2006832 with hs2006832 | hs2006832 | hs2006832
  ·
    have l2006833 := L7 (-1) (s 1 - q) (by clear * - hs2006668; omega) (by clear * - hs2006832; omega)
    have l2006834 := L7 (-1) (s 1 - q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006832; omega)
    have A2006835 := loc2t (s 3 + q)
    have w2006836 := Wc (s 3) (s 3 + q) (by ring)
    have w2006837 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2006838 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_8_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006835 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 m6 hs2006668; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2006837 hR; omega); (next => clear * - j3 g3 w2006837 hR; omega); (next => clear * - j2 j5 j6 p2 p3 p5 p6 p7 g2 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006830 l2006833 w2006837 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w2006836 w2006837 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006836 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006836 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006836 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006836 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006836 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006830 l2006833 w2006836 w2006837 hR; omega); (next => clear * - j2 j8 p2 p3 p8 g2 g8 w2006830 l2006833 w2006837 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006830 l2006833 w2006836 w2006837 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w2006836 w2006837 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006691 l2006827 w2006836 hR; omega)
    clear A2006835
    have l2006839 := L8 (0) (s 3 + q) (by clear * - hs2006838; omega) (by clear * - m8 hs2006838; omega)
    have l2006840 := L7 (0) (s 3 + q - 1) (by clear * - hs2006832 hs2006838; omega) (by clear * - hs2006838; omega)
    have A2006841 := loc2t (s 8 + q)
    have w2006842 := Wc (s 8) (s 8 + q) (by ring)
    have w2006843 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2006844 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006841 (by clear * - hs2006832; omega) (by clear * - hq1 hs2006838; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j4 j5 j6 p2 p4 p5 p6 p7 g2 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006830 l2006833 w2006836 l2006839 w2006842 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p4 p5 p6 p7 g2 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006830 l2006833 w2006836 l2006839 w2006842 hR; omega)
    clear A2006841
    have l2006845 := L1 (1) (s 8 + q) (by clear * - hs2006832; omega) (by clear * - hs2006844; omega)
    have l2006846 := L1 (1) (s 8 + q - 1) (by clear * - hs2006832; omega) (by clear * - hs2006844; omega)
    have A2006847 := loc2u (s 3 - q)
    have w2006848 := Wc (s 3 - q) (s 3) (by ring)
    have w2006849 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (have hR := rU_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006847 (by clear * - m2 hs2006844; omega) (by clear * - hA m3 m4 m5 m6 hs2006668 hs2006838 hs2006844; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006830 l2006833 w2006836 l2006839 w2006849 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006830 l2006833 w2006836 l2006839 w2006849 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006830 l2006833 w2006848 w2006849 hR; omega); (next => clear * - j1 j3 p1 g1 g3 w2006830 l2006833 w2006837 l2006840 w2006848 hR; omega); (next => clear * - j1 j3 p1 g1 g3 w2006830 l2006833 w2006837 l2006840 w2006848 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006830 l2006833 w2006848 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006830 l2006833 w2006848 hR; omega))
  ·
    have l2006850 := L8 (-1) (s 1 - q) (by clear * - hs2006832; omega) (by clear * - m8 hs2006832; omega)
    have l2006851 := L7 (-1) (s 1 - q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006832; omega)
    exact sub2006852 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2006668 hs2006692 hs2006832
  ·
    have l2006932 := L9 (-1) (s 1 - q) (by clear * - hs2006832; omega) (by clear * - hs2006832; omega)
    have l2006933 := L9 (-1) (s 1 - q - 1) (by clear * - hs2006832; omega) (by clear * - hs2006832; omega)
    have A2006934 := loc2t (s 3 + q)
    have w2006935 := Wc (s 3) (s 3 + q) (by ring)
    have w2006936 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2006937 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_8_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006934 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 m6 m7 m8 hs2006832; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2006936 hR; omega); (next => clear * - j3 g3 w2006936 hR; omega); (next => clear * - j2 j5 j6 p1 p2 p3 p5 p6 p7 g2 g5 g6 w2006667 l2006687 w2006830 w2006831 l2006932 l2006933 w2006936 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w2006935 w2006936 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006935 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006935 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006935 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006935 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2006686 l2006687 w2006935 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 j6 p1 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 w2006667 l2006687 w2006830 w2006831 l2006932 l2006933 w2006935 w2006936 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 p7 g4 g5 g6 w2006667 l2006687 w2006831 l2006933 w2006935 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 p7 g4 g5 g6 w2006667 l2006687 w2006831 l2006933 w2006935 hR; omega); (next => clear * - j1 j3 p1 g1 g3 w2006830 l2006932 w2006935 w2006936 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p2 p3 p0 g1 g3 w2006831 l2006933 w2006935 hR; omega)
    clear A2006934
    have l2006938 := L8 (0) (s 3 + q) (by clear * - hs2006937; omega) (by clear * - m8 hs2006937; omega)
    have l2006939 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs2006937; omega) (by clear * - hs2006937; omega)
    have A2006940 := loc2t (s 8 + q)
    have w2006941 := Wc (s 8) (s 8 + q) (by ring)
    have w2006942 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006940 (by clear * - m6 m7 hs2006692; omega) (by clear * - m8 hs2006832; omega); clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006667 l2006687 w2006935 l2006938 w2006941 hR; omega)

theorem sub2006688 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2006668 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2006666 := Wc (s 7) (s 7 + q) (by ring)
  have w2006667 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2006686 := L0 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have l2006687 := L0 (1) (s 7 + q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
  have A2006689 := loc2t (s 6 + q)
  have w2006690 := Wc (s 6) (s 6 + q) (by ring)
  have w2006691 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs2006692 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) ∨ s 6 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006689 (by clear * - hq1 hq2; omega) (by clear * - m6 hs2006668; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j7 p7 g7 w2006690 hR; omega); (next => clear * - j7 p7 g7 w2006690 hR; omega); (next => clear * - j6 j8 p8 g6 g8 w2006690 w2006691 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2006690 hR; omega); (next => clear * - j0 j7 p7 p0 g0 g7 w2006666 l2006686 w2006690 hR; omega); (next => clear * - j0 j7 p7 p0 g0 g7 w2006666 l2006686 w2006690 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A2006689
  rcases hs2006692 with hs2006692 | hs2006692 | hs2006692
  ·
    have l2006693 := L6 (0) (s 6 + q) (by clear * - hs2006692; omega) (by clear * - hs2006692; omega)
    have l2006694 := L6 (0) (s 6 + q - 1) (by clear * - hs2006692; omega) (by clear * - hs2006692; omega)
    have A2006695 := loc2t (s 1 + q)
    have w2006696 := Wc (s 1) (s 1 + q) (by ring)
    have w2006697 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006695 (by clear * - hA hs2006668 hs2006692; omega) (by clear * - m1 m2 m3 m4 m5 hs2006692; omega); clear * - j1 j7 p1 p7 g1 g7 w2006666 l2006686 w2006696 hR; omega)
  ·
    have l2006698 := L0 (1) (s 6 + q) (by clear * - hs2006692; omega) (by clear * - m6 hs2006668; omega)
    have l2006699 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs2006692; omega) (by clear * - hs2006692; omega)
    exact sub2006700 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2006668 hs2006692
  ·
    have l2006826 := L0 (1) (s 6 + q) (by clear * - hs2006692; omega) (by clear * - hs2006692; omega)
    have l2006827 := L0 (1) (s 6 + q - 1) (by clear * - hs2006692; omega) (by clear * - hs2006692; omega)
    exact sub2006828 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2006668 hs2006692

theorem sub2006976 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2006668 : s 7 + q = (s 1 + 1 * K))
    (hs2006949 : s 1 - q = (s 7 - 1 * K))
    (hs2006956 : s 6 + q = (s 0 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2006666 := Wc (s 7) (s 7 + q) (by ring)
  have w2006667 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2006943 := L1 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - m1 hs2006668; omega)
  have l2006944 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs2006668; omega) (by clear * - hs2006668; omega)
  have w2006947 := Wc (s 1 - q) (s 1) (by ring)
  have w2006948 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l2006950 := L7 (-1) (s 1 - q) (by clear * - hs2006668; omega) (by clear * - m7 hs2006668; omega)
  have l2006951 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs2006668; omega) (by clear * - hs2006949; omega)
  have w2006954 := Wc (s 6) (s 6 + q) (by ring)
  have w2006955 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l2006974 := L0 (1) (s 6 + q) (by clear * - hs2006956; omega) (by clear * - m6 hs2006668; omega)
  have l2006975 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs2006956; omega) (by clear * - hs2006956; omega)
  have A2006977 := loc2u (s 0 - q)
  have w2006978 := Wc (s 0 - q) (s 0) (by ring)
  have w2006979 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs2006980 : s 0 - q = (s 6 - 1 * K) := by clear * - hs2006956; omega
  clear A2006977
  have l2006981 := L6 (-1) (s 0 - q) (by clear * - hs2006956; omega) (by clear * - m6 hs2006980; omega)
  have l2006982 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2006956; omega) (by clear * - hs2006956; omega)
  have A2006983 := loc2t (s 1 + q)
  have w2006984 := Wc (s 1) (s 1 + q) (by ring)
  have w2006985 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs2006986 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006983 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2006668; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2006985 hR; omega); (next => clear * - j1 g1 w2006985 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j4 j5 k2 p1 p2 p4 p5 p6 p0 g4 g5 w2006955 l2006975 w2006984 w2006985 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p6 p0 g1 g3 g4 g5 w2006955 l2006975 w2006985 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2006984 w2006985 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w2006955 l2006975 w2006985 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w2006955 l2006975 w2006985 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2006984 w2006985 hR; omega); (next => clear * - hR; omega)
  clear A2006983
  rcases hs2006986 with hs2006986 | hs2006986 | hs2006986
  ·
    have l2006987 := L2 (0) (s 1 + q) (by clear * - hs2006986; omega) (by clear * - hs2006986; omega)
    have l2006988 := L2 (0) (s 1 + q - 1) (by clear * - hs2006986; omega) (by clear * - hs2006986; omega)
    have A2006989 := loc2t (s 3 + q)
    have w2006990 := Wc (s 3) (s 3 + q) (by ring)
    have w2006991 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2006992 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006989 (by clear * - hA m3 m4 m5 m6 hs2006668 hs2006986; omega) (by clear * - m3 m4 m5 hs2006956; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 p1 p3 p4 p5 p6 p0 g0 g4 g5 w2006955 l2006975 w2006985 l2006988 w2006990 w2006991 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p1 p3 p4 p5 p6 p0 g0 g4 g5 w2006955 l2006975 w2006985 l2006988 w2006990 w2006991 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006955 l2006975 w2006990 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006955 l2006975 w2006990 hR; omega)
    clear A2006989
    have l2006993 := L8 (0) (s 3 + q) (by clear * - hs2006992; omega) (by clear * - m8 hs2006992; omega)
    have l2006994 := L7 (0) (s 3 + q - 1) (by clear * - hA m3 m4 m5 m6 hs2006949 hs2006986; omega) (by clear * - hs2006992; omega)
    have A2006995 := loc2t (s 8 + q)
    have w2006996 := Wc (s 8) (s 8 + q) (by ring)
    have w2006997 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2006998 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006995 (by clear * - m7 hs2006668; omega) (by clear * - m0 m8 m9 hlast hs2006986; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p1 p4 p5 p6 p0 g0 g4 g5 w2006955 l2006975 w2006985 l2006988 w2006990 l2006993 w2006996 hR; omega); (next => clear * - j0 j4 j5 p1 p4 p5 p6 p0 g0 g4 g5 w2006955 l2006975 w2006985 l2006988 w2006990 l2006993 w2006996 hR; omega)
    clear A2006995
    have l2006999 := L1 (1) (s 8 + q) (by clear * - hs2006998; omega) (by clear * - hs2006998; omega)
    have l2007000 := L1 (1) (s 8 + q - 1) (by clear * - hs2006998; omega) (by clear * - hs2006998; omega)
    have A2007001 := loc2t (s 2 + q)
    have w2007002 := Wc (s 2) (s 2 + q) (by ring)
    have w2007003 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2007004 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA hs2006949 hs2006986 hs2006992 hs2006998; omega
    clear A2007001
    have l2007005 := L7 (0) (s 2 + q) (by clear * - hs2007004; omega) (by clear * - hs2007004; omega)
    have l2007006 := L7 (0) (s 2 + q - 1) (by clear * - hs2007004; omega) (by clear * - hs2007004; omega)
    have A2007007 := loc2u (s 3 - q)
    have w2007008 := Wc (s 3 - q) (s 3) (by ring)
    have w2007009 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (have hR := rU_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007007 (by clear * - hs2006986; omega) (by clear * - m3 m4 m5 m6 hs2007004; omega); clear * - j0 j4 j5 p1 p3 p4 p5 p6 p0 g0 g4 g5 w2006666 l2006943 w2006955 l2006975 w2006985 l2006988 w2006991 l2006994 w2007008 hR; omega)
  ·
    have l2007010 := L5 (0) (s 1 + q) (by clear * - hs2006986; omega) (by clear * - hs2006986; omega)
    have l2007011 := L5 (0) (s 1 + q - 1) (by clear * - hs2006986; omega) (by clear * - hs2006986; omega)
    have A2007012 := loc2t (s 3 + q)
    have w2007013 := Wc (s 3) (s 3 + q) (by ring)
    have w2007014 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2007015 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007012 (by clear * - m1 m2 hs2006986; omega) (by clear * - m3 m4 hs2006956 hs2006986; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w2007013 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p6 p7 p0 g0 g4 g5 w2006667 l2006944 w2006955 l2006975 w2007013 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p6 p7 p0 g0 g4 g5 w2006667 l2006944 w2006955 l2006975 w2007013 hR; omega); (next => clear * - j0 j4 j5 j8 j9 k9 p1 p4 p5 p6 p8 p9 p0 g4 g5 g8 w2006955 l2006975 w2006985 l2007011 w2007013 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2006984 l2007010 w2007013 w2007014 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2006984 l2007010 w2007013 w2007014 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006955 l2006975 w2007013 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006955 l2006975 w2007013 hR; omega)
    clear A2007012
    have l2007016 := L8 (0) (s 3 + q) (by clear * - hs2007015; omega) (by clear * - m8 hs2007015; omega)
    have l2007017 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs2007015; omega) (by clear * - hs2007015; omega)
    have A2007018 := loc2t (s 8 + q)
    have w2007019 := Wc (s 8) (s 8 + q) (by ring)
    have w2007020 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2007021 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007018 (by clear * - m7 hs2006668; omega) (by clear * - m0 hs2006956 hs2006986 hs2007015; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p4 p5 g2 g4 g5 w2006984 l2007010 w2007013 l2007016 w2007019 hR; omega); (next => clear * - j2 j4 j5 p2 p4 p5 g2 g4 g5 w2006984 l2007010 w2007013 l2007016 w2007019 hR; omega)
    clear A2007018
    have l2007022 := L1 (1) (s 8 + q) (by clear * - hs2007021; omega) (by clear * - hs2007021; omega)
    have l2007023 := L1 (1) (s 8 + q - 1) (by clear * - hs2007021; omega) (by clear * - hs2007021; omega)
    have A2007024 := loc2u (s 3 - q)
    have w2007025 := Wc (s 3 - q) (s 3) (by ring)
    have w2007026 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007024 (by clear * - m2 hs2007021; omega) (by clear * - m3 m4 hs2006986; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2006984 l2007010 w2007013 l2007016 w2007026 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2006984 l2007010 w2007013 l2007016 w2007026 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006955 l2006975 w2007025 hR; omega); (next => clear * - j1 j3 p1 g1 g3 w2006666 l2006943 w2007014 l2007017 w2007025 hR; omega); (next => clear * - j1 j3 p1 g1 g3 w2006666 l2006943 w2007014 l2007017 w2007025 hR; omega))
  ·
    have l2007027 := L6 (0) (s 1 + q) (by clear * - hs2006986; omega) (by clear * - hs2006986; omega)
    have l2007028 := L6 (0) (s 1 + q - 1) (by clear * - hs2006986; omega) (by clear * - hs2006986; omega)
    have A2007029 := loc2t (s 0 + q)
    have w2007030 := Wc (s 0) (s 0 + q) (by ring)
    have w2007031 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2007032 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007029 (by clear * - m7 m8 m9 hlast hs2006668; omega) (by clear * - hq1 hs2006956; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w2007030 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j7 j8 j9 k9 p1 p7 p8 p9 p0 g1 g7 g8 w2006984 l2007027 w2007030 w2007031 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2007030 w2007031 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007030 w2007031 hR; omega); (next => clear * - j0 j5 p5 p6 p0 g0 g5 w2006955 l2006975 w2007030 hR; omega); (next => clear * - j0 j5 p5 p6 p0 g0 g5 w2006955 l2006975 w2007030 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w2006984 l2007027 w2007030 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w2006984 l2007027 w2007030 hR; omega)
    clear A2007029
    have l2007033 := L2 (0) (s 0 + q) (by clear * - hs2007032; omega) (by clear * - m2 hs2007032; omega)
    have l2007034 := L1 (0) (s 0 + q - 1) (by clear * - m7 m8 m9 hlast hs2006949; omega) (by clear * - hs2007032; omega)
    have A2007035 := loc2t (s 2 + q)
    have w2007036 := Wc (s 2) (s 2 + q) (by ring)
    have w2007037 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2007038 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007035 (by clear * - m1 hs2006986; omega) (by clear * - m2 m3 m4 m5 hs2006956; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w2006984 l2007027 w2007030 l2007033 w2007036 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w2006984 l2007027 w2007030 l2007033 w2007036 hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w2006666 l2006943 w2007030 l2007033 w2007036 hR; omega); (next => clear * - j7 j8 p2 p7 p8 g7 g8 w2006984 l2007027 w2007037 hR; omega); (next => clear * - j7 j8 p2 p7 p8 g7 g8 w2006984 l2007027 w2007037 hR; omega); (next => clear * - j0 j1 j7 j8 j9 k9 p1 p7 p8 p9 p0 g1 g7 g8 w2006984 l2007027 w2007030 l2007033 w2007036 hR; omega)
    clear A2007035
    have l2007039 := L6 (0) (s 2 + q) (by clear * - hs2007038; omega) (by clear * - hs2007038; omega)
    have l2007040 := L6 (0) (s 2 + q - 1) (by clear * - hs2007038; omega) (by clear * - hs2007038; omega)
    have A2007041 := loc2t (s 3 + q)
    have w2007042 := Wc (s 3) (s 3 + q) (by ring)
    have w2007043 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007041 (by clear * - m1 m2 hs2006986; omega) (by clear * - m3 m4 m5 hs2006956; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 p4 p5 p6 p7 p0 g0 g4 g5 w2006667 l2006944 w2006955 l2006975 w2007042 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006666 l2006943 w2006984 l2007027 w2007042 hR; omega); (next => clear * - j0 j4 j5 p3 p4 p5 p6 p0 g0 g4 g5 w2006955 l2006975 w2007030 l2007033 w2007042 w2007043 hR; omega); (next => clear * - j1 j7 p1 p3 p7 g1 g7 w2006984 l2007027 w2007030 l2007033 w2007043 hR; omega); (next => clear * - j0 j4 j5 p3 p4 p5 p6 p0 g0 g4 g5 w2006955 l2006975 w2007030 l2007033 w2007042 w2007043 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006955 l2006975 w2007042 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006955 l2006975 w2007042 hR; omega))

theorem sub2006952 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2006668 : s 7 + q = (s 1 + 1 * K))
    (hs2006949 : s 1 - q = (s 7 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2006666 := Wc (s 7) (s 7 + q) (by ring)
  have w2006667 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2006943 := L1 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - m1 hs2006668; omega)
  have l2006944 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs2006668; omega) (by clear * - hs2006668; omega)
  have w2006947 := Wc (s 1 - q) (s 1) (by ring)
  have w2006948 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l2006950 := L7 (-1) (s 1 - q) (by clear * - hs2006668; omega) (by clear * - m7 hs2006668; omega)
  have l2006951 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs2006668; omega) (by clear * - hs2006949; omega)
  have A2006953 := loc2t (s 6 + q)
  have w2006954 := Wc (s 6) (s 6 + q) (by ring)
  have w2006955 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs2006956 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) ∨ s 6 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006953 (by clear * - hq1 hq2; omega) (by clear * - m6 hs2006668; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j7 p7 g7 w2006954 hR; omega); (next => clear * - j7 p7 g7 w2006954 hR; omega); (next => clear * - j1 j8 p1 p7 p8 g1 g8 w2006666 w2006667 l2006943 l2006944 w2006954 hR; omega); (next => clear * - j1 j8 p1 p7 p8 g1 g8 w2006666 w2006667 l2006943 l2006944 w2006954 hR; omega); (next => clear * - j0 j6 j7 j8 k6 p7 p8 p0 g7 g8 w2006667 l2006944 w2006954 w2006955 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2006667 l2006944 w2006954 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A2006953
  rcases hs2006956 with hs2006956 | hs2006956 | hs2006956
  ·
    have l2006957 := L6 (0) (s 6 + q) (by clear * - hs2006956; omega) (by clear * - hs2006956; omega)
    have l2006958 := L6 (0) (s 6 + q - 1) (by clear * - hs2006956; omega) (by clear * - hs2006956; omega)
    have A2006959 := loc2t (s 1 + q)
    have w2006960 := Wc (s 1) (s 1 + q) (by ring)
    have w2006961 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2006962 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 hs2006668 hs2006956; omega
    clear A2006959
    have l2006963 := L6 (0) (s 1 + q) (by clear * - hs2006962; omega) (by clear * - hs2006962; omega)
    have l2006964 := L6 (0) (s 1 + q - 1) (by clear * - hs2006962; omega) (by clear * - hs2006962; omega)
    have A2006965 := loc2t (s 2 + q)
    have w2006966 := Wc (s 2) (s 2 + q) (by ring)
    have w2006967 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2006968 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 hs2006668 hs2006956; omega
    clear A2006965
    have l2006969 := L6 (0) (s 2 + q) (by clear * - hs2006968; omega) (by clear * - hs2006968; omega)
    have l2006970 := L6 (0) (s 2 + q - 1) (by clear * - hs2006968; omega) (by clear * - hs2006968; omega)
    have A2006971 := loc2t (s 3 + q)
    have w2006972 := Wc (s 3) (s 3 + q) (by ring)
    have w2006973 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006971 (by clear * - hA m1 m2 hs2006949 hs2006956; omega) (by clear * - m3 m4 m5 hs2006956; omega); clear * - j4 j5 p4 p5 p6 g4 g5 w2006955 l2006958 w2006972 hR; omega)
  ·
    have l2006974 := L0 (1) (s 6 + q) (by clear * - hs2006956; omega) (by clear * - m6 hs2006668; omega)
    have l2006975 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs2006956; omega) (by clear * - hs2006956; omega)
    exact sub2006976 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2006668 hs2006949 hs2006956
  ·
    have l2007044 := L0 (1) (s 6 + q) (by clear * - hs2006956; omega) (by clear * - hs2006956; omega)
    have l2007045 := L0 (1) (s 6 + q - 1) (by clear * - hs2006956; omega) (by clear * - hs2006956; omega)
    have A2007046 := loc2t (s 1 + q)
    have w2007047 := Wc (s 1) (s 1 + q) (by ring)
    have w2007048 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2007049 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 3 + 0 * K) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007046 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2006668; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2007048 hR; omega); (next => clear * - j1 g1 w2007048 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p1 p4 p5 p6 g4 g5 w2006955 l2007045 w2007048 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2007047 w2007048 hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w2006667 l2006944 w2007048 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2007047 w2007048 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 g1 g6 w2006955 l2007045 w2007047 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w2006955 l2007045 w2007047 hR; omega)
    clear A2007046
    rcases hs2007049 with hs2007049 | hs2007049 | hs2007049
    ·
      have l2007050 := L2 (0) (s 1 + q) (by clear * - hs2007049; omega) (by clear * - hs2007049; omega)
      have l2007051 := L2 (0) (s 1 + q - 1) (by clear * - hs2007049; omega) (by clear * - hs2007049; omega)
      have A2007052 := loc2t (s 3 + q)
      have w2007053 := Wc (s 3) (s 3 + q) (by ring)
      have w2007054 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2007055 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007052 (by clear * - hA m3 m4 m5 m6 hs2006668 hs2007049; omega) (by clear * - m3 m4 m5 m6 hs2006668; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 p1 p3 p4 p5 p6 p7 g4 g5 g6 w2006667 l2006944 w2007048 l2007051 w2007053 w2007054 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p1 p3 p4 p5 p6 p7 g4 g5 g6 w2006667 l2006944 w2007048 l2007051 w2007053 w2007054 hR; omega); (next => clear * - j7 j8 p1 p3 p8 g7 g8 w2006667 l2006944 w2007048 l2007051 w2007054 hR; omega); (next => clear * - j4 j5 j6 p1 p3 p4 p5 p6 p7 g4 g5 g6 w2006667 l2006944 w2007048 l2007051 w2007053 w2007054 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2007047 l2007050 w2007053 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2007047 l2007050 w2007053 hR; omega)
      clear A2007052
      have l2007056 := L8 (0) (s 3 + q) (by clear * - hs2007055; omega) (by clear * - m8 hs2007055; omega)
      have l2007057 := L7 (0) (s 3 + q - 1) (by clear * - hA m3 m4 m5 m6 hs2006668 hs2007049; omega) (by clear * - hs2007055; omega)
      have A2007058 := loc2t (s 8 + q)
      have w2007059 := Wc (s 8) (s 8 + q) (by ring)
      have w2007060 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs2007061 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007058 (by clear * - m7 hs2006949; omega) (by clear * - m8 m9 hlast hs2006956 hs2007049; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 p7 g4 g5 g6 w2006667 l2006944 w2007048 l2007051 w2007053 l2007056 w2007059 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 p7 g4 g5 g6 w2006667 l2006944 w2007048 l2007051 w2007053 l2007056 w2007059 hR; omega)
      clear A2007058
      have l2007062 := L1 (1) (s 8 + q) (by clear * - hs2007061; omega) (by clear * - hs2007061; omega)
      have l2007063 := L1 (1) (s 8 + q - 1) (by clear * - hs2007061; omega) (by clear * - hs2007061; omega)
      have A2007064 := loc2t (s 2 + q)
      have w2007065 := Wc (s 2) (s 2 + q) (by ring)
      have w2007066 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2007067 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA hs2006668 hs2007049 hs2007055 hs2007061; omega
      clear A2007064
      have l2007068 := L7 (0) (s 2 + q) (by clear * - hs2007067; omega) (by clear * - hs2007067; omega)
      have l2007069 := L7 (0) (s 2 + q - 1) (by clear * - hs2007067; omega) (by clear * - hs2007067; omega)
      have A2007070 := loc2u (s 3 - q)
      have w2007071 := Wc (s 3 - q) (s 3) (by ring)
      have w2007072 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (have hR := rU_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007070 (by clear * - hs2007049; omega) (by clear * - m3 m4 m5 m6 hs2007067; omega); clear * - j4 j5 j6 p1 p3 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2006943 l2006944 w2007048 l2007051 w2007054 l2007057 w2007071 hR; omega)
    ·
      have l2007073 := L3 (0) (s 1 + q) (by clear * - hs2007049; omega) (by clear * - m3 hs2007049; omega)
      have l2007074 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs2007049; omega) (by clear * - hs2007049; omega)
      have A2007075 := loc2t (s 0 + q)
      have w2007076 := Wc (s 0) (s 0 + q) (by ring)
      have w2007077 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2007078 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007075 (by clear * - m7 m8 m9 hlast hs2006668; omega) (by clear * - hs2006956 hs2007049; omega); rcases hR with hR | hR | hR; (next => clear * - j1 p1 g1 w2007076 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j4 j5 j6 k2 p1 p2 p4 p5 p6 p7 g4 g5 g6 w2006667 l2006944 w2007047 w2007048 l2007073 l2007074 w2007077 hR; omega)
      clear A2007075
      have l2007079 := L2 (0) (s 0 + q) (by clear * - hs2007078; omega) (by clear * - hs2006956 hs2007049; omega)
      have l2007080 := L1 (0) (s 0 + q - 1) (by clear * - m7 m8 m9 hlast hs2006949; omega) (by clear * - hs2007078; omega)
      have A2007081 := loc2t (s 2 + q)
      have w2007082 := Wc (s 2) (s 2 + q) (by ring)
      have w2007083 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2007084 : s 2 + q = (s 5 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007081 (by clear * - m1 hs2007049; omega) (by clear * - hq1 hs2007078; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 p3 g3 w2007082 hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w2006667 l2006944 w2007048 l2007074 w2007082 hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w2006667 l2006944 w2007048 l2007074 w2007082 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p2 p4 p5 g4 g5 w2007047 l2007073 w2007083 hR; omega); (next => clear * - j4 j5 p2 p4 p5 g4 g5 w2007047 l2007073 w2007083 hR; omega); (next => clear * - j4 j5 j6 p2 p4 p5 p6 g4 g5 g6 w2007047 l2007073 w2007083 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2006943 l2006944 w2007047 w2007048 l2007073 l2007074 w2007082 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2006943 l2006944 w2007047 w2007048 l2007073 l2007074 w2007082 hR; omega); (next => clear * - j7 j8 p1 p8 g7 g8 w2006667 l2006944 w2007048 l2007074 w2007082 hR; omega); (next => clear * - j4 j5 j6 p1 p2 p4 p5 p6 p7 g4 g5 g6 w2006667 l2006944 w2007047 w2007048 l2007073 l2007074 w2007082 w2007083 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 p7 p0 g4 g5 g6 w2006667 l2006944 w2007047 w2007048 l2007073 l2007074 w2007077 l2007080 w2007082 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 p7 p0 g4 g5 g6 w2006667 l2006944 w2007047 w2007048 l2007073 l2007074 w2007077 l2007080 w2007082 hR; omega)
      clear A2007081
      have l2007085 := L5 (0) (s 2 + q) (by clear * - hs2007084; omega) (by clear * - m5 hs2007084; omega)
      have l2007086 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs2007084; omega) (by clear * - hs2007084; omega)
      have A2007087 := loc2t (s 3 + q)
      have w2007088 := Wc (s 3) (s 3 + q) (by ring)
      have w2007089 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007087 (by clear * - hA m5 m6 hs2006668 hs2007049 hs2007078 hs2007084; omega) (by clear * - m3 m4 m5 m6 hs2006668; omega); clear * - j1 j4 p1 p2 p4 g1 g4 w2007083 l2007086 w2007088 hR; omega)
    ·
      have l2007090 := L5 (0) (s 1 + q) (by clear * - hs2007049; omega) (by clear * - hs2007049; omega)
      have l2007091 := L5 (0) (s 1 + q - 1) (by clear * - hs2007049; omega) (by clear * - hs2007049; omega)
      have A2007092 := loc2u (s 3 - q)
      have w2007093 := Wc (s 3 - q) (s 3) (by ring)
      have w2007094 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs2007095 : s 3 - q = (s 8 - 1 * K) := by have hR := rU_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007092 (by clear * - m1 m2 hs2006949; omega) (by clear * - m3 m4 hs2007049; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2007047 l2007090 w2007093 w2007094 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2007047 l2007090 w2007093 w2007094 hR; omega); (next => clear * - j2 j8 p2 p3 p8 g2 g8 w2006666 l2006943 w2007094 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2007047 l2007090 w2007093 w2007094 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w2007093 w2007094 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2006955 l2007045 w2007093 hR; omega)
      clear A2007092
      have l2007096 := L8 (-1) (s 3 - q) (by clear * - hs2007095; omega) (by clear * - m8 hs2007095; omega)
      have l2007097 := L7 (-1) (s 3 - q - 1) (by clear * - m1 m2 hs2006668; omega) (by clear * - hs2007095; omega)
      have A2007098 := loc2t (s 3 + q)
      have w2007099 := Wc (s 3) (s 3 + q) (by ring)
      have w2007100 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007098 (by clear * - m1 m2 hs2007049; omega) (by clear * - hs2006956 hs2007049 hs2007095; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w2007099 hR; omega); (next => clear * - j1 j4 j5 p1 p4 p5 p7 g1 g4 g5 w2006667 l2006944 w2007047 l2007090 w2007099 hR; omega); (next => clear * - j1 j4 j5 p1 p4 p5 p7 g1 g4 g5 w2006667 l2006944 w2007047 l2007090 w2007099 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2007047 l2007090 w2007094 l2007097 w2007099 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w2007047 l2007090 w2007094 l2007097 w2007099 hR; omega))

theorem sub2006945 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2006668 : s 7 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2006666 := Wc (s 7) (s 7 + q) (by ring)
  have w2006667 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2006943 := L1 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - m1 hs2006668; omega)
  have l2006944 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs2006668; omega) (by clear * - hs2006668; omega)
  have A2006946 := loc2u (s 1 - q)
  have w2006947 := Wc (s 1 - q) (s 1) (by ring)
  have w2006948 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs2006949 : s 1 - q = (s 7 - 1 * K) := by clear * - hs2006668; omega
  clear A2006946
  have l2006950 := L7 (-1) (s 1 - q) (by clear * - hs2006668; omega) (by clear * - m7 hs2006668; omega)
  have l2006951 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs2006668; omega) (by clear * - hs2006949; omega)
  exact sub2006952 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2006668 hs2006949

theorem sub2006664 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2006665 := loc2t (s 7 + q)
  have w2006666 := Wc (s 7) (s 7 + q) (by ring)
  have w2006667 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs2006668 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) ∨ s 7 + q = (s 3 + 1 * K) ∨ ((s 5 + 1 * K) < s 7 + q ∧ s 7 + q < (s 6 + 1 * K)) := by have hR := rT_16_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006665 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w2006667 hR; omega); (next => clear * - j7 g7 w2006667 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w2006667 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w2006667 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 p0 g0 g7 w2006666 w2006667 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 g2 g7 w2006666 w2006667 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006667 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006667 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2006667 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2006667 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 p7 g7 w2006666 hR; omega); (next => clear * - j7 p7 g7 w2006666 hR; omega)
  clear A2006665
  rcases hs2006668 with hs2006668 | hs2006668 | hs2006668 | hs2006668 | hs2006668 | hs2006668 | hs2006668
  ·
    have l2006669 := L9 (0) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
    have l2006670 := L9 (0) (s 7 + q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
    have A2006671 := loc2t (s 0 + q)
    have w2006672 := Wc (s 0) (s 0 + q) (by ring)
    have w2006673 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2006674 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006671 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m2 m3 m4 m5 m6 hs2006668; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j7 j8 j9 k9 p8 p9 g7 g8 w2006667 l2006670 w2006673 hR; omega); (next => clear * - j1 p1 g1 w2006672 hR; omega); (next => clear * - j1 p1 g1 w2006672 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k9 p8 p9 g7 g8 w2006667 l2006670 w2006672 w2006673 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2006672 w2006673 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2006672 w2006673 hR; omega); (next => clear * - j0 j5 j6 p5 p6 p7 p0 g0 g5 g6 w2006667 l2006670 w2006672 hR; omega); (next => clear * - j0 j5 j6 p5 p6 p7 p0 g0 g5 g6 w2006667 l2006670 w2006672 hR; omega); (next => clear * - j0 j6 p6 p7 p0 g0 g6 w2006667 l2006670 w2006672 hR; omega); (next => clear * - j0 j6 p6 p7 p0 g0 g6 w2006667 l2006670 w2006672 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2006667 l2006670 w2006672 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2006667 l2006670 w2006672 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w2006667 l2006670 w2006672 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w2006667 l2006670 w2006672 hR; omega); (next => clear * - j0 j8 p8 p0 g0 g8 w2006666 l2006669 w2006672 hR; omega); (next => clear * - j0 j8 p8 p0 g0 g8 w2006666 l2006669 w2006672 hR; omega); (next => clear * - j7 j8 p8 p0 g7 g8 w2006667 l2006670 w2006673 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p8 p9 p0 g7 g8 w2006667 l2006670 w2006672 hR; omega)
    clear A2006671
    have l2006675 := L2 (0) (s 0 + q) (by clear * - hs2006674; omega) (by clear * - m2 hs2006674; omega)
    have l2006676 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2006674; omega) (by clear * - hs2006674; omega)
    have A2006677 := loc2t (s 1 + q)
    have w2006678 := Wc (s 1) (s 1 + q) (by ring)
    have w2006679 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2006680 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006677 (by clear * - m0 hs2006674; omega) (by clear * - m1 m2 m3 m4 m5 m6 hs2006668; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 p0 g4 g5 g6 w2006667 l2006670 w2006673 l2006676 w2006678 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g6 w2006667 l2006670 w2006679 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2006678 w2006679 hR; omega); (next => clear * - j0 j5 j6 p1 p5 p6 p7 p0 g0 g5 g6 w2006667 l2006670 w2006679 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2006678 w2006679 hR; omega); (next => clear * - j0 j6 p1 p6 p7 p0 g0 g6 w2006667 l2006670 w2006679 hR; omega); (next => clear * - j0 j6 p1 p6 p7 p0 g0 g6 w2006667 l2006670 w2006679 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p1 p7 p8 p9 p0 g7 g8 w2006667 l2006670 w2006679 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p1 p7 p8 p9 p0 g7 g8 w2006667 l2006670 w2006679 hR; omega); (next => clear * - j0 j7 p1 p0 g0 g7 w2006667 l2006670 w2006679 hR; omega); (next => clear * - j0 j7 p1 p0 g0 g7 w2006667 l2006670 w2006679 hR; omega); (next => clear * - j0 j8 p1 p8 p0 g0 g8 w2006666 l2006669 w2006679 hR; omega); (next => clear * - j0 j8 p1 p8 p0 g0 g8 w2006666 l2006669 w2006679 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p1 p8 p9 p0 g7 g8 w2006667 l2006670 w2006679 hR; omega)
    clear A2006677
    have l2006681 := L2 (0) (s 1 + q) (by clear * - hs2006680; omega) (by clear * - hs2006680; omega)
    have l2006682 := L2 (0) (s 1 + q - 1) (by clear * - hs2006680; omega) (by clear * - hs2006680; omega)
    have A2006683 := loc2t (s 2 + q)
    have w2006684 := Wc (s 2) (s 2 + q) (by ring)
    have w2006685 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006683 (by clear * - hA m3 m4 m5 m6 hs2006668 hs2006674 hs2006680; omega) (by clear * - m3 m4 m5 m6 hs2006668 hs2006680; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j7 p0 g0 g7 w2006667 l2006670 w2006672 l2006675 w2006684 hR; omega); (next => clear * - j0 j8 p8 p0 g0 g8 w2006666 l2006669 w2006672 l2006675 w2006684 hR; omega); (next => clear * - j0 j8 p8 p0 g0 g8 w2006666 l2006669 w2006672 l2006675 w2006684 hR; omega); (next => clear * - j7 j8 p2 p8 p0 g7 g8 w2006667 l2006670 w2006673 l2006676 w2006685 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p8 p9 p0 g7 g8 w2006667 l2006670 w2006672 l2006675 w2006684 hR; omega))
  ·
    have l2006686 := L0 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
    have l2006687 := L0 (1) (s 7 + q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
    exact sub2006688 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2006668
  ·
    have l2006943 := L1 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - m1 hs2006668; omega)
    have l2006944 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs2006668; omega) (by clear * - hs2006668; omega)
    exact sub2006945 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2006668
  ·
    have l2007101 := L1 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
    have l2007102 := L1 (1) (s 7 + q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
    have A2007103 := loc2t (s 3 + q)
    have w2007104 := Wc (s 3) (s 3 + q) (by ring)
    have w2007105 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_8_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007103 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 m6 hs2006668; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2007105 hR; omega); (next => clear * - j3 g3 w2007105 hR; omega); (next => clear * - j2 j5 j6 p2 p3 p5 p6 p7 g2 g5 g6 w2006667 l2007102 w2007105 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w2007104 w2007105 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2007104 hR; omega); (next => clear * - j2 j6 p2 p3 p6 p7 g2 g6 w2006667 l2007102 w2007105 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2007104 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2007101 l2007102 w2007104 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 w2006667 l2007102 w2007104 w2007105 hR; omega); (next => clear * - j2 j7 p2 p3 g2 g7 w2006667 l2007102 w2007105 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 w2006667 l2007102 w2007104 w2007105 hR; omega); (next => clear * - j2 j8 p2 p3 p8 g2 g8 w2006666 l2007101 w2007105 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 w2006667 l2007102 w2007104 w2007105 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w2007104 w2007105 hR; omega); (next => clear * - j1 j4 j5 j6 p1 p4 p5 p6 p7 g1 g4 g5 g6 w2006667 l2007102 w2007104 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006667 l2007102 w2007104 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006667 l2007102 w2007104 hR; omega))
  ·
    have l2007106 := L2 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
    have l2007107 := L2 (1) (s 7 + q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
    have A2007108 := loc2t (s 3 + q)
    have w2007109 := Wc (s 3) (s 3 + q) (by ring)
    have w2007110 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2007111 : s 3 + q = (s 8 + 0 * K) ∨ s 3 + q = (s 1 + 1 * K) := by have hR := rT_8_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007108 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m7 m8 m9 hlast hs2006668; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2007110 hR; omega); (next => clear * - j3 g3 w2007110 hR; omega); (next => clear * - j5 j6 p3 p5 p6 p7 g5 g6 w2006667 l2007107 w2007110 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w2007109 w2007110 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2007109 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2007109 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2007109 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2007106 l2007107 w2007109 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006666 w2006667 l2007106 l2007107 w2007109 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w2006667 l2007107 w2007109 w2007110 hR; omega); (next => clear * - j7 j8 p3 p8 g7 g8 w2006667 l2007107 w2007110 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w2006667 l2007107 w2007109 w2007110 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w2007109 w2007110 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w2006667 l2007107 w2007109 w2007110 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w2006667 l2007107 w2007109 w2007110 hR; omega); (next => clear * - j3 p3 g3 w2007109 hR; omega); (next => clear * - j3 p3 g3 w2007109 hR; omega)
    clear A2007108
    rcases hs2007111 with hs2007111 | hs2007111
    ·
      have l2007112 := L8 (0) (s 3 + q) (by clear * - hs2007111; omega) (by clear * - m8 hs2007111; omega)
      have l2007113 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs2007111; omega) (by clear * - hs2007111; omega)
      have A2007114 := loc2t (s 8 + q)
      have w2007115 := Wc (s 8) (s 8 + q) (by ring)
      have w2007116 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      exfalso; (have hR := rT_26_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007114 (by clear * - m7 hs2006668; omega) (by clear * - hq1 hs2007111; omega); clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2006667 l2007107 w2007109 l2007112 w2007115 hR; omega)
    ·
      have l2007117 := L1 (1) (s 3 + q) (by clear * - hs2007111; omega) (by clear * - m1 hs2007111; omega)
      have l2007118 := L0 (1) (s 3 + q - 1) (by clear * - m0 hs2007111; omega) (by clear * - hs2007111; omega)
      have A2007119 := loc2t (s 0 + q)
      have w2007120 := Wc (s 0) (s 0 + q) (by ring)
      have w2007121 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      exfalso; (have hR := rT_6_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007119 (by clear * - m7 m8 m9 hlast hs2006668; omega) (by clear * - hq1 m0 hs2007111; omega); clear * - j0 j2 j4 j5 j6 k2 p2 p3 p4 p5 p6 p7 g4 g5 g6 w2006667 l2007107 w2007109 w2007110 l2007117 l2007118 w2007121 hR; omega)
  ·
    have l2007122 := L3 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - m3 hs2006668; omega)
    have l2007123 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs2006668; omega) (by clear * - hs2006668; omega)
    have A2007124 := loc2t (s 3 + q)
    have w2007125 := Wc (s 3) (s 3 + q) (by ring)
    have w2007126 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007124 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2006668; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2007126 hR; omega); (next => clear * - j3 g3 w2007126 hR; omega); (next => clear * - j5 j6 p3 p5 p6 p7 g5 g6 w2006667 l2007123 w2007126 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2007125 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2007125 hR; omega); (next => clear * - j3 j6 p6 g3 g6 w2007125 w2007126 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2007125 hR; omega))
  ·
    have l2007127 := L5 (1) (s 7 + q) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
    have l2007128 := L5 (1) (s 7 + q - 1) (by clear * - hs2006668; omega) (by clear * - hs2006668; omega)
    have A2007129 := loc2t (s 3 + q)
    have w2007130 := Wc (s 3) (s 3 + q) (by ring)
    have w2007131 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007129 (by clear * - m0 m1 m2 m7 m8 m9 hlast hs2006668; omega) (by clear * - hq1 m3 m4 hs2006668; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w2007130 hR; omega); (next => clear * - j4 j5 p4 p5 p7 g4 g5 w2006667 l2007128 w2007130 hR; omega); (next => clear * - j4 j5 p4 p5 p7 g4 g5 w2006667 l2007128 w2007130 hR; omega))
theorem sub3005836 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3005837 := loc2t (s 0 + q)
  have w3005838 := Wc (s 0) (s 0 + q) (by ring)
  have w3005839 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3005840 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005837 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g7 g8 g9 w3005839 hR; omega); (next => clear * - j1 p1 g1 w3005838 hR; omega); (next => clear * - j1 p1 g1 w3005838 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k6 p3 p4 p5 p6 p7 p8 p9 p0 g3 g7 g8 g9 w3005838 w3005839 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3005838 w3005839 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3005838 w3005839 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k5 k6 p5 p6 p7 p8 p9 p0 g7 g8 g9 w3005838 w3005839 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 j9 k6 p6 p7 p8 p9 p0 g7 g8 g9 w3005838 w3005839 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3005839 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3005838 w3005839 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3005839 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3005838 w3005839 hR; omega); (next => clear * - j9 p9 p0 g9 w3005839 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g7 g8 g9 w3005838 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g7 g8 g9 w3005838 hR; omega)
  clear A3005837
  rcases hs3005840 with hs3005840 | hs3005840 | hs3005840 | hs3005840
  ·
    have l3005841 := L2 (0) (s 0 + q) (by clear * - hs3005840; omega) (by clear * - m2 hs3005840; omega)
    have l3005842 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005840; omega) (by clear * - hs3005840; omega)
    have A3005843 := loc2t (s 7 + q)
    have w3005844 := Wc (s 7) (s 7 + q) (by ring)
    have w3005845 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3005846 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005843 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3005840; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3005845 hR; omega); (next => clear * - j7 g7 w3005845 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3005845 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3005845 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3005844 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w3005844 w3005845 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3005839 l3005842 w3005844 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3005839 l3005842 w3005844 hR; omega)
    clear A3005843
    have l3005847 := L0 (1) (s 7 + q) (by clear * - hs3005846; omega) (by clear * - hs3005846; omega)
    have l3005848 := L0 (1) (s 7 + q - 1) (by clear * - hs3005846; omega) (by clear * - hs3005846; omega)
    have A3005849 := loc2t (s 3 + q)
    have w3005850 := Wc (s 3) (s 3 + q) (by ring)
    have w3005851 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3005852 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_8_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005849 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 m6 hs3005846; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w3005851 hR; omega); (next => clear * - j3 g3 w3005851 hR; omega); (next => clear * - j5 j6 p3 p5 p6 p7 g5 g6 w3005838 l3005841 w3005845 l3005848 w3005851 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w3005850 w3005851 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w3005850 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005850 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005850 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w3005844 w3005845 l3005847 l3005848 w3005850 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w3005838 l3005841 w3005845 l3005848 w3005850 w3005851 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w3005838 l3005841 w3005845 l3005848 w3005850 w3005851 hR; omega); (next => clear * - j7 j8 p3 p8 g7 g8 w3005838 l3005841 w3005845 l3005848 w3005851 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w3005838 l3005841 w3005845 l3005848 w3005850 w3005851 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w3005850 w3005851 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w3005845 l3005848 w3005850 hR; omega)
    clear A3005849
    have l3005853 := L8 (0) (s 3 + q) (by clear * - hs3005852; omega) (by clear * - m8 hs3005852; omega)
    have l3005854 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs3005852; omega) (by clear * - hs3005852; omega)
    have A3005855 := loc2t (s 1 + q)
    have w3005856 := Wc (s 1) (s 1 + q) (by ring)
    have w3005857 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3005858 : s 1 + q = (s 3 + 0 * K) := by have hR := rT_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005855 (by clear * - hs3005840 hs3005846; omega) (by clear * - m1 m2 hs3005852; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 j9 p4 p5 p6 p7 p9 p0 g4 g5 g6 g9 w3005838 w3005839 l3005841 l3005842 w3005845 l3005848 w3005850 l3005853 w3005856 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 p7 g4 g5 g6 w3005845 l3005848 w3005857 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w3005856 w3005857 hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w3005845 l3005848 w3005857 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w3005856 w3005857 hR; omega); (next => clear * - j4 j5 j9 p4 p5 p9 p0 g4 g5 g9 w3005839 l3005842 w3005850 l3005853 w3005856 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w3005856 w3005857 hR; omega); (next => clear * - j2 j7 p2 p3 p7 g2 g7 w3005851 l3005854 w3005856 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3005839 l3005842 w3005856 hR; omega); (next => clear * - j4 j5 j6 j9 p3 p4 p5 p6 p7 p9 p0 g4 g5 g6 g9 w3005838 w3005839 l3005841 l3005842 w3005845 l3005848 w3005850 w3005851 l3005853 l3005854 w3005856 hR; omega)
    clear A3005855
    have l3005859 := L3 (0) (s 1 + q) (by clear * - hs3005858; omega) (by clear * - m3 hs3005858; omega)
    have l3005860 := L2 (0) (s 1 + q - 1) (by clear * - hs3005840 hs3005846; omega) (by clear * - hs3005858; omega)
    have A3005861 := loc2t (s 2 + q)
    have w3005862 := Wc (s 2) (s 2 + q) (by ring)
    have w3005863 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005861 (by clear * - hA m8 m9 hlast hs3005840 hs3005846 hs3005852 hs3005858; omega) (by clear * - m2 hs3005852; omega); clear * - j4 j5 j6 p2 p3 p4 p5 p6 p7 g4 g5 g6 w3005838 l3005841 w3005845 l3005848 w3005851 l3005854 w3005856 l3005859 w3005863 hR; omega)
  ·
    have l3005864 := L4 (0) (s 0 + q) (by clear * - hs3005840; omega) (by clear * - m4 hs3005840; omega)
    have l3005865 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3005840; omega) (by clear * - hs3005840; omega)
    have A3005866 := loc2t (s 7 + q)
    have w3005867 := Wc (s 7) (s 7 + q) (by ring)
    have w3005868 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3005869 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_16_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005866 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3005840; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3005868 hR; omega); (next => clear * - j7 g7 w3005868 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3005868 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3005868 hR; omega); (next => clear * - j0 j5 j6 p5 p6 p7 p0 g0 g5 g6 w3005838 l3005864 w3005868 hR; omega); (next => clear * - j0 j5 j6 p5 p6 p7 p0 g0 g5 g6 w3005838 l3005864 w3005868 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w3005838 l3005864 w3005868 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w3005838 l3005864 w3005868 hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 p7 g1 g5 g6 w3005838 l3005864 w3005868 hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 p7 g1 g5 g6 w3005838 l3005864 w3005868 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3005839 l3005865 w3005867 hR; omega); (next => clear * - j0 j1 j2 j3 j5 j6 k2 p1 p2 p3 p5 p6 p7 g1 g3 g5 g6 w3005838 w3005839 l3005864 l3005865 w3005868 hR; omega)
    clear A3005866
    have l3005870 := L2 (1) (s 7 + q) (by clear * - hs3005869; omega) (by clear * - hs3005869; omega)
    have l3005871 := L2 (1) (s 7 + q - 1) (by clear * - hs3005869; omega) (by clear * - hs3005869; omega)
    have A3005872 := loc2t (s 1 + q)
    have w3005873 := Wc (s 1) (s 1 + q) (by ring)
    have w3005874 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3005875 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005872 (by clear * - m0 hs3005840; omega) (by clear * - hq1 m1 hs3005869; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w3005838 l3005864 w3005873 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w3005838 l3005864 w3005873 hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 g1 g5 g6 w3005838 l3005864 w3005873 hR; omega); (next => clear * - j5 j6 p1 p5 p6 g5 g6 w3005838 l3005864 w3005874 hR; omega)
    clear A3005872
    have l3005876 := L4 (0) (s 1 + q) (by clear * - hs3005875; omega) (by clear * - hs3005875; omega)
    have l3005877 := L4 (0) (s 1 + q - 1) (by clear * - hs3005875; omega) (by clear * - hs3005875; omega)
    have A3005878 := loc2t (s 2 + q)
    have w3005879 := Wc (s 2) (s 2 + q) (by ring)
    have w3005880 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3005881 : s 2 + q = (s 5 + 0 * K) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005878 (by clear * - m1 hs3005875; omega) (by clear * - hq1 hs3005869; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w3005868 l3005871 w3005879 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p1 p2 p5 g1 g5 w3005838 l3005864 w3005880 hR; omega); (next => clear * - j1 j5 p1 p2 p5 g1 g5 w3005838 l3005864 w3005880 hR; omega); (next => clear * - j5 j6 p2 p5 p6 g5 g6 w3005873 l3005876 w3005880 hR; omega)
    clear A3005878
    have l3005882 := L5 (0) (s 2 + q) (by clear * - hs3005881; omega) (by clear * - m5 hs3005881; omega)
    have l3005883 := L4 (0) (s 2 + q - 1) (by clear * - m1 hs3005875; omega) (by clear * - hs3005881; omega)
    have A3005884 := loc2t (s 3 + q)
    have w3005885 := Wc (s 3) (s 3 + q) (by ring)
    have w3005886 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3005887 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005884 (by clear * - hs3005869 hs3005881; omega) (by clear * - hq1 m3 hs3005840; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p5 g1 g3 g5 w3005838 w3005839 l3005864 l3005865 w3005885 hR; omega); (next => clear * - j0 j5 j6 p5 p6 g0 g5 g6 w3005838 w3005839 l3005864 l3005865 w3005885 hR; omega); (next => clear * - j0 j5 j6 p5 p6 g0 g5 g6 w3005838 w3005839 l3005864 l3005865 w3005885 hR; omega); (next => clear * - j0 j1 j2 j5 j6 k2 p1 p2 p5 p6 p7 g1 g5 g6 w3005838 w3005839 l3005864 l3005865 w3005867 w3005868 l3005870 l3005871 w3005885 hR; omega); (next => clear * - j0 j1 j2 j5 j6 k2 p1 p2 p5 p6 p7 g1 g5 g6 w3005838 w3005839 l3005864 l3005865 w3005867 w3005868 l3005870 l3005871 w3005885 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j5 j6 k2 p1 p2 p3 p5 p6 p7 g1 g5 g6 w3005838 w3005839 l3005864 l3005865 w3005868 l3005871 w3005885 w3005886 hR; omega); (next => clear * - j7 j8 p3 p8 g7 g8 w3005868 l3005871 w3005886 hR; omega); (next => clear * - j0 j5 j6 p3 p5 p6 p7 p0 g0 g5 g6 w3005838 l3005864 w3005868 l3005871 w3005886 hR; omega)
    clear A3005884
    have l3005888 := L8 (0) (s 3 + q) (by clear * - hs3005887; omega) (by clear * - m8 hs3005887; omega)
    have l3005889 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs3005887; omega) (by clear * - hs3005887; omega)
    have A3005890 := loc2t (s 4 + q)
    have w3005891 := Wc (s 4) (s 4 + q) (by ring)
    have w3005892 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3005893 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005890 (by clear * - m3 hs3005887; omega) (by clear * - hq1 hs3005840; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j5 j6 k2 p1 p2 p5 p6 p7 p0 g1 g5 g6 w3005838 l3005864 w3005868 l3005871 w3005891 hR; omega); (next => clear * - j0 j1 j2 j5 j6 k2 p1 p2 p5 p6 p7 p0 g1 g5 g6 w3005838 l3005864 w3005868 l3005871 w3005891 hR; omega)
    clear A3005890
    have l3005894 := L8 (0) (s 4 + q) (by clear * - hs3005893; omega) (by clear * - hs3005893; omega)
    have l3005895 := L8 (0) (s 4 + q - 1) (by clear * - hs3005893; omega) (by clear * - hs3005893; omega)
    have A3005896 := loc2t (s 5 + q)
    have w3005897 := Wc (s 5) (s 5 + q) (by ring)
    have w3005898 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3005899 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005896 (by clear * - m4 hs3005893; omega) (by clear * - hq1 hs3005881; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p5 g1 g3 g5 w3005838 w3005839 l3005864 l3005865 w3005885 l3005888 w3005897 hR; omega); (next => clear * - j0 j5 p5 p0 g0 g5 w3005838 l3005864 w3005897 hR; omega); (next => clear * - j0 j5 p5 p0 g0 g5 w3005838 l3005864 w3005897 hR; omega); (next => clear * - j0 j1 j2 j5 j6 k2 p1 p2 p5 p6 p7 p0 g1 g5 g6 w3005838 l3005864 w3005868 l3005871 w3005898 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w3005838 l3005864 w3005897 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w3005838 l3005864 w3005897 hR; omega)
    clear A3005896
    have l3005900 := L0 (1) (s 5 + q) (by clear * - hs3005899; omega) (by clear * - hs3005899; omega)
    have l3005901 := L0 (1) (s 5 + q - 1) (by clear * - hs3005899; omega) (by clear * - hs3005899; omega)
    have A3005902 := loc2t (s 6 + q)
    have w3005903 := Wc (s 6) (s 6 + q) (by ring)
    have w3005904 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3005905 : ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005902 (by clear * - m5 hs3005899; omega) (by clear * - m6 hs3005869; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w3005838 l3005864 w3005903 hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 g1 g5 g6 w3005838 l3005864 w3005903 hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w3005838 l3005864 w3005904 hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w3005838 l3005864 w3005904 hR; omega); (next => clear * - hR; omega)
    clear A3005902
    have l3005906 := L2 (1) (s 6 + q) (by clear * - hs3005905; omega) (by clear * - hs3005905; omega)
    have l3005907 := L2 (1) (s 6 + q - 1) (by clear * - hs3005905; omega) (by clear * - hs3005905; omega)
    have A3005908 := loc2t (s 8 + q)
    have w3005909 := Wc (s 8) (s 8 + q) (by ring)
    have w3005910 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_26_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005908 (by clear * - m6 m7 hs3005905; omega) (by clear * - hs3005875 hs3005887 hs3005899; omega); clear * - j0 j1 j2 j5 j6 k2 p1 p2 p5 p6 p7 g1 g5 g6 w3005838 w3005839 l3005864 l3005865 w3005868 l3005871 w3005885 l3005888 w3005909 hR; omega)
  ·
    have l3005911 := L5 (0) (s 0 + q) (by clear * - hs3005840; omega) (by clear * - m5 hs3005840; omega)
    have l3005912 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3005840; omega) (by clear * - hs3005840; omega)
    have A3005913 := loc2t (s 4 + q)
    have w3005914 := Wc (s 4) (s 4 + q) (by ring)
    have w3005915 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3005916 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005913 (by clear * - m0 m1 m2 m3 hs3005840; omega) (by clear * - hq1 m4 hs3005840; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p5 g4 g5 w3005915 hR; omega); (next => clear * - j4 j5 p5 g4 g5 w3005915 hR; omega); (next => clear * - j0 j1 j2 j3 j6 k2 p1 p2 p3 p4 p6 g1 g3 g6 w3005838 w3005839 l3005911 l3005912 w3005914 w3005915 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 k2 p1 p2 p3 p4 p6 g1 g3 g4 g6 w3005838 w3005839 l3005911 l3005912 w3005915 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3005839 l3005912 w3005914 hR; omega); (next => clear * - j4 j8 p8 g4 g8 w3005914 w3005915 hR; omega); (next => clear * - j4 j9 p9 p0 g4 g9 w3005839 l3005912 w3005915 hR; omega); (next => clear * - j4 j9 p9 p0 g4 g9 w3005839 l3005912 w3005915 hR; omega); (next => clear * - hR; omega)
    clear A3005913
    have l3005917 := L9 (0) (s 4 + q) (by clear * - hs3005916; omega) (by clear * - hs3005916; omega)
    have l3005918 := L9 (0) (s 4 + q - 1) (by clear * - hs3005916; omega) (by clear * - hs3005916; omega)
    have A3005919 := loc2t (s 5 + q)
    have w3005920 := Wc (s 5) (s 5 + q) (by ring)
    have w3005921 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005919 (by clear * - m4 hs3005916; omega) (by clear * - hq1 hs3005840; omega); clear * - j4 j5 p5 g4 g5 w3005915 l3005918 w3005920 hR; omega)
  ·
    have l3005922 := L6 (0) (s 0 + q) (by clear * - hs3005840; omega) (by clear * - m6 hs3005840; omega)
    have l3005923 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3005840; omega) (by clear * - hs3005840; omega)
    have A3005924 := loc2t (s 3 + q)
    have w3005925 := Wc (s 3) (s 3 + q) (by ring)
    have w3005926 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005924 (by clear * - m0 m1 m2 hs3005840; omega) (by clear * - hq1 m3 m4 m5 hs3005840; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 p4 p5 g0 g4 g5 w3005838 w3005839 l3005922 l3005923 w3005925 hR; omega); (next => clear * - j4 j5 j8 j9 p4 p5 p8 p9 p0 g4 g5 g8 g9 w3005839 l3005923 w3005925 hR; omega); (next => clear * - j4 j5 j8 j9 p4 p5 p8 p9 p0 g4 g5 g8 g9 w3005839 l3005923 w3005925 hR; omega); (next => clear * - j4 j5 j9 p4 p5 p9 p0 g4 g5 g9 w3005839 l3005923 w3005925 hR; omega); (next => clear * - j4 j5 j9 p4 p5 p9 p0 g4 g5 g9 w3005839 l3005923 w3005925 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w3005839 l3005923 w3005925 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w3005839 l3005923 w3005925 hR; omega))
theorem sub2868 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2869 := loc2t (s 6 + q)
  have w2870 := Wc (s 6) (s 6 + q) (by ring)
  have w2871 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs2872 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) ∨ s 6 + q = (s 3 + 1 * K) ∨ ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by have hR := rT_14_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2869 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w2871 hR; omega); (next => clear * - j6 g6 w2871 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w2870 w2871 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2870 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w2870 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w2870 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w2870 w2871 hR; omega); (next => clear * - j0 j7 j8 j9 p7 p8 p9 p0 g0 g7 g8 g9 w2870 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j6 p2 g2 g6 w2870 w2871 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2871 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2871 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 p6 g6 w2870 hR; omega); (next => clear * - j6 p6 g6 w2870 hR; omega)
  clear A2869
  rcases hs2872 with hs2872 | hs2872 | hs2872 | hs2872 | hs2872 | hs2872
  ·
    have l2873 := L7 (0) (s 6 + q) (by clear * - hs2872; omega) (by clear * - hs2872; omega)
    have l2874 := L7 (0) (s 6 + q - 1) (by clear * - hs2872; omega) (by clear * - hs2872; omega)
    have A2875 := loc2t (s 1 + q)
    have w2876 := Wc (s 1) (s 1 + q) (by ring)
    have w2877 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2878 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2875 (by clear * - hq1 hq2; omega) (by clear * - m1 m2 m3 m4 m5 hs2872; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2877 hR; omega); (next => clear * - j1 g1 w2877 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j4 j5 j8 j9 k2 p1 p2 p4 p5 p6 p8 p9 p0 g4 g5 g8 g9 w2871 l2874 w2876 w2877 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j8 j9 k2 p1 p2 p3 p4 p5 p6 p8 p9 p0 g1 g3 g4 g5 g8 g9 w2871 l2874 w2877 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2876 w2877 hR; omega); (next => clear * - j0 j5 j8 j9 p1 p5 p6 p8 p9 p0 g0 g5 g8 g9 w2871 l2874 w2877 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2876 w2877 hR; omega); (next => clear * - j0 j8 j9 p1 p6 p8 p9 p0 g0 g8 g9 w2871 l2874 w2877 hR; omega); (next => clear * - j0 j8 j9 p1 p6 p8 p9 p0 g0 g8 g9 w2871 l2874 w2877 hR; omega); (next => clear * - j0 j6 j8 j9 p1 p8 p9 p0 g0 g6 g8 g9 w2871 l2874 w2877 hR; omega); (next => clear * - j1 j6 g1 g6 w2871 l2874 w2876 w2877 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2877 hR; omega)
    clear A2875
    have l2879 := L2 (0) (s 1 + q) (by clear * - hs2878; omega) (by clear * - hs2878; omega)
    have l2880 := L2 (0) (s 1 + q - 1) (by clear * - hs2878; omega) (by clear * - hs2878; omega)
    have A2881 := loc2t (s 2 + q)
    have w2882 := Wc (s 2) (s 2 + q) (by ring)
    have w2883 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2884 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by have hR := rT_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2881 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 hs2872 hs2878; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w2882 hR; omega); (next => clear * - j3 p3 g3 w2882 hR; omega); (next => clear * - j0 j5 j8 j9 p1 p5 p6 p8 p9 p0 g0 g5 g8 g9 w2871 l2874 w2877 l2880 w2882 hR; omega); (next => clear * - j0 j5 j8 j9 p1 p5 p6 p8 p9 p0 g0 g5 g8 g9 w2871 l2874 w2877 l2880 w2882 hR; omega); (next => clear * - j0 j5 j8 j9 p1 p2 p5 p6 p8 p9 p0 g0 g5 g8 g9 w2871 l2874 w2876 w2877 l2879 l2880 w2883 hR; omega); (next => clear * - j0 j8 j9 p1 p6 p8 p9 p0 g0 g8 g9 w2871 l2874 w2877 l2880 w2882 hR; omega); (next => clear * - j1 j6 p2 p6 g1 g6 w2877 l2880 w2882 w2883 hR; omega); (next => clear * - j0 j6 j8 j9 p1 p8 p9 p0 g0 g6 g8 g9 w2871 l2874 w2877 l2880 w2882 hR; omega); (next => clear * - j0 j6 j8 j9 p1 p2 p8 p9 p0 g0 g6 g8 g9 w2871 l2874 w2876 w2877 l2879 l2880 w2883 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2877 l2880 w2882 hR; omega)
    clear A2881
    have l2885 := L2 (0) (s 2 + q) (by clear * - hs2884; omega) (by clear * - hs2884; omega)
    have l2886 := L2 (0) (s 2 + q - 1) (by clear * - hs2884; omega) (by clear * - hs2884; omega)
    have A2887 := loc2t (s 0 + q)
    have w2888 := Wc (s 0) (s 0 + q) (by ring)
    have w2889 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2890 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m4 m5 m8 m9 hlast hs2872 hs2884; omega
    clear A2887
    have l2891 := L2 (0) (s 0 + q) (by clear * - hs2890; omega) (by clear * - hs2890; omega)
    have l2892 := L2 (0) (s 0 + q - 1) (by clear * - hs2890; omega) (by clear * - hs2890; omega)
    have A2893 := loc2t (s 3 + q)
    have w2894 := Wc (s 3) (s 3 + q) (by ring)
    have w2895 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2893 (by clear * - hA m0 m1 m8 m9 hlast hs2872 hs2884; omega) (by clear * - m3 m4 m5 hs2872; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j4 j5 j8 j9 p1 p3 p4 p5 p6 p8 p9 p0 g0 g4 g5 g8 g9 w2871 l2874 w2877 l2880 w2894 w2895 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2871 l2874 w2894 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2871 l2874 w2894 hR; omega))
  ·
    have l2896 := L1 (1) (s 6 + q) (by clear * - hs2872; omega) (by clear * - m1 hs2872; omega)
    have l2897 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs2872; omega) (by clear * - hs2872; omega)
    have A2898 := loc2t (s 1 + q)
    have w2899 := Wc (s 1) (s 1 + q) (by ring)
    have w2900 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_4_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2898 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2872; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2900 hR; omega); (next => clear * - j1 g1 w2900 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g8 g9 w2870 l2896 w2899 w2900 hR; omega); (next => clear * - j0 j2 j7 j8 j9 k2 p1 p2 p7 p8 p9 p0 g7 g8 g9 w2870 l2896 w2900 hR; omega); (next => clear * - j4 j5 p1 p4 p5 p6 g4 g5 w2871 l2897 w2900 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2899 w2900 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g8 g9 w2870 l2896 w2899 w2900 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2899 w2900 hR; omega); (next => clear * - j0 j7 j8 j9 p6 p7 p8 p9 p0 g0 g7 g8 g9 w2870 w2871 l2896 l2897 w2899 hR; omega))
  ·
    have l2901 := L1 (1) (s 6 + q) (by clear * - hs2872; omega) (by clear * - hs2872; omega)
    have l2902 := L1 (1) (s 6 + q - 1) (by clear * - hs2872; omega) (by clear * - hs2872; omega)
    have A2903 := loc2t (s 0 + q)
    have w2904 := Wc (s 0) (s 0 + q) (by ring)
    have w2905 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_4_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2903 (by clear * - m6 m7 m8 m9 hlast hs2872; omega) (by clear * - hq1 m0 hs2872; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w2904 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w2870 l2901 w2905 hR; omega); (next => clear * - j0 j2 j7 j8 j9 k2 p2 p7 p8 p9 p0 g7 g8 g9 w2870 l2901 w2904 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2904 w2905 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2904 w2905 hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w2871 l2902 w2904 hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w2871 l2902 w2904 hR; omega); (next => clear * - j0 j7 j8 j9 p6 p7 p8 p9 p0 g0 g7 g8 g9 w2870 w2871 l2901 l2902 w2904 hR; omega); (next => clear * - j0 j7 j8 j9 p6 p7 p8 p9 p0 g0 g7 g8 g9 w2870 w2871 l2901 l2902 w2904 hR; omega))
  ·
    have l2906 := L2 (1) (s 6 + q) (by clear * - hs2872; omega) (by clear * - hs2872; omega)
    have l2907 := L2 (1) (s 6 + q - 1) (by clear * - hs2872; omega) (by clear * - hs2872; omega)
    have A2908 := loc2t (s 0 + q)
    have w2909 := Wc (s 0) (s 0 + q) (by ring)
    have w2910 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2908 (by clear * - m6 m7 m8 m9 hlast hs2872; omega) (by clear * - hq1 m0 m1 hs2872; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j7 j8 j9 p7 p8 p9 p0 g0 g7 g8 g9 w2870 l2906 w2909 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2909 w2910 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2909 w2910 hR; omega); (next => clear * - j3 j7 j8 j9 p3 p7 p8 p9 p0 g3 g7 g8 g9 w2870 l2906 w2910 hR; omega); (next => clear * - j0 j3 j4 j7 j8 j9 k4 p3 p4 p7 p8 p9 p0 g3 g7 g8 g9 w2870 l2906 w2909 hR; omega); (next => clear * - j0 j7 j8 j9 p6 p7 p8 p9 p0 g0 g7 g8 g9 w2870 w2871 l2906 l2907 w2909 hR; omega); (next => clear * - j0 j7 j8 j9 p6 p7 p8 p9 p0 g0 g7 g8 g9 w2870 w2871 l2906 l2907 w2909 hR; omega))
  ·
    have l2911 := L3 (1) (s 6 + q) (by clear * - hs2872; omega) (by clear * - m3 hs2872; omega)
    have l2912 := L2 (1) (s 6 + q - 1) (by clear * - m2 hs2872; omega) (by clear * - hs2872; omega)
    have A2913 := loc2t (s 0 + q)
    have w2914 := Wc (s 0) (s 0 + q) (by ring)
    have w2915 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2916 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2913 (by clear * - m6 m7 m8 m9 hlast hs2872; omega) (by clear * - hq1 m0 m1 m2 hs2872; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2914 w2915 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w2870 l2911 w2915 hR; omega); (next => clear * - j0 j4 j7 j8 j9 k4 p4 p7 p8 p9 p0 g7 g8 g9 w2870 l2911 w2914 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j7 j8 j9 k4 k5 p4 p5 p7 p8 p9 p0 g7 g8 g9 w2870 l2911 w2914 w2915 hR; omega)
    clear A2913
    have l2917 := L5 (0) (s 0 + q) (by clear * - hs2916; omega) (by clear * - hq1 m0 m1 m2 hs2872; omega)
    have l2918 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs2916; omega) (by clear * - hs2916; omega)
    have A2919 := loc2t (s 1 + q)
    have w2920 := Wc (s 1) (s 1 + q) (by ring)
    have w2921 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2922 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 hs2872 hs2916; omega
    clear A2919
    have l2923 := L5 (0) (s 1 + q) (by clear * - hs2922; omega) (by clear * - hs2922; omega)
    have l2924 := L5 (0) (s 1 + q - 1) (by clear * - hs2922; omega) (by clear * - hs2922; omega)
    have A2925 := loc2t (s 2 + q)
    have w2926 := Wc (s 2) (s 2 + q) (by ring)
    have w2927 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2928 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hq1 m1 m2 hs2872 hs2922; omega
    clear A2925
    have l2929 := L5 (0) (s 2 + q) (by clear * - hs2928; omega) (by clear * - hs2928; omega)
    have l2930 := L5 (0) (s 2 + q - 1) (by clear * - hs2928; omega) (by clear * - hs2928; omega)
    have A2931 := loc2t (s 3 + q)
    have w2932 := Wc (s 3) (s 3 + q) (by ring)
    have w2933 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2931 (by clear * - m1 m2 hs2922; omega) (by clear * - hq1 hs2872; omega); clear * - j4 j5 p4 p5 g4 g5 w2932 hR; omega)
  ·
    have l2934 := L4 (1) (s 6 + q) (by clear * - hs2872; omega) (by clear * - hs2872; omega)
    have l2935 := L4 (1) (s 6 + q - 1) (by clear * - hs2872; omega) (by clear * - hs2872; omega)
    have A2936 := loc2t (s 0 + q)
    have w2937 := Wc (s 0) (s 0 + q) (by ring)
    have w2938 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2936 (by clear * - m6 m7 m8 m9 hlast hs2872; omega) (by clear * - hq1 m0 m1 m2 m3 hs2872; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j7 j8 j9 p7 p8 p9 p0 g0 g7 g8 g9 w2870 l2934 w2937 hR; omega); (next => clear * - j0 j7 j8 j9 p6 p7 p8 p9 p0 g0 g7 g8 g9 w2870 w2871 l2934 l2935 w2937 hR; omega); (next => clear * - j0 j7 j8 j9 p6 p7 p8 p9 p0 g0 g7 g8 g9 w2870 w2871 l2934 l2935 w2937 hR; omega))
theorem sub1013130 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012972 : s 6 + q = (s 9 + 0 * K))
    (hs1012996 : s 9 - q = (s 6 + 0 * K))
    (hs1013003 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)))
    (hs1013055 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)))
    (hs1013062 : ((s 4 + 0 * K) < s 7 - q ∧ s 7 - q < (s 5 + 0 * K)))
    (hs1013069 : s 5 + q = (s 8 + 0 * K))
    (hs1013127 : s 8 - q = (s 5 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1012990 := L9 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m9 hlast hs1012972; omega)
  have l1012991 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1012994 := Wc (s 9 - q) (s 9) (by ring)
  have w1012995 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1012997 := L6 (0) (s 9 - q) (by clear * - hs1012972; omega) (by clear * - m6 hs1012972; omega)
  have l1012998 := L5 (0) (s 9 - q - 1) (by clear * - m5 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1013001 := Wc (s 3) (s 3 + q) (by ring)
  have w1013002 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1013049 := L6 (0) (s 3 + q) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have l1013050 := L6 (0) (s 3 + q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have w1013053 := Wc (s 4) (s 4 + q) (by ring)
  have w1013054 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1013056 := L6 (0) (s 4 + q) (by clear * - hs1013055; omega) (by clear * - hs1013055; omega)
  have l1013057 := L6 (0) (s 4 + q - 1) (by clear * - hs1013055; omega) (by clear * - hs1013055; omega)
  have w1013060 := Wc (s 7 - q) (s 7) (by ring)
  have w1013061 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1013063 := L4 (0) (s 7 - q) (by clear * - hs1013055; omega) (by clear * - hs1013062; omega)
  have l1013064 := L4 (0) (s 7 - q - 1) (by clear * - hs1013055; omega) (by clear * - hs1013062; omega)
  have w1013067 := Wc (s 5) (s 5 + q) (by ring)
  have w1013068 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1013121 := L8 (0) (s 5 + q) (by clear * - hs1013069; omega) (by clear * - m5 hs1012972; omega)
  have l1013122 := L7 (0) (s 5 + q - 1) (by clear * - hs1013062; omega) (by clear * - hs1013069; omega)
  have w1013125 := Wc (s 8 - q) (s 8) (by ring)
  have w1013126 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1013128 := L5 (0) (s 8 - q) (by clear * - hs1013069; omega) (by clear * - m8 hs1012972; omega)
  have l1013129 := L4 (0) (s 8 - q - 1) (by clear * - m7 hs1013055; omega) (by clear * - hs1013069; omega)
  have A1013131 := loc2t (s 8 + q)
  have w1013132 := Wc (s 8) (s 8 + q) (by ring)
  have w1013133 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs1013134 : s 8 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by have hR := rT_20_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013131 (by clear * - m7 hs1012972 hs1013003; omega) (by clear * - hq1 hs1013069; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 p7 p8 g7 g8 w1012970 l1012990 w1013132 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013132 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013132 hR; omega); (next => clear * - j2 j7 p2 p3 p7 p8 g2 g7 w1013002 l1013050 w1013133 hR; omega); (next => clear * - j7 j8 p3 p7 p8 g7 g8 w1013002 l1013050 w1013132 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1012991 w1013132 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1012991 w1013132 hR; omega); (next => clear * - j3 j7 p7 p8 g3 g7 w1013002 l1013050 w1013133 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1013053 l1013056 w1013132 hR; omega)
  clear A1013131
  rcases hs1013134 with hs1013134 | hs1013134
  ·
    have l1013135 := L0 (1) (s 8 + q) (by clear * - hs1013134; omega) (by clear * - m0 hs1013134; omega)
    have l1013136 := L9 (0) (s 8 + q - 1) (by clear * - m7 hs1012972 hs1013003; omega) (by clear * - hs1013134; omega)
    have A1013137 := loc2t (s 0 + q)
    have w1013138 := Wc (s 0) (s 0 + q) (by ring)
    have w1013139 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013140 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013137 (by clear * - hA m0 m1 m2 m3 m7 hs1013055 hs1013069 hs1013134; omega) (by clear * - m0 m1 m2 m3 hs1013055; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p4 p5 g0 g4 g5 w1013001 l1013049 w1013138 w1013139 hR; omega); (next => clear * - j0 j7 p7 p8 p0 g0 g7 w1013133 l1013136 w1013138 hR; omega)
    clear A1013137
    have l1013141 := L5 (0) (s 0 + q) (by clear * - hs1013140; omega) (by clear * - hs1013140; omega)
    have l1013142 := L5 (0) (s 0 + q - 1) (by clear * - hs1013140; omega) (by clear * - hs1013140; omega)
    have A1013143 := loc2t (s 1 + q)
    have w1013144 := Wc (s 1) (s 1 + q) (by ring)
    have w1013145 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1013146 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013143 (by clear * - m0 hs1013140; omega) (by clear * - m1 m2 m3 hs1013055; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013144 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p1 p4 p5 g0 g4 g5 w1013001 l1013049 w1013139 l1013142 w1013145 hR; omega)
    clear A1013143
    have l1013147 := L6 (0) (s 1 + q) (by clear * - hs1013146; omega) (by clear * - m1 m2 m3 hs1013055; omega)
    have l1013148 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs1013140; omega) (by clear * - hs1013146; omega)
    have A1013149 := loc2t (s 2 + q)
    have w1013150 := Wc (s 2) (s 2 + q) (by ring)
    have w1013151 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1013152 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 hs1013055 hs1013146; omega
    clear A1013149
    have l1013153 := L6 (0) (s 2 + q) (by clear * - hs1013152; omega) (by clear * - hs1013152; omega)
    have l1013154 := L6 (0) (s 2 + q - 1) (by clear * - hs1013152; omega) (by clear * - hs1013152; omega)
    have A1013155 := loc2t (s 7 + q)
    have w1013156 := Wc (s 7) (s 7 + q) (by ring)
    have w1013157 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1013158 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by clear * - m7 hs1012972 hs1013134 hs1013152; omega
    clear A1013155
    have l1013159 := L9 (0) (s 7 + q) (by clear * - hs1013158; omega) (by clear * - hs1013158; omega)
    have l1013160 := L9 (0) (s 7 + q - 1) (by clear * - hs1013158; omega) (by clear * - hs1013158; omega)
    have A1013161 := loc2t (s 9 + q)
    have w1013162 := Wc (s 9) (s 9 + q) (by ring)
    have w1013163 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013164 : ((s 5 + 1 * K) < s 9 + q ∧ s 9 + q < (s 6 + 1 * K)) := by have hR := rT_31_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013161 (by clear * - hA hs1012972 hs1013069 hs1013134 hs1013140; omega) (by clear * - hs1013140 hs1013158; omega); rcases hR with hR | hR; (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1013053 l1013056 w1013163 hR; omega); (next => clear * - hR; omega)
    clear A1013161
    have l1013165 := L5 (1) (s 9 + q) (by clear * - hs1013164; omega) (by clear * - hs1013164; omega)
    have l1013166 := L5 (1) (s 9 + q - 1) (by clear * - hs1013164; omega) (by clear * - hs1013164; omega)
    have A1013167 := loc2u (s 0 - q)
    have w1013168 := Wc (s 0 - q) (s 0) (by ring)
    have w1013169 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1013170 : s 0 - q = (s 8 - 1 * K) := by clear * - hs1013134; omega
    clear A1013167
    have l1013171 := L8 (-1) (s 0 - q) (by clear * - hs1013134; omega) (by clear * - m0 m1 m2 m3 m4 hs1013164; omega)
    have l1013172 := L7 (-1) (s 0 - q - 1) (by clear * - hs1013158; omega) (by clear * - hs1013134; omega)
    have A1013173 := loc2u (s 1 - q)
    have w1013174 := Wc (s 1 - q) (s 1) (by ring)
    have w1013175 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (have hR := rU_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013173 (by clear * - m0 hs1013134; omega) (by clear * - m1 m2 m3 m4 hs1013164; omega); clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013174 hR; omega)
  ·
    have l1013176 := L0 (1) (s 8 + q) (by clear * - hs1013134; omega) (by clear * - hs1013134; omega)
    have l1013177 := L0 (1) (s 8 + q - 1) (by clear * - hs1013134; omega) (by clear * - hs1013134; omega)
    have A1013178 := loc2t (s 1 + q)
    have w1013179 := Wc (s 1) (s 1 + q) (by ring)
    have w1013180 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1013181 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013178 (by clear * - hA m1 m2 m3 m7 hs1013055 hs1013069 hs1013134; omega) (by clear * - m1 m2 m3 hs1013055; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013179 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p1 p7 p8 g7 g8 w1013132 l1013176 w1013180 hR; omega)
    clear A1013178
    have l1013182 := L6 (0) (s 1 + q) (by clear * - hs1013181; omega) (by clear * - m1 m2 m3 hs1013055; omega)
    have l1013183 := L5 (0) (s 1 + q - 1) (by clear * - hA m1 m2 m3 m7 hs1013055 hs1013069 hs1013134; omega) (by clear * - hs1013181; omega)
    have A1013184 := loc2t (s 0 + q)
    have w1013185 := Wc (s 0) (s 0 + q) (by ring)
    have w1013186 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013187 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by clear * - hA m9 hlast hs1012972 hs1013069 hs1013134 hs1013181; omega
    clear A1013184
    have l1013188 := L5 (0) (s 0 + q) (by clear * - hs1013187; omega) (by clear * - hs1013187; omega)
    have l1013189 := L5 (0) (s 0 + q - 1) (by clear * - hs1013187; omega) (by clear * - hs1013187; omega)
    have A1013190 := loc2t (s 2 + q)
    have w1013191 := Wc (s 2) (s 2 + q) (by ring)
    have w1013192 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1013193 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 hs1013055 hs1013181; omega
    clear A1013190
    have l1013194 := L6 (0) (s 2 + q) (by clear * - hs1013193; omega) (by clear * - hs1013193; omega)
    have l1013195 := L6 (0) (s 2 + q - 1) (by clear * - hs1013193; omega) (by clear * - hs1013193; omega)
    have A1013196 := loc2t (s 9 + q)
    have w1013197 := Wc (s 9) (s 9 + q) (by ring)
    have w1013198 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013199 : ((s 5 + 1 * K) < s 9 + q ∧ s 9 + q < (s 6 + 1 * K)) := by have hR := rT_31_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013196 (by clear * - hA hs1012972 hs1013069 hs1013134 hs1013181; omega) (by clear * - m9 hlast hs1013187; omega); rcases hR with hR | hR; (next => clear * - j0 j5 j8 p5 p9 g0 g5 g8 w1013133 l1013177 w1013186 l1013189 w1013198 hR; omega); (next => clear * - hR; omega)
    clear A1013196
    have l1013200 := L5 (1) (s 9 + q) (by clear * - hs1013199; omega) (by clear * - hs1013199; omega)
    have l1013201 := L5 (1) (s 9 + q - 1) (by clear * - hs1013199; omega) (by clear * - hs1013199; omega)
    have A1013202 := loc2u (s 1 - q)
    have w1013203 := Wc (s 1 - q) (s 1) (by ring)
    have w1013204 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (have hR := rU_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013202 (by clear * - hs1013134; omega) (by clear * - m1 m2 m3 m4 hs1013199; omega); clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013203 hR; omega)

theorem sub1013123 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012972 : s 6 + q = (s 9 + 0 * K))
    (hs1012996 : s 9 - q = (s 6 + 0 * K))
    (hs1013003 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)))
    (hs1013055 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)))
    (hs1013062 : ((s 4 + 0 * K) < s 7 - q ∧ s 7 - q < (s 5 + 0 * K)))
    (hs1013069 : s 5 + q = (s 8 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1012990 := L9 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m9 hlast hs1012972; omega)
  have l1012991 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1012994 := Wc (s 9 - q) (s 9) (by ring)
  have w1012995 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1012997 := L6 (0) (s 9 - q) (by clear * - hs1012972; omega) (by clear * - m6 hs1012972; omega)
  have l1012998 := L5 (0) (s 9 - q - 1) (by clear * - m5 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1013001 := Wc (s 3) (s 3 + q) (by ring)
  have w1013002 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1013049 := L6 (0) (s 3 + q) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have l1013050 := L6 (0) (s 3 + q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have w1013053 := Wc (s 4) (s 4 + q) (by ring)
  have w1013054 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1013056 := L6 (0) (s 4 + q) (by clear * - hs1013055; omega) (by clear * - hs1013055; omega)
  have l1013057 := L6 (0) (s 4 + q - 1) (by clear * - hs1013055; omega) (by clear * - hs1013055; omega)
  have w1013060 := Wc (s 7 - q) (s 7) (by ring)
  have w1013061 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1013063 := L4 (0) (s 7 - q) (by clear * - hs1013055; omega) (by clear * - hs1013062; omega)
  have l1013064 := L4 (0) (s 7 - q - 1) (by clear * - hs1013055; omega) (by clear * - hs1013062; omega)
  have w1013067 := Wc (s 5) (s 5 + q) (by ring)
  have w1013068 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1013121 := L8 (0) (s 5 + q) (by clear * - hs1013069; omega) (by clear * - m5 hs1012972; omega)
  have l1013122 := L7 (0) (s 5 + q - 1) (by clear * - hs1013062; omega) (by clear * - hs1013069; omega)
  have A1013124 := loc2u (s 8 - q)
  have w1013125 := Wc (s 8 - q) (s 8) (by ring)
  have w1013126 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have hs1013127 : s 8 - q = (s 5 + 0 * K) := by clear * - hs1013069; omega
  clear A1013124
  have l1013128 := L5 (0) (s 8 - q) (by clear * - hs1013069; omega) (by clear * - m8 hs1012972; omega)
  have l1013129 := L4 (0) (s 8 - q - 1) (by clear * - m7 hs1013055; omega) (by clear * - hs1013069; omega)
  exact sub1013130 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012972 hs1012996 hs1013003 hs1013055 hs1013062 hs1013069 hs1013127

theorem sub1013065 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012972 : s 6 + q = (s 9 + 0 * K))
    (hs1012996 : s 9 - q = (s 6 + 0 * K))
    (hs1013003 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)))
    (hs1013055 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)))
    (hs1013062 : ((s 4 + 0 * K) < s 7 - q ∧ s 7 - q < (s 5 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1012990 := L9 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m9 hlast hs1012972; omega)
  have l1012991 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1012994 := Wc (s 9 - q) (s 9) (by ring)
  have w1012995 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1012997 := L6 (0) (s 9 - q) (by clear * - hs1012972; omega) (by clear * - m6 hs1012972; omega)
  have l1012998 := L5 (0) (s 9 - q - 1) (by clear * - m5 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1013001 := Wc (s 3) (s 3 + q) (by ring)
  have w1013002 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1013049 := L6 (0) (s 3 + q) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have l1013050 := L6 (0) (s 3 + q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have w1013053 := Wc (s 4) (s 4 + q) (by ring)
  have w1013054 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1013056 := L6 (0) (s 4 + q) (by clear * - hs1013055; omega) (by clear * - hs1013055; omega)
  have l1013057 := L6 (0) (s 4 + q - 1) (by clear * - hs1013055; omega) (by clear * - hs1013055; omega)
  have w1013060 := Wc (s 7 - q) (s 7) (by ring)
  have w1013061 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1013063 := L4 (0) (s 7 - q) (by clear * - hs1013055; omega) (by clear * - hs1013062; omega)
  have l1013064 := L4 (0) (s 7 - q - 1) (by clear * - hs1013055; omega) (by clear * - hs1013062; omega)
  have A1013066 := loc2t (s 5 + q)
  have w1013067 := Wc (s 5) (s 5 + q) (by ring)
  have w1013068 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs1013069 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) ∨ s 5 + q = (s 8 + 0 * K) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013066 (by clear * - hs1013062; omega) (by clear * - m5 hs1012972; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p5 p7 p8 g7 g8 w1013053 l1013056 w1013068 hR; omega)
  clear A1013066
  rcases hs1013069 with hs1013069 | hs1013069
  ·
    have l1013070 := L7 (0) (s 5 + q) (by clear * - hs1013062; omega) (by clear * - hs1013069; omega)
    have l1013071 := L7 (0) (s 5 + q - 1) (by clear * - hs1013062; omega) (by clear * - hs1013069; omega)
    have A1013072 := loc2u (s 8 - q)
    have w1013073 := Wc (s 8 - q) (s 8) (by ring)
    have w1013074 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs1013075 : ((s 5 + 0 * K) < s 8 - q ∧ s 8 - q < (s 6 + 0 * K)) := by clear * - m8 hs1012972 hs1013069; omega
    clear A1013072
    have l1013076 := L5 (0) (s 8 - q) (by clear * - hs1013069; omega) (by clear * - hs1013075; omega)
    have l1013077 := L5 (0) (s 8 - q - 1) (by clear * - hs1013069; omega) (by clear * - hs1013075; omega)
    have A1013078 := loc2t (s 9 + q)
    have w1013079 := Wc (s 9) (s 9 + q) (by ring)
    have w1013080 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013081 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) ∨ s 9 + q = (s 1 + 1 * K) ∨ ((s 5 + 1 * K) < s 9 + q ∧ s 9 + q < (s 6 + 1 * K)) := by have hR := rT_20_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013078 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012972; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j8 p4 p5 p8 p9 g4 g5 g8 w1012970 l1012990 w1013001 l1013049 w1013067 l1013070 w1013080 hR; omega); (next => clear * - j4 j5 j8 p4 p5 p8 p9 g4 g5 g8 w1012970 l1012990 w1013001 l1013049 w1013067 l1013070 w1013080 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 p9 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013080 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 p9 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013080 hR; omega); (next => clear * - j4 j5 j8 p3 p4 p5 p8 p9 g4 g5 g8 w1013001 w1013002 l1013049 l1013050 w1013067 l1013070 w1013080 hR; omega); (next => clear * - j4 j5 j8 p3 p4 p5 p8 p9 g4 g5 g8 w1013001 w1013002 l1013049 l1013050 w1013067 l1013070 w1013080 hR; omega); (next => clear * - j4 j5 p4 p5 p6 p9 g4 g5 w1012971 l1012991 w1013080 hR; omega); (next => clear * - j4 j5 p4 p5 p6 p9 g4 g5 w1012971 l1012991 w1013080 hR; omega); (next => clear * - j5 j8 p5 p8 p9 g5 g8 w1013067 l1013070 w1013080 hR; omega); (next => clear * - j5 j8 p5 p8 p9 g5 g8 w1013067 l1013070 w1013080 hR; omega); (next => clear * - hR; omega)
    clear A1013078
    rcases hs1013081 with hs1013081 | hs1013081 | hs1013081
    ·
      have l1013082 := L0 (1) (s 9 + q) (by clear * - hs1013081; omega) (by clear * - hs1013081; omega)
      have l1013083 := L0 (1) (s 9 + q - 1) (by clear * - hs1013081; omega) (by clear * - hs1013081; omega)
      have A1013084 := loc2t (s 1 + q)
      have w1013085 := Wc (s 1) (s 1 + q) (by ring)
      have w1013086 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013084 (by clear * - hA m8 hs1012972 hs1013055 hs1013069 hs1013081; omega) (by clear * - m1 m2 m3 hs1013055; omega); clear * - j4 j5 j8 p1 p4 p5 p8 p9 g4 g5 g8 w1013001 l1013049 w1013067 l1013070 w1013080 l1013083 w1013086 hR; omega)
    ·
      have l1013087 := L1 (1) (s 9 + q) (by clear * - hs1013081; omega) (by clear * - m1 hs1013081; omega)
      have l1013088 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1013081; omega) (by clear * - hs1013081; omega)
      have A1013089 := loc2t (s 0 + q)
      have w1013090 := Wc (s 0) (s 0 + q) (by ring)
      have w1013091 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1013092 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013089 (by clear * - m9 hlast hs1013081; omega) (by clear * - m0 m1 m2 m3 hs1013055; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1013090 hR; omega); (next => clear * - j4 j5 j8 p3 p4 p5 p8 p9 g4 g5 g8 w1013001 w1013002 l1013049 l1013050 w1013067 l1013070 w1013080 l1013088 w1013090 hR; omega); (next => clear * - j4 j5 j8 p3 p4 p5 p8 p9 g4 g5 g8 w1013001 w1013002 l1013049 l1013050 w1013067 l1013070 w1013080 l1013088 w1013090 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w1012970 l1012990 w1013002 l1013050 w1013090 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w1012970 l1012990 w1013002 l1013050 w1013090 hR; omega); (next => clear * - j5 j8 p5 p8 p9 g5 g8 w1013067 l1013070 w1013080 l1013088 w1013090 hR; omega); (next => clear * - j5 j8 p5 p8 p9 g5 g8 w1013067 l1013070 w1013080 l1013088 w1013090 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p0 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013079 l1013087 w1013091 hR; omega); (next => clear * - j0 j4 j5 p4 p5 g0 g4 g5 w1013001 l1013049 w1013090 w1013091 hR; omega); (next => clear * - j4 j5 j8 p4 p5 p8 p9 g4 g5 g8 w1013001 l1013049 w1013067 l1013070 w1013080 l1013088 w1013090 hR; omega)
      clear A1013089
      have l1013093 := L5 (0) (s 0 + q) (by clear * - hs1013092; omega) (by clear * - m8 hs1012972 hs1013069 hs1013092; omega)
      have l1013094 := L4 (0) (s 0 + q - 1) (by clear * - hs1013062 hs1013092; omega) (by clear * - hs1013092; omega)
      have A1013095 := loc2t (s 1 + q)
      have w1013096 := Wc (s 1) (s 1 + q) (by ring)
      have w1013097 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013095 (by clear * - hA m8 hs1012972 hs1013055 hs1013069 hs1013081; omega) (by clear * - m1 m2 m3 hs1013055; omega); clear * - j4 j5 j8 p1 p4 p5 p8 p9 g4 g5 g8 w1013001 l1013049 w1013067 l1013070 w1013080 l1013088 w1013097 hR; omega)
    ·
      have l1013098 := L5 (1) (s 9 + q) (by clear * - hs1013081; omega) (by clear * - hs1013081; omega)
      have l1013099 := L5 (1) (s 9 + q - 1) (by clear * - hs1013081; omega) (by clear * - hs1013081; omega)
      have A1013100 := loc2t (s 0 + q)
      have w1013101 := Wc (s 0) (s 0 + q) (by ring)
      have w1013102 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1013103 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013100 (by clear * - m9 hlast hs1013081; omega) (by clear * - m0 m1 m2 m3 hs1013055; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p4 p5 p0 g0 g4 g5 w1013001 l1013049 w1013079 l1013098 w1013101 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p0 g0 g4 g5 w1013001 l1013049 w1013079 l1013098 w1013101 hR; omega)
      clear A1013100
      have l1013104 := L5 (0) (s 0 + q) (by clear * - hs1013103; omega) (by clear * - hs1013103; omega)
      have l1013105 := L5 (0) (s 0 + q - 1) (by clear * - hs1013103; omega) (by clear * - hs1013103; omega)
      have A1013106 := loc2t (s 1 + q)
      have w1013107 := Wc (s 1) (s 1 + q) (by ring)
      have w1013108 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1013109 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013106 (by clear * - m0 m9 hlast hs1013081; omega) (by clear * - m1 m2 m3 hs1013055; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013107 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p1 p4 p5 p0 g0 g4 g5 w1013001 l1013049 w1013079 l1013098 w1013108 hR; omega)
      clear A1013106
      have l1013110 := L6 (0) (s 1 + q) (by clear * - hs1013109; omega) (by clear * - m1 m2 m3 hs1013055; omega)
      have l1013111 := L5 (0) (s 1 + q - 1) (by clear * - m0 m9 hlast hs1013081; omega) (by clear * - hs1013109; omega)
      have A1013112 := loc2t (s 2 + q)
      have w1013113 := Wc (s 2) (s 2 + q) (by ring)
      have w1013114 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1013115 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 hs1013055 hs1013109; omega
      clear A1013112
      have l1013116 := L6 (0) (s 2 + q) (by clear * - hs1013115; omega) (by clear * - hs1013115; omega)
      have l1013117 := L6 (0) (s 2 + q - 1) (by clear * - hs1013115; omega) (by clear * - hs1013115; omega)
      have A1013118 := loc2u (s 1 - q)
      have w1013119 := Wc (s 1 - q) (s 1) (by ring)
      have w1013120 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      exfalso; (have hR := rU_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013118 (by clear * - m0 m9 hlast hs1012972; omega) (by clear * - m1 m2 m3 hs1013062 hs1013081; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 p1 p4 p5 p0 g0 g4 g5 w1013001 l1013049 w1013079 l1013098 w1013120 hR; omega); (next => clear * - j1 j4 j5 p4 p5 g1 g4 g5 w1013001 l1013049 w1013067 l1013070 w1013119 w1013120 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013067 l1013070 w1013119 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013119 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013119 hR; omega))
  ·
    have l1013121 := L8 (0) (s 5 + q) (by clear * - hs1013069; omega) (by clear * - m5 hs1012972; omega)
    have l1013122 := L7 (0) (s 5 + q - 1) (by clear * - hs1013062; omega) (by clear * - hs1013069; omega)
    exact sub1013123 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012972 hs1012996 hs1013003 hs1013055 hs1013062 hs1013069

theorem sub1013058 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012972 : s 6 + q = (s 9 + 0 * K))
    (hs1012996 : s 9 - q = (s 6 + 0 * K))
    (hs1013003 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)))
    (hs1013055 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1012990 := L9 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m9 hlast hs1012972; omega)
  have l1012991 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1012994 := Wc (s 9 - q) (s 9) (by ring)
  have w1012995 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1012997 := L6 (0) (s 9 - q) (by clear * - hs1012972; omega) (by clear * - m6 hs1012972; omega)
  have l1012998 := L5 (0) (s 9 - q - 1) (by clear * - m5 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1013001 := Wc (s 3) (s 3 + q) (by ring)
  have w1013002 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1013049 := L6 (0) (s 3 + q) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have l1013050 := L6 (0) (s 3 + q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have w1013053 := Wc (s 4) (s 4 + q) (by ring)
  have w1013054 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1013056 := L6 (0) (s 4 + q) (by clear * - hs1013055; omega) (by clear * - hs1013055; omega)
  have l1013057 := L6 (0) (s 4 + q - 1) (by clear * - hs1013055; omega) (by clear * - hs1013055; omega)
  have A1013059 := loc2u (s 7 - q)
  have w1013060 := Wc (s 7 - q) (s 7) (by ring)
  have w1013061 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have hs1013062 : ((s 4 + 0 * K) < s 7 - q ∧ s 7 - q < (s 5 + 0 * K)) ∨ s 7 - q = (s 5 + 0 * K) := by have hR := rU_30_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013059 (by clear * - hs1013055; omega) (by clear * - m7 m8 hs1012972; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p7 g4 g5 w1013001 l1013049 w1013061 hR; omega)
  clear A1013059
  rcases hs1013062 with hs1013062 | hs1013062
  ·
    have l1013063 := L4 (0) (s 7 - q) (by clear * - hs1013055; omega) (by clear * - hs1013062; omega)
    have l1013064 := L4 (0) (s 7 - q - 1) (by clear * - hs1013055; omega) (by clear * - hs1013062; omega)
    exact sub1013065 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012972 hs1012996 hs1013003 hs1013055 hs1013062
  ·
    have l1013205 := L5 (0) (s 7 - q) (by clear * - hs1013062; omega) (by clear * - m7 m8 hs1012972; omega)
    have l1013206 := L4 (0) (s 7 - q - 1) (by clear * - hs1013055; omega) (by clear * - hs1013062; omega)
    have A1013207 := loc2t (s 5 + q)
    have w1013208 := Wc (s 5) (s 5 + q) (by ring)
    have w1013209 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1013210 : s 5 + q = (s 7 + 0 * K) := by clear * - hs1013062; omega
    clear A1013207
    have l1013211 := L7 (0) (s 5 + q) (by clear * - hs1013062; omega) (by clear * - m7 hs1013062; omega)
    have l1013212 := L6 (0) (s 5 + q - 1) (by clear * - m3 m4 hs1013003; omega) (by clear * - hs1013062; omega)
    have A1013213 := loc2u (s 8 - q)
    have w1013214 := Wc (s 8 - q) (s 8) (by ring)
    have w1013215 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs1013216 : ((s 5 + 0 * K) < s 8 - q ∧ s 8 - q < (s 6 + 0 * K)) := by clear * - m7 m8 hs1012972 hs1013062; omega
    clear A1013213
    have l1013217 := L5 (0) (s 8 - q) (by clear * - hs1013216; omega) (by clear * - hs1013216; omega)
    have l1013218 := L5 (0) (s 8 - q - 1) (by clear * - hs1013216; omega) (by clear * - hs1013216; omega)
    have A1013219 := loc2t (s 9 + q)
    have w1013220 := Wc (s 9) (s 9 + q) (by ring)
    have w1013221 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013222 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) ∨ s 9 + q = (s 1 + 1 * K) ∨ ((s 5 + 1 * K) < s 9 + q ∧ s 9 + q < (s 6 + 1 * K)) := by have hR := rT_20_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013219 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012972; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j8 p4 p5 p8 p9 g4 g5 g8 w1012970 l1012990 w1013001 l1013049 w1013060 l1013205 w1013221 hR; omega); (next => clear * - j4 j5 j8 p4 p5 p8 p9 g4 g5 g8 w1012970 l1012990 w1013001 l1013049 w1013060 l1013205 w1013221 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 p9 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013221 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 p9 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013221 hR; omega); (next => clear * - j4 j5 j8 p3 p4 p5 p8 p9 g4 g5 g8 w1013001 w1013002 l1013049 l1013050 w1013060 l1013205 w1013221 hR; omega); (next => clear * - j4 j5 j8 p3 p4 p5 p8 p9 g4 g5 g8 w1013001 w1013002 l1013049 l1013050 w1013060 l1013205 w1013221 hR; omega); (next => clear * - j4 j5 p4 p5 p6 p9 g4 g5 w1012971 l1012991 w1013221 hR; omega); (next => clear * - j4 j5 p4 p5 p6 p9 g4 g5 w1012971 l1012991 w1013221 hR; omega); (next => clear * - j5 j8 p5 p8 p9 g5 g8 w1013060 l1013205 w1013221 hR; omega); (next => clear * - j5 j8 p5 p8 p9 g5 g8 w1013060 l1013205 w1013221 hR; omega); (next => clear * - hR; omega)
    clear A1013219
    rcases hs1013222 with hs1013222 | hs1013222 | hs1013222
    ·
      have l1013223 := L0 (1) (s 9 + q) (by clear * - hs1013222; omega) (by clear * - hs1013222; omega)
      have l1013224 := L0 (1) (s 9 + q - 1) (by clear * - hs1013222; omega) (by clear * - hs1013222; omega)
      have A1013225 := loc2t (s 1 + q)
      have w1013226 := Wc (s 1) (s 1 + q) (by ring)
      have w1013227 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013225 (by clear * - hA m7 m8 hs1012972 hs1013055 hs1013222; omega) (by clear * - m1 m2 m3 hs1013055; omega); clear * - j4 j5 j8 p1 p4 p5 p8 p9 g4 g5 g8 w1013001 l1013049 w1013060 l1013205 w1013221 l1013224 w1013227 hR; omega)
    ·
      have l1013228 := L1 (1) (s 9 + q) (by clear * - hs1013222; omega) (by clear * - m1 hs1013222; omega)
      have l1013229 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1013222; omega) (by clear * - hs1013222; omega)
      have A1013230 := loc2t (s 0 + q)
      have w1013231 := Wc (s 0) (s 0 + q) (by ring)
      have w1013232 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1013233 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013230 (by clear * - m9 hlast hs1013222; omega) (by clear * - m0 m1 m2 m3 hs1013055; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1013231 hR; omega); (next => clear * - j4 j5 j8 p3 p4 p5 p8 p9 g4 g5 g8 w1013001 w1013002 l1013049 l1013050 w1013060 l1013205 w1013221 l1013229 w1013231 hR; omega); (next => clear * - j4 j5 j8 p3 p4 p5 p8 p9 g4 g5 g8 w1013001 w1013002 l1013049 l1013050 w1013060 l1013205 w1013221 l1013229 w1013231 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w1012970 l1012990 w1013002 l1013050 w1013231 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w1012970 l1012990 w1013002 l1013050 w1013231 hR; omega); (next => clear * - j5 j8 p5 p8 p9 g5 g8 w1013060 l1013205 w1013221 l1013229 w1013231 hR; omega); (next => clear * - j5 j8 p5 p8 p9 g5 g8 w1013060 l1013205 w1013221 l1013229 w1013231 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p0 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013220 l1013228 w1013232 hR; omega); (next => clear * - j0 j4 j5 p4 p5 g0 g4 g5 w1013001 l1013049 w1013231 w1013232 hR; omega); (next => clear * - j4 j5 j8 p4 p5 p8 p9 g4 g5 g8 w1013001 l1013049 w1013060 l1013205 w1013221 l1013229 w1013231 hR; omega)
      clear A1013230
      have l1013234 := L5 (0) (s 0 + q) (by clear * - hs1013233; omega) (by clear * - m5 hs1013233; omega)
      have l1013235 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1013233; omega) (by clear * - hs1013233; omega)
      have A1013236 := loc2t (s 1 + q)
      have w1013237 := Wc (s 1) (s 1 + q) (by ring)
      have w1013238 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013236 (by clear * - hA m7 m8 hs1012972 hs1013055 hs1013222; omega) (by clear * - m1 m2 m3 hs1013055; omega); clear * - j4 j5 j8 p1 p4 p5 p8 p9 g4 g5 g8 w1013001 l1013049 w1013060 l1013205 w1013221 l1013229 w1013238 hR; omega)
    ·
      have l1013239 := L5 (1) (s 9 + q) (by clear * - hs1013222; omega) (by clear * - hs1013222; omega)
      have l1013240 := L5 (1) (s 9 + q - 1) (by clear * - hs1013222; omega) (by clear * - hs1013222; omega)
      have A1013241 := loc2t (s 0 + q)
      have w1013242 := Wc (s 0) (s 0 + q) (by ring)
      have w1013243 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1013244 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013241 (by clear * - m9 hlast hs1013222; omega) (by clear * - m0 m1 m2 m3 hs1013055; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p4 p5 p0 g0 g4 g5 w1013001 l1013049 w1013220 l1013239 w1013242 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p0 g0 g4 g5 w1013001 l1013049 w1013220 l1013239 w1013242 hR; omega)
      clear A1013241
      have l1013245 := L5 (0) (s 0 + q) (by clear * - hs1013244; omega) (by clear * - hs1013244; omega)
      have l1013246 := L5 (0) (s 0 + q - 1) (by clear * - hs1013244; omega) (by clear * - hs1013244; omega)
      have A1013247 := loc2t (s 1 + q)
      have w1013248 := Wc (s 1) (s 1 + q) (by ring)
      have w1013249 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1013250 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013247 (by clear * - m0 m9 hlast hs1013222; omega) (by clear * - m1 m2 m3 hs1013055; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013248 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p1 p4 p5 p0 g0 g4 g5 w1013001 l1013049 w1013220 l1013239 w1013249 hR; omega)
      clear A1013247
      have l1013251 := L6 (0) (s 1 + q) (by clear * - hs1013250; omega) (by clear * - m1 m2 m3 hs1013055; omega)
      have l1013252 := L5 (0) (s 1 + q - 1) (by clear * - m0 m9 hlast hs1013222; omega) (by clear * - hs1013250; omega)
      have A1013253 := loc2t (s 2 + q)
      have w1013254 := Wc (s 2) (s 2 + q) (by ring)
      have w1013255 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1013256 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 hs1013055 hs1013250; omega
      clear A1013253
      have l1013257 := L6 (0) (s 2 + q) (by clear * - hs1013256; omega) (by clear * - hs1013256; omega)
      have l1013258 := L6 (0) (s 2 + q - 1) (by clear * - hs1013256; omega) (by clear * - hs1013256; omega)
      have A1013259 := loc2u (s 1 - q)
      have w1013260 := Wc (s 1 - q) (s 1) (by ring)
      have w1013261 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      exfalso; (have hR := rU_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013259 (by clear * - m0 m9 hlast hs1012972; omega) (by clear * - m1 m2 m3 m4 hs1013222; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 p1 p4 p5 p0 g0 g4 g5 w1013001 l1013049 w1013220 l1013239 w1013261 hR; omega); (next => clear * - j1 j4 j5 p4 p5 g1 g4 g5 w1013001 l1013049 w1013060 l1013205 w1013260 w1013261 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013060 l1013205 w1013260 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013260 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013260 hR; omega))

theorem sub1013336 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012972 : s 6 + q = (s 9 + 0 * K))
    (hs1012996 : s 9 - q = (s 6 + 0 * K))
    (hs1013003 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)))
    (hs1013055 : s 4 + q = (s 7 + 0 * K))
    (hs1013268 : s 7 - q = (s 4 + 0 * K))
    (hs1013275 : s 5 + q = (s 8 + 0 * K))
    (hs1013333 : s 8 - q = (s 5 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1012990 := L9 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m9 hlast hs1012972; omega)
  have l1012991 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1012994 := Wc (s 9 - q) (s 9) (by ring)
  have w1012995 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1012997 := L6 (0) (s 9 - q) (by clear * - hs1012972; omega) (by clear * - m6 hs1012972; omega)
  have l1012998 := L5 (0) (s 9 - q - 1) (by clear * - m5 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1013001 := Wc (s 3) (s 3 + q) (by ring)
  have w1013002 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1013049 := L6 (0) (s 3 + q) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have l1013050 := L6 (0) (s 3 + q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have w1013053 := Wc (s 4) (s 4 + q) (by ring)
  have w1013054 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1013262 := L7 (0) (s 4 + q) (by clear * - hs1013055; omega) (by clear * - m7 hs1013055; omega)
  have l1013263 := L6 (0) (s 4 + q - 1) (by clear * - m3 hs1013003; omega) (by clear * - hs1013055; omega)
  have w1013266 := Wc (s 7 - q) (s 7) (by ring)
  have w1013267 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1013269 := L4 (0) (s 7 - q) (by clear * - hs1013055; omega) (by clear * - m4 hs1013055; omega)
  have l1013270 := L3 (0) (s 7 - q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013055; omega)
  have w1013273 := Wc (s 5) (s 5 + q) (by ring)
  have w1013274 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1013327 := L8 (0) (s 5 + q) (by clear * - hs1013275; omega) (by clear * - m5 hs1012972; omega)
  have l1013328 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs1013055; omega) (by clear * - hs1013275; omega)
  have w1013331 := Wc (s 8 - q) (s 8) (by ring)
  have w1013332 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1013334 := L5 (0) (s 8 - q) (by clear * - hs1013275; omega) (by clear * - m8 hs1012972; omega)
  have l1013335 := L4 (0) (s 8 - q - 1) (by clear * - m7 hs1013055; omega) (by clear * - hs1013275; omega)
  have A1013337 := loc2t (s 8 + q)
  have w1013338 := Wc (s 8) (s 8 + q) (by ring)
  have w1013339 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs1013340 : s 8 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) := by have hR := rT_20_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013337 (by clear * - m7 hs1012972 hs1013003; omega) (by clear * - hq1 hs1013275; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 p7 p8 g7 g8 w1012970 l1012990 w1013338 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013338 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013338 hR; omega); (next => clear * - j2 j7 p2 p3 p7 p8 g2 g7 w1013002 l1013050 w1013339 hR; omega); (next => clear * - j7 j8 p3 p7 p8 g7 g8 w1013002 l1013050 w1013338 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1012991 w1013338 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1012991 w1013338 hR; omega); (next => clear * - j3 j7 p7 p8 g3 g7 w1013002 l1013050 w1013339 hR; omega); (next => clear * - hR; omega)
  clear A1013337
  rcases hs1013340 with hs1013340 | hs1013340 | hs1013340
  ·
    have l1013341 := L0 (1) (s 8 + q) (by clear * - hs1013340; omega) (by clear * - m0 hs1013340; omega)
    have l1013342 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1013340; omega) (by clear * - hs1013340; omega)
    have A1013343 := loc2t (s 0 + q)
    have w1013344 := Wc (s 0) (s 0 + q) (by ring)
    have w1013345 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013346 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013343 (by clear * - hA m0 m1 m2 m7 hs1013003 hs1013275 hs1013340; omega) (by clear * - m0 m1 m2 hs1013003; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p4 p5 g0 g4 g5 w1013001 l1013049 w1013344 w1013345 hR; omega); (next => clear * - j0 j7 p7 p8 p0 g0 g7 w1013339 l1013342 w1013344 hR; omega)
    clear A1013343
    have l1013347 := L5 (0) (s 0 + q) (by clear * - hs1013346; omega) (by clear * - hs1013346; omega)
    have l1013348 := L5 (0) (s 0 + q - 1) (by clear * - hs1013346; omega) (by clear * - hs1013346; omega)
    have A1013349 := loc2t (s 1 + q)
    have w1013350 := Wc (s 1) (s 1 + q) (by ring)
    have w1013351 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1013352 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013349 (by clear * - m0 hs1013346; omega) (by clear * - m1 m2 hs1013003; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013350 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p1 p4 p5 g0 g4 g5 w1013001 l1013049 w1013345 l1013348 w1013351 hR; omega)
    clear A1013349
    have l1013353 := L6 (0) (s 1 + q) (by clear * - hs1013352; omega) (by clear * - m1 m2 hs1013003; omega)
    have l1013354 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs1013346; omega) (by clear * - hs1013352; omega)
    have A1013355 := loc2t (s 2 + q)
    have w1013356 := Wc (s 2) (s 2 + q) (by ring)
    have w1013357 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1013358 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 hs1013003 hs1013352; omega
    clear A1013355
    have l1013359 := L6 (0) (s 2 + q) (by clear * - hs1013358; omega) (by clear * - hs1013358; omega)
    have l1013360 := L6 (0) (s 2 + q - 1) (by clear * - hs1013358; omega) (by clear * - hs1013358; omega)
    have A1013361 := loc2t (s 7 + q)
    have w1013362 := Wc (s 7) (s 7 + q) (by ring)
    have w1013363 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1013364 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by clear * - m7 hs1012972 hs1013003 hs1013340; omega
    clear A1013361
    have l1013365 := L9 (0) (s 7 + q) (by clear * - hs1013364; omega) (by clear * - hs1013364; omega)
    have l1013366 := L9 (0) (s 7 + q - 1) (by clear * - hs1013364; omega) (by clear * - hs1013364; omega)
    have A1013367 := loc2t (s 9 + q)
    have w1013368 := Wc (s 9) (s 9 + q) (by ring)
    have w1013369 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013370 : ((s 5 + 1 * K) < s 9 + q ∧ s 9 + q < (s 6 + 1 * K)) := by have hR := rT_31_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013367 (by clear * - hA hs1012972 hs1013275 hs1013340 hs1013346; omega) (by clear * - hs1013346 hs1013364; omega); rcases hR with hR | hR; (next => clear * - j5 j7 j8 p5 p7 p8 p9 p0 g5 g7 g8 w1012970 l1012990 w1013345 l1013348 w1013369 hR; omega); (next => clear * - hR; omega)
    clear A1013367
    have l1013371 := L5 (1) (s 9 + q) (by clear * - hs1013370; omega) (by clear * - hs1013370; omega)
    have l1013372 := L5 (1) (s 9 + q - 1) (by clear * - hs1013370; omega) (by clear * - hs1013370; omega)
    have A1013373 := loc2u (s 0 - q)
    have w1013374 := Wc (s 0 - q) (s 0) (by ring)
    have w1013375 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1013376 : s 0 - q = (s 8 - 1 * K) := by clear * - hs1013340; omega
    clear A1013373
    have l1013377 := L8 (-1) (s 0 - q) (by clear * - hs1013340; omega) (by clear * - m0 m1 m2 m3 m4 hs1013370; omega)
    have l1013378 := L7 (-1) (s 0 - q - 1) (by clear * - hs1013364; omega) (by clear * - hs1013376; omega)
    have A1013379 := loc2u (s 1 - q)
    have w1013380 := Wc (s 1 - q) (s 1) (by ring)
    have w1013381 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (have hR := rU_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013379 (by clear * - m0 hs1013340; omega) (by clear * - m1 m2 m3 m4 hs1013370; omega); clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013380 hR; omega)
  ·
    have l1013382 := L0 (1) (s 8 + q) (by clear * - hs1013340; omega) (by clear * - hs1013340; omega)
    have l1013383 := L0 (1) (s 8 + q - 1) (by clear * - hs1013340; omega) (by clear * - hs1013340; omega)
    have A1013384 := loc2t (s 1 + q)
    have w1013385 := Wc (s 1) (s 1 + q) (by ring)
    have w1013386 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1013387 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013384 (by clear * - hA m1 m2 m7 hs1013003 hs1013275 hs1013340; omega) (by clear * - m1 m2 hs1013003; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013385 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p1 p7 p8 g7 g8 w1013338 l1013382 w1013386 hR; omega)
    clear A1013384
    have l1013388 := L6 (0) (s 1 + q) (by clear * - hs1013387; omega) (by clear * - m1 m2 hs1013003; omega)
    have l1013389 := L5 (0) (s 1 + q - 1) (by clear * - hA m1 m2 m7 hs1013003 hs1013275 hs1013340; omega) (by clear * - hs1013387; omega)
    have A1013390 := loc2t (s 0 + q)
    have w1013391 := Wc (s 0) (s 0 + q) (by ring)
    have w1013392 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013393 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by clear * - hA m9 hlast hs1012972 hs1013275 hs1013340 hs1013387; omega
    clear A1013390
    have l1013394 := L5 (0) (s 0 + q) (by clear * - hs1013393; omega) (by clear * - hs1013393; omega)
    have l1013395 := L5 (0) (s 0 + q - 1) (by clear * - hs1013393; omega) (by clear * - hs1013393; omega)
    have A1013396 := loc2t (s 2 + q)
    have w1013397 := Wc (s 2) (s 2 + q) (by ring)
    have w1013398 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1013399 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 hs1013003 hs1013387; omega
    clear A1013396
    have l1013400 := L6 (0) (s 2 + q) (by clear * - hs1013399; omega) (by clear * - hs1013399; omega)
    have l1013401 := L6 (0) (s 2 + q - 1) (by clear * - hs1013399; omega) (by clear * - hs1013399; omega)
    have A1013402 := loc2t (s 9 + q)
    have w1013403 := Wc (s 9) (s 9 + q) (by ring)
    have w1013404 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013405 : ((s 5 + 1 * K) < s 9 + q ∧ s 9 + q < (s 6 + 1 * K)) := by have hR := rT_31_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013402 (by clear * - hA hs1012972 hs1013275 hs1013340 hs1013387; omega) (by clear * - m9 hlast hs1013393; omega); rcases hR with hR | hR; (next => clear * - j0 j5 j8 p5 p9 g0 g5 g8 w1013339 l1013383 w1013392 l1013395 w1013404 hR; omega); (next => clear * - hR; omega)
    clear A1013402
    have l1013406 := L5 (1) (s 9 + q) (by clear * - hs1013405; omega) (by clear * - hs1013405; omega)
    have l1013407 := L5 (1) (s 9 + q - 1) (by clear * - hs1013405; omega) (by clear * - hs1013405; omega)
    have A1013408 := loc2u (s 1 - q)
    have w1013409 := Wc (s 1 - q) (s 1) (by ring)
    have w1013410 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (have hR := rU_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013408 (by clear * - hs1013340; omega) (by clear * - m1 m2 m3 m4 hs1013405; omega); clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013409 hR; omega)
  ·
    have l1013411 := L4 (1) (s 8 + q) (by clear * - hs1013340; omega) (by clear * - hs1013340; omega)
    have l1013412 := L4 (1) (s 8 + q - 1) (by clear * - hs1013340; omega) (by clear * - hs1013340; omega)
    have A1013413 := loc2t (s 0 + q)
    have w1013414 := Wc (s 0) (s 0 + q) (by ring)
    have w1013415 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013416 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013413 (by clear * - m8 m9 hlast hs1013340; omega) (by clear * - m0 m1 m2 hs1013003; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j7 j8 k4 p4 p7 p8 g3 g7 g8 w1013002 l1013050 w1013338 l1013411 w1013414 w1013415 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j7 j8 p5 p7 p8 p0 g5 g7 g8 w1012970 l1012990 w1013338 l1013411 w1013415 hR; omega); (next => clear * - j0 j4 j5 p4 p5 g0 g4 g5 w1013001 l1013049 w1013414 w1013415 hR; omega); (next => clear * - j0 j3 j4 j7 j8 k4 p4 p7 p8 p0 g3 g7 g8 w1012970 l1012990 w1013002 l1013050 w1013338 l1013411 w1013414 hR; omega)
    clear A1013413
    have l1013417 := L5 (0) (s 0 + q) (by clear * - hs1013416; omega) (by clear * - m5 hs1013416; omega)
    have l1013418 := L4 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs1013340; omega) (by clear * - hs1013416; omega)
    have A1013419 := loc2t (s 1 + q)
    have w1013420 := Wc (s 1) (s 1 + q) (by ring)
    have w1013421 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1013422 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013419 (by clear * - m0 hs1013416; omega) (by clear * - m1 m2 hs1013003; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013420 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j7 j8 k4 p1 p4 p7 p8 p0 g3 g7 g8 w1012970 l1012990 w1013002 l1013050 w1013338 l1013411 w1013421 hR; omega)
    clear A1013419
    have l1013423 := L6 (0) (s 1 + q) (by clear * - hs1013422; omega) (by clear * - m1 m2 hs1013003; omega)
    have l1013424 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs1013416; omega) (by clear * - hs1013422; omega)
    have A1013425 := loc2t (s 2 + q)
    have w1013426 := Wc (s 2) (s 2 + q) (by ring)
    have w1013427 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1013428 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 hs1013003 hs1013422; omega
    clear A1013425
    have l1013429 := L6 (0) (s 2 + q) (by clear * - hs1013428; omega) (by clear * - hs1013428; omega)
    have l1013430 := L6 (0) (s 2 + q - 1) (by clear * - hs1013428; omega) (by clear * - hs1013428; omega)
    have A1013431 := loc2t (s 9 + q)
    have w1013432 := Wc (s 9) (s 9 + q) (by ring)
    have w1013433 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013434 : ((s 4 + 1 * K) < s 9 + q ∧ s 9 + q < (s 5 + 1 * K)) := by clear * - m8 m9 hlast hs1013340 hs1013416; omega
    clear A1013431
    have l1013435 := L4 (1) (s 9 + q) (by clear * - hs1013434; omega) (by clear * - hs1013434; omega)
    have l1013436 := L4 (1) (s 9 + q - 1) (by clear * - hs1013434; omega) (by clear * - hs1013434; omega)
    have A1013437 := loc2u (s 0 - q)
    have w1013438 := Wc (s 0 - q) (s 0) (by ring)
    have w1013439 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013437 (by clear * - m9 hlast hs1012972; omega) (by clear * - m0 m1 m2 m3 hs1013340; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j7 j8 k4 p4 p7 p8 p0 g3 g7 g8 w1012970 l1012990 w1013002 l1013050 w1013338 l1013411 w1013438 hR; omega); (next => clear * - j0 j3 j4 j7 j8 k4 p4 p7 p8 g3 g7 g8 w1013002 l1013050 w1013338 l1013411 w1013415 l1013418 w1013438 hR; omega); (next => clear * - j0 j3 j4 j7 j8 k4 p4 p7 p8 g3 g7 g8 w1013002 l1013050 w1013338 l1013411 w1013415 l1013418 w1013438 hR; omega))

theorem sub1013329 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012972 : s 6 + q = (s 9 + 0 * K))
    (hs1012996 : s 9 - q = (s 6 + 0 * K))
    (hs1013003 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)))
    (hs1013055 : s 4 + q = (s 7 + 0 * K))
    (hs1013268 : s 7 - q = (s 4 + 0 * K))
    (hs1013275 : s 5 + q = (s 8 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1012990 := L9 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m9 hlast hs1012972; omega)
  have l1012991 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1012994 := Wc (s 9 - q) (s 9) (by ring)
  have w1012995 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1012997 := L6 (0) (s 9 - q) (by clear * - hs1012972; omega) (by clear * - m6 hs1012972; omega)
  have l1012998 := L5 (0) (s 9 - q - 1) (by clear * - m5 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1013001 := Wc (s 3) (s 3 + q) (by ring)
  have w1013002 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1013049 := L6 (0) (s 3 + q) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have l1013050 := L6 (0) (s 3 + q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have w1013053 := Wc (s 4) (s 4 + q) (by ring)
  have w1013054 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1013262 := L7 (0) (s 4 + q) (by clear * - hs1013055; omega) (by clear * - m7 hs1013055; omega)
  have l1013263 := L6 (0) (s 4 + q - 1) (by clear * - m3 hs1013003; omega) (by clear * - hs1013055; omega)
  have w1013266 := Wc (s 7 - q) (s 7) (by ring)
  have w1013267 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1013269 := L4 (0) (s 7 - q) (by clear * - hs1013055; omega) (by clear * - m4 hs1013055; omega)
  have l1013270 := L3 (0) (s 7 - q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013055; omega)
  have w1013273 := Wc (s 5) (s 5 + q) (by ring)
  have w1013274 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1013327 := L8 (0) (s 5 + q) (by clear * - hs1013275; omega) (by clear * - m5 hs1012972; omega)
  have l1013328 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs1013055; omega) (by clear * - hs1013275; omega)
  have A1013330 := loc2u (s 8 - q)
  have w1013331 := Wc (s 8 - q) (s 8) (by ring)
  have w1013332 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have hs1013333 : s 8 - q = (s 5 + 0 * K) := by clear * - hs1013275; omega
  clear A1013330
  have l1013334 := L5 (0) (s 8 - q) (by clear * - hs1013275; omega) (by clear * - m8 hs1012972; omega)
  have l1013335 := L4 (0) (s 8 - q - 1) (by clear * - m7 hs1013055; omega) (by clear * - hs1013275; omega)
  exact sub1013336 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012972 hs1012996 hs1013003 hs1013055 hs1013268 hs1013275 hs1013333

theorem sub1013271 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012972 : s 6 + q = (s 9 + 0 * K))
    (hs1012996 : s 9 - q = (s 6 + 0 * K))
    (hs1013003 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)))
    (hs1013055 : s 4 + q = (s 7 + 0 * K))
    (hs1013268 : s 7 - q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1012990 := L9 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m9 hlast hs1012972; omega)
  have l1012991 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1012994 := Wc (s 9 - q) (s 9) (by ring)
  have w1012995 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1012997 := L6 (0) (s 9 - q) (by clear * - hs1012972; omega) (by clear * - m6 hs1012972; omega)
  have l1012998 := L5 (0) (s 9 - q - 1) (by clear * - m5 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1013001 := Wc (s 3) (s 3 + q) (by ring)
  have w1013002 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1013049 := L6 (0) (s 3 + q) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have l1013050 := L6 (0) (s 3 + q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have w1013053 := Wc (s 4) (s 4 + q) (by ring)
  have w1013054 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1013262 := L7 (0) (s 4 + q) (by clear * - hs1013055; omega) (by clear * - m7 hs1013055; omega)
  have l1013263 := L6 (0) (s 4 + q - 1) (by clear * - m3 hs1013003; omega) (by clear * - hs1013055; omega)
  have w1013266 := Wc (s 7 - q) (s 7) (by ring)
  have w1013267 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1013269 := L4 (0) (s 7 - q) (by clear * - hs1013055; omega) (by clear * - m4 hs1013055; omega)
  have l1013270 := L3 (0) (s 7 - q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013055; omega)
  have A1013272 := loc2t (s 5 + q)
  have w1013273 := Wc (s 5) (s 5 + q) (by ring)
  have w1013274 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs1013275 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) ∨ s 5 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by clear * - m4 m5 hs1012972 hs1013055; omega
  clear A1013272
  rcases hs1013275 with hs1013275 | hs1013275 | hs1013275
  ·
    have l1013276 := L7 (0) (s 5 + q) (by clear * - hs1013275; omega) (by clear * - hs1013275; omega)
    have l1013277 := L7 (0) (s 5 + q - 1) (by clear * - hs1013275; omega) (by clear * - hs1013275; omega)
    have A1013278 := loc2u (s 8 - q)
    have w1013279 := Wc (s 8 - q) (s 8) (by ring)
    have w1013280 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs1013281 : ((s 5 + 0 * K) < s 8 - q ∧ s 8 - q < (s 6 + 0 * K)) := by clear * - m8 hs1012972 hs1013275; omega
    clear A1013278
    have l1013282 := L5 (0) (s 8 - q) (by clear * - hs1013275; omega) (by clear * - hs1013281; omega)
    have l1013283 := L5 (0) (s 8 - q - 1) (by clear * - hs1013275; omega) (by clear * - hs1013281; omega)
    have A1013284 := loc2t (s 9 + q)
    have w1013285 := Wc (s 9) (s 9 + q) (by ring)
    have w1013286 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013287 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) ∨ s 9 + q = (s 1 + 1 * K) ∨ ((s 5 + 1 * K) < s 9 + q ∧ s 9 + q < (s 6 + 1 * K)) := by have hR := rT_20_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013284 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012972; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j8 p4 p5 p8 p9 g4 g5 g8 w1012970 l1012990 w1013001 l1013049 w1013273 l1013276 w1013286 hR; omega); (next => clear * - j4 j5 j8 p4 p5 p8 p9 g4 g5 g8 w1012970 l1012990 w1013001 l1013049 w1013273 l1013276 w1013286 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 p9 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013286 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 p9 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013286 hR; omega); (next => clear * - j4 j5 j8 p3 p4 p5 p8 p9 g4 g5 g8 w1013001 w1013002 l1013049 l1013050 w1013273 l1013276 w1013286 hR; omega); (next => clear * - j4 j5 j8 p3 p4 p5 p8 p9 g4 g5 g8 w1013001 w1013002 l1013049 l1013050 w1013273 l1013276 w1013286 hR; omega); (next => clear * - j4 j5 p4 p5 p6 p9 g4 g5 w1012971 l1012991 w1013286 hR; omega); (next => clear * - j4 j5 p4 p5 p6 p9 g4 g5 w1012971 l1012991 w1013286 hR; omega); (next => clear * - j5 j8 p5 p8 p9 g5 g8 w1013273 l1013276 w1013286 hR; omega); (next => clear * - j5 j8 p5 p8 p9 g5 g8 w1013273 l1013276 w1013286 hR; omega); (next => clear * - hR; omega)
    clear A1013284
    rcases hs1013287 with hs1013287 | hs1013287 | hs1013287
    ·
      have l1013288 := L0 (1) (s 9 + q) (by clear * - hs1013287; omega) (by clear * - hs1013287; omega)
      have l1013289 := L0 (1) (s 9 + q - 1) (by clear * - hs1013287; omega) (by clear * - hs1013287; omega)
      have A1013290 := loc2t (s 1 + q)
      have w1013291 := Wc (s 1) (s 1 + q) (by ring)
      have w1013292 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013290 (by clear * - hA m1 m2 m3 m4 m8 hs1012972 hs1013275 hs1013287; omega) (by clear * - m1 m2 hs1013003; omega); clear * - j4 j5 j8 p1 p4 p5 p8 p9 g4 g5 g8 w1013001 l1013049 w1013273 l1013276 w1013286 l1013289 w1013292 hR; omega)
    ·
      have l1013293 := L1 (1) (s 9 + q) (by clear * - hs1013287; omega) (by clear * - m1 hs1013287; omega)
      have l1013294 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1013287; omega) (by clear * - hs1013287; omega)
      have A1013295 := loc2t (s 0 + q)
      have w1013296 := Wc (s 0) (s 0 + q) (by ring)
      have w1013297 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1013298 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013295 (by clear * - m9 hlast hs1013287; omega) (by clear * - m0 m1 m2 hs1013003; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1013296 hR; omega); (next => clear * - j4 j5 j8 p3 p4 p5 p8 p9 g4 g5 g8 w1013001 w1013002 l1013049 l1013050 w1013273 l1013276 w1013286 l1013294 w1013296 hR; omega); (next => clear * - j4 j5 j8 p3 p4 p5 p8 p9 g4 g5 g8 w1013001 w1013002 l1013049 l1013050 w1013273 l1013276 w1013286 l1013294 w1013296 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w1012970 l1012990 w1013002 l1013050 w1013296 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w1012970 l1012990 w1013002 l1013050 w1013296 hR; omega); (next => clear * - j5 j8 p5 p8 p9 g5 g8 w1013273 l1013276 w1013286 l1013294 w1013296 hR; omega); (next => clear * - j5 j8 p5 p8 p9 g5 g8 w1013273 l1013276 w1013286 l1013294 w1013296 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p0 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013285 l1013293 w1013297 hR; omega); (next => clear * - j0 j4 j5 p4 p5 g0 g4 g5 w1013001 l1013049 w1013296 w1013297 hR; omega); (next => clear * - j4 j5 j8 p4 p5 p8 p9 g4 g5 g8 w1013001 l1013049 w1013273 l1013276 w1013286 l1013294 w1013296 hR; omega)
      clear A1013295
      have l1013299 := L5 (0) (s 0 + q) (by clear * - hs1013298; omega) (by clear * - hs1013281 hs1013298; omega)
      have l1013300 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1013298; omega) (by clear * - hs1013298; omega)
      have A1013301 := loc2t (s 1 + q)
      have w1013302 := Wc (s 1) (s 1 + q) (by ring)
      have w1013303 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013301 (by clear * - hA m1 m2 m3 m4 m8 hs1012972 hs1013275 hs1013287; omega) (by clear * - m1 m2 hs1013003; omega); clear * - j4 j5 j8 p1 p4 p5 p8 p9 g4 g5 g8 w1013001 l1013049 w1013273 l1013276 w1013286 l1013294 w1013303 hR; omega)
    ·
      have l1013304 := L5 (1) (s 9 + q) (by clear * - hs1013287; omega) (by clear * - hs1013287; omega)
      have l1013305 := L5 (1) (s 9 + q - 1) (by clear * - hs1013287; omega) (by clear * - hs1013287; omega)
      have A1013306 := loc2t (s 0 + q)
      have w1013307 := Wc (s 0) (s 0 + q) (by ring)
      have w1013308 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1013309 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013306 (by clear * - m9 hlast hs1013287; omega) (by clear * - m0 m1 m2 hs1013003; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p4 p5 p0 g0 g4 g5 w1013001 l1013049 w1013285 l1013304 w1013307 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p0 g0 g4 g5 w1013001 l1013049 w1013285 l1013304 w1013307 hR; omega)
      clear A1013306
      have l1013310 := L5 (0) (s 0 + q) (by clear * - hs1013309; omega) (by clear * - hs1013309; omega)
      have l1013311 := L5 (0) (s 0 + q - 1) (by clear * - hs1013309; omega) (by clear * - hs1013309; omega)
      have A1013312 := loc2t (s 1 + q)
      have w1013313 := Wc (s 1) (s 1 + q) (by ring)
      have w1013314 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1013315 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013312 (by clear * - m0 m9 hlast hs1013287; omega) (by clear * - m1 m2 hs1013003; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013313 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p1 p4 p5 p0 g0 g4 g5 w1013001 l1013049 w1013285 l1013304 w1013314 hR; omega)
      clear A1013312
      have l1013316 := L6 (0) (s 1 + q) (by clear * - hs1013315; omega) (by clear * - m1 m2 hs1013003; omega)
      have l1013317 := L5 (0) (s 1 + q - 1) (by clear * - m0 m9 hlast hs1013287; omega) (by clear * - hs1013315; omega)
      have A1013318 := loc2t (s 2 + q)
      have w1013319 := Wc (s 2) (s 2 + q) (by ring)
      have w1013320 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1013321 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 hs1013003 hs1013315; omega
      clear A1013318
      have l1013322 := L6 (0) (s 2 + q) (by clear * - hs1013321; omega) (by clear * - hs1013321; omega)
      have l1013323 := L6 (0) (s 2 + q - 1) (by clear * - hs1013321; omega) (by clear * - hs1013321; omega)
      have A1013324 := loc2u (s 1 - q)
      have w1013325 := Wc (s 1 - q) (s 1) (by ring)
      have w1013326 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      exfalso; (have hR := rU_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013324 (by clear * - m0 m9 hlast hs1012972; omega) (by clear * - m1 m2 m3 m4 hs1013287; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 p1 p4 p5 p0 g0 g4 g5 w1013001 l1013049 w1013285 l1013304 w1013326 hR; omega); (next => clear * - j1 j4 j5 p4 p5 g1 g4 g5 w1013001 l1013049 w1013273 l1013276 w1013325 w1013326 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013273 l1013276 w1013325 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013325 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013325 hR; omega))
  ·
    have l1013327 := L8 (0) (s 5 + q) (by clear * - hs1013275; omega) (by clear * - m5 hs1012972; omega)
    have l1013328 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs1013055; omega) (by clear * - hs1013275; omega)
    exact sub1013329 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012972 hs1012996 hs1013003 hs1013055 hs1013268 hs1013275
  ·
    have l1013440 := L8 (0) (s 5 + q) (by clear * - hs1013275; omega) (by clear * - hs1013275; omega)
    have l1013441 := L8 (0) (s 5 + q - 1) (by clear * - hs1013275; omega) (by clear * - hs1013275; omega)
    have A1013442 := loc2t (s 1 + q)
    have w1013443 := Wc (s 1) (s 1 + q) (by ring)
    have w1013444 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1013445 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013442 (by clear * - hq1 hq2; omega) (by clear * - m1 m2 hs1013003; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w1013444 hR; omega); (next => clear * - j1 g1 w1013444 hR; omega); (next => clear * - j0 j3 j4 j7 j8 k4 p1 p3 p4 p5 p7 p8 p0 g3 g7 g8 w1012970 l1012990 w1013002 l1013050 w1013274 l1013441 w1013444 hR; omega); (next => clear * - j0 j3 j4 j7 j8 k4 p1 p3 p4 p5 p7 p8 p0 g3 g7 g8 w1012970 l1012990 w1013002 l1013050 w1013274 l1013441 w1013444 hR; omega); (next => clear * - j0 j3 p1 p0 g0 g3 w1012970 l1012990 w1013002 l1013050 w1013444 hR; omega); (next => clear * - j0 j3 p1 p0 g0 g3 w1012970 l1012990 w1013002 l1013050 w1013444 hR; omega); (next => clear * - j2 j7 j8 p2 p3 p5 p7 p8 g2 g7 g8 w1013002 l1013050 w1013274 l1013441 w1013443 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1013443 w1013444 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 w1013002 l1013049 l1013050 w1013443 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j7 j8 k4 p1 p4 p5 p7 p8 p0 g3 g7 g8 w1012970 l1012990 w1013002 l1013050 w1013274 l1013441 w1013444 hR; omega)
    clear A1013442
    have l1013446 := L6 (0) (s 1 + q) (by clear * - hs1013445; omega) (by clear * - m1 m2 hs1013003; omega)
    have l1013447 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs1013445; omega) (by clear * - hs1013445; omega)
    have A1013448 := loc2t (s 2 + q)
    have w1013449 := Wc (s 2) (s 2 + q) (by ring)
    have w1013450 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1013451 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 hs1013003 hs1013445; omega
    clear A1013448
    have l1013452 := L6 (0) (s 2 + q) (by clear * - hs1013451; omega) (by clear * - hs1013451; omega)
    have l1013453 := L6 (0) (s 2 + q - 1) (by clear * - hs1013451; omega) (by clear * - hs1013451; omega)
    have A1013454 := loc2t (s 9 + q)
    have w1013455 := Wc (s 9) (s 9 + q) (by ring)
    have w1013456 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013457 : ((s 4 + 1 * K) < s 9 + q ∧ s 9 + q < (s 5 + 1 * K)) := by have hR := rT_24_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013454 (by clear * - hA m7 hs1012972 hs1013003 hs1013275 hs1013445; omega) (by clear * - hq1 hs1012972; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 p9 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013456 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 p9 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013456 hR; omega); (next => clear * - j7 j8 p3 p7 p8 p9 g7 g8 w1013002 l1013050 w1013456 hR; omega); (next => clear * - j7 j8 p3 p7 p8 p9 g7 g8 w1013002 l1013050 w1013456 hR; omega); (next => clear * - j4 j5 p4 p5 p6 p9 g4 g5 w1012971 l1012991 w1013456 hR; omega); (next => clear * - j4 j5 p4 p5 p6 p9 g4 g5 w1012971 l1012991 w1013456 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j7 j8 p7 p8 g5 g7 g8 w1012970 l1012990 w1013274 l1013441 w1013455 hR; omega); (next => clear * - j5 j7 j8 p7 p8 g5 g7 g8 w1012970 l1012990 w1013274 l1013441 w1013455 hR; omega)
    clear A1013454
    have l1013458 := L4 (1) (s 9 + q) (by clear * - hs1013457; omega) (by clear * - hs1013457; omega)
    have l1013459 := L4 (1) (s 9 + q - 1) (by clear * - hs1013457; omega) (by clear * - hs1013457; omega)
    have A1013460 := loc2t (s 0 + q)
    have w1013461 := Wc (s 0) (s 0 + q) (by ring)
    have w1013462 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013463 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013460 (by clear * - m9 hlast hs1013457; omega) (by clear * - m0 hs1013445; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j7 j8 k4 p4 p5 p7 p8 p0 g3 g7 g8 w1013002 l1013050 w1013274 l1013441 w1013455 l1013458 w1013461 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j7 j8 p7 p8 p0 g5 g7 g8 w1012970 l1012990 w1013274 l1013441 w1013462 hR; omega)
    clear A1013460
    have l1013464 := L5 (0) (s 0 + q) (by clear * - hs1013463; omega) (by clear * - m0 hs1013445; omega)
    have l1013465 := L4 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1013457; omega) (by clear * - hs1013463; omega)
    have A1013466 := loc2u (s 0 - q)
    have w1013467 := Wc (s 0 - q) (s 0) (by ring)
    have w1013468 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1013469 : s 0 - q = (s 8 - 1 * K) := by have hR := rU_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013466 (by clear * - m9 hlast hs1012972; omega) (by clear * - m0 m1 m2 m3 hs1013457; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j7 j8 p1 p7 p8 g5 g7 g8 w1013274 l1013441 w1013444 l1013447 w1013467 hR; omega); (next => clear * - j0 j3 j4 j7 j8 k4 p4 p5 p7 p8 p0 g3 g7 g8 w1013002 l1013050 w1013274 l1013441 w1013455 l1013458 w1013467 hR; omega); (next => clear * - j0 j3 j4 j7 j8 k4 p4 p5 p7 p8 g3 g7 g8 w1013002 l1013050 w1013274 l1013441 w1013467 w1013468 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p7 p8 p0 g7 g8 w1012970 l1012990 w1013468 hR; omega)
    clear A1013466
    have l1013470 := L8 (-1) (s 0 - q) (by clear * - hs1013469; omega) (by clear * - m0 m1 m2 m3 hs1013457; omega)
    have l1013471 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1013469; omega) (by clear * - hs1013469; omega)
    have A1013472 := loc2t (s 7 + q)
    have w1013473 := Wc (s 7) (s 7 + q) (by ring)
    have w1013474 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1013475 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by clear * - m7 hs1012972 hs1013003 hs1013469; omega
    clear A1013472
    have l1013476 := L9 (0) (s 7 + q) (by clear * - hs1013475; omega) (by clear * - hs1013475; omega)
    have l1013477 := L9 (0) (s 7 + q - 1) (by clear * - hs1013475; omega) (by clear * - hs1013475; omega)
    have A1013478 := loc2t (s 8 + q)
    have w1013479 := Wc (s 8) (s 8 + q) (by ring)
    have w1013480 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1013481 : s 8 + q = (s 0 + 1 * K) := by clear * - hs1013469; omega
    clear A1013478
    have l1013482 := L0 (1) (s 8 + q) (by clear * - hs1013481; omega) (by clear * - m0 hs1013481; omega)
    have l1013483 := L9 (0) (s 8 + q - 1) (by clear * - m7 hs1013475; omega) (by clear * - hs1013469; omega)
    have A1013484 := loc2u (s 1 - q)
    have w1013485 := Wc (s 1 - q) (s 1) (by ring)
    have w1013486 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (have hR := rU_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013484 (by clear * - m0 hs1013469; omega) (by clear * - m1 m2 m3 hs1013457; omega); clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013049 l1013050 w1013485 hR; omega)

theorem sub1013264 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012972 : s 6 + q = (s 9 + 0 * K))
    (hs1012996 : s 9 - q = (s 6 + 0 * K))
    (hs1013003 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)))
    (hs1013055 : s 4 + q = (s 7 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1012990 := L9 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m9 hlast hs1012972; omega)
  have l1012991 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1012994 := Wc (s 9 - q) (s 9) (by ring)
  have w1012995 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1012997 := L6 (0) (s 9 - q) (by clear * - hs1012972; omega) (by clear * - m6 hs1012972; omega)
  have l1012998 := L5 (0) (s 9 - q - 1) (by clear * - m5 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1013001 := Wc (s 3) (s 3 + q) (by ring)
  have w1013002 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1013049 := L6 (0) (s 3 + q) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have l1013050 := L6 (0) (s 3 + q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have w1013053 := Wc (s 4) (s 4 + q) (by ring)
  have w1013054 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1013262 := L7 (0) (s 4 + q) (by clear * - hs1013055; omega) (by clear * - m7 hs1013055; omega)
  have l1013263 := L6 (0) (s 4 + q - 1) (by clear * - m3 hs1013003; omega) (by clear * - hs1013055; omega)
  have A1013265 := loc2u (s 7 - q)
  have w1013266 := Wc (s 7 - q) (s 7) (by ring)
  have w1013267 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have hs1013268 : s 7 - q = (s 4 + 0 * K) := by clear * - hs1013055; omega
  clear A1013265
  have l1013269 := L4 (0) (s 7 - q) (by clear * - hs1013055; omega) (by clear * - m4 hs1013055; omega)
  have l1013270 := L3 (0) (s 7 - q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013055; omega)
  exact sub1013271 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012972 hs1012996 hs1013003 hs1013055 hs1013268

theorem sub1013051 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012972 : s 6 + q = (s 9 + 0 * K))
    (hs1012996 : s 9 - q = (s 6 + 0 * K))
    (hs1013003 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1012990 := L9 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m9 hlast hs1012972; omega)
  have l1012991 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1012994 := Wc (s 9 - q) (s 9) (by ring)
  have w1012995 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1012997 := L6 (0) (s 9 - q) (by clear * - hs1012972; omega) (by clear * - m6 hs1012972; omega)
  have l1012998 := L5 (0) (s 9 - q - 1) (by clear * - m5 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1013001 := Wc (s 3) (s 3 + q) (by ring)
  have w1013002 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1013049 := L6 (0) (s 3 + q) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have l1013050 := L6 (0) (s 3 + q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
  have A1013052 := loc2t (s 4 + q)
  have w1013053 := Wc (s 4) (s 4 + q) (by ring)
  have w1013054 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs1013055 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ s 4 + q = (s 7 + 0 * K) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013052 (by clear * - m3 hs1013003; omega) (by clear * - m4 m5 hs1012972; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 p4 p7 g3 g7 w1013002 l1013050 w1013054 hR; omega); (next => clear * - j3 j7 p4 p7 g3 g7 w1013002 l1013050 w1013054 hR; omega); (next => clear * - j4 j5 p5 p6 g4 g5 w1012971 l1012991 w1013054 hR; omega)
  clear A1013052
  rcases hs1013055 with hs1013055 | hs1013055
  ·
    have l1013056 := L6 (0) (s 4 + q) (by clear * - hs1013055; omega) (by clear * - hs1013055; omega)
    have l1013057 := L6 (0) (s 4 + q - 1) (by clear * - hs1013055; omega) (by clear * - hs1013055; omega)
    exact sub1013058 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012972 hs1012996 hs1013003 hs1013055
  ·
    have l1013262 := L7 (0) (s 4 + q) (by clear * - hs1013055; omega) (by clear * - m7 hs1013055; omega)
    have l1013263 := L6 (0) (s 4 + q - 1) (by clear * - m3 hs1013003; omega) (by clear * - hs1013055; omega)
    exact sub1013264 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012972 hs1012996 hs1013003 hs1013055

theorem sub1012999 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012972 : s 6 + q = (s 9 + 0 * K))
    (hs1012996 : s 9 - q = (s 6 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1012990 := L9 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m9 hlast hs1012972; omega)
  have l1012991 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1012994 := Wc (s 9 - q) (s 9) (by ring)
  have w1012995 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1012997 := L6 (0) (s 9 - q) (by clear * - hs1012972; omega) (by clear * - m6 hs1012972; omega)
  have l1012998 := L5 (0) (s 9 - q - 1) (by clear * - m5 hs1012972; omega) (by clear * - hs1012972; omega)
  have A1013000 := loc2t (s 3 + q)
  have w1013001 := Wc (s 3) (s 3 + q) (by ring)
  have w1013002 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1013003 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013000 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 hs1012972; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w1013002 hR; omega); (next => clear * - j3 g3 w1013002 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 p5 g3 g5 w1013001 w1013002 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1013001 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 p7 g3 g7 w1013001 w1013002 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1012991 w1013001 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1012991 w1013001 hR; omega)
  clear A1013000
  rcases hs1013003 with hs1013003 | hs1013003 | hs1013003 | hs1013003
  ·
    have l1013004 := L4 (0) (s 3 + q) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
    have l1013005 := L4 (0) (s 3 + q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
    have A1013006 := loc2t (s 9 + q)
    have w1013007 := Wc (s 9) (s 9 + q) (by ring)
    have w1013008 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013009 : ((s 4 + 1 * K) < s 9 + q ∧ s 9 + q < (s 5 + 1 * K)) := by have hR := rT_28_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013006 (by clear * - hA m5 m6 m7 m8 hs1012972 hs1013003; omega) (by clear * - m0 m1 m2 m9 hlast hs1013003; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j5 p5 p6 p9 g3 g5 w1012971 l1012991 w1013002 l1013005 w1013008 hR; omega); (next => clear * - j3 j5 p5 p6 p9 g3 g5 w1012971 l1012991 w1013002 l1013005 w1013008 hR; omega); (next => clear * - hR; omega)
    clear A1013006
    have l1013010 := L4 (1) (s 9 + q) (by clear * - hs1013009; omega) (by clear * - hs1013009; omega)
    have l1013011 := L4 (1) (s 9 + q - 1) (by clear * - hs1013009; omega) (by clear * - hs1013009; omega)
    have A1013012 := loc2t (s 0 + q)
    have w1013013 := Wc (s 0) (s 0 + q) (by ring)
    have w1013014 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013015 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m9 hlast hs1013003 hs1013009; omega
    clear A1013012
    have l1013016 := L4 (0) (s 0 + q) (by clear * - hs1013015; omega) (by clear * - hs1013015; omega)
    have l1013017 := L4 (0) (s 0 + q - 1) (by clear * - hs1013015; omega) (by clear * - hs1013015; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1013007 l1013010 w1013013 l1013016; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1013001 l1013004 w1013007 l1013010 w1013013 l1013016; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1013007 l1013010 w1013013 l1013016; omega
    have e3 : v 3 = 1 := by clear * - j3 g3 w1013001 w1013002 l1013004 l1013005; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1013007 l1013010 w1013013 l1013016; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1013007 l1013010 w1013013 l1013016; omega
    have e6 : v 6 = 2 := by clear * - j5 j6 j7 j8 p5 p6 p7 p8 p9 g5 g7 g8 w1012970 w1012971 l1012990 l1012991 w1013007 w1013008 l1013010 l1013011; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1013007 l1013010 w1013013 l1013016; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1013007 l1013010 w1013013 l1013016; omega
    have e9 : v 9 = 1 := by clear * - j9 g9 w1013007 w1013008 l1013010 l1013011; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
  ·
    have l1013018 := L6 (0) (s 3 + q) (by clear * - hs1013003; omega) (by clear * - m6 hs1013003; omega)
    have l1013019 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs1013003; omega) (by clear * - hs1013003; omega)
    have A1013020 := loc2u (s 6 - q)
    have w1013021 := Wc (s 6 - q) (s 6) (by ring)
    have w1013022 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1013023 : s 6 - q = (s 3 + 0 * K) := by clear * - hs1013003; omega
    clear A1013020
    have l1013024 := L3 (0) (s 6 - q) (by clear * - hs1013003; omega) (by clear * - m3 hs1013003; omega)
    have l1013025 := L2 (0) (s 6 - q - 1) (by clear * - m2 hs1013003; omega) (by clear * - hs1013003; omega)
    have A1013026 := loc2t (s 1 + q)
    have w1013027 := Wc (s 1) (s 1 + q) (by ring)
    have w1013028 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1013029 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013026 (by clear * - hA m0 m3 m4 m5 m9 hlast hs1012972 hs1013003; omega) (by clear * - m1 m2 hs1013003; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1012970 l1012990 w1013001 l1013018 w1013028 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1012970 l1012990 w1013001 l1013018 w1013028 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1013027 w1013028 hR; omega); (next => clear * - hR; omega)
    clear A1013026
    rcases hs1013029 with hs1013029 | hs1013029
    ·
      have l1013030 := L4 (0) (s 1 + q) (by clear * - hs1013029; omega) (by clear * - hs1013029; omega)
      have l1013031 := L4 (0) (s 1 + q - 1) (by clear * - hs1013029; omega) (by clear * - hs1013029; omega)
      have A1013032 := loc2t (s 9 + q)
      have w1013033 := Wc (s 9) (s 9 + q) (by ring)
      have w1013034 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      have hs1013035 : ((s 4 + 1 * K) < s 9 + q ∧ s 9 + q < (s 5 + 1 * K)) := by have hR := rT_28_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013032 (by clear * - hA m0 m5 m9 hlast hs1012972 hs1013003 hs1013029; omega) (by clear * - m0 m9 hlast hs1013029; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p5 p6 p9 p0 g1 g3 g5 w1012970 w1012971 l1012990 l1012991 w1013001 l1013018 w1013028 l1013031 w1013034 hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p5 p6 p9 p0 g1 g3 g5 w1012970 w1012971 l1012990 l1012991 w1013001 l1013018 w1013028 l1013031 w1013034 hR; omega); (next => clear * - hR; omega)
      clear A1013032
      have l1013036 := L4 (1) (s 9 + q) (by clear * - hs1013035; omega) (by clear * - hs1013035; omega)
      have l1013037 := L4 (1) (s 9 + q - 1) (by clear * - hs1013035; omega) (by clear * - hs1013035; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1013028 l1013031 w1013033 l1013036; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1013027 w1013028 l1013030 l1013031; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w1013028 l1013031 w1013033 l1013036; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p0 g1 g3 w1013028 l1013031 w1013033 l1013036; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p1 p0 g4 w1013028 l1013031 w1013033 l1013036; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1013028 l1013031 w1013033 l1013036; omega
      have e6 : v 6 = 2 := by clear * - j0 j5 j6 j7 j8 j9 k5 k7 k8 p1 p5 p6 p7 p8 p9 p0 g5 g7 g8 g9 w1013028 l1013031 w1013033 w1013034 l1013036 l1013037; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w1013028 l1013031 w1013033 l1013036; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1013028 l1013031 w1013033 l1013036; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1013033 w1013034 l1013036 l1013037; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
    ·
      have l1013038 := L5 (0) (s 1 + q) (by clear * - hs1013029; omega) (by clear * - hs1013029; omega)
      have l1013039 := L5 (0) (s 1 + q - 1) (by clear * - hs1013029; omega) (by clear * - hs1013029; omega)
      have A1013040 := loc2t (s 2 + q)
      have w1013041 := Wc (s 2) (s 2 + q) (by ring)
      have w1013042 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1013043 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m1 m2 hs1013003 hs1013029; omega
      clear A1013040
      have l1013044 := L5 (0) (s 2 + q) (by clear * - hs1013043; omega) (by clear * - hs1013043; omega)
      have l1013045 := L5 (0) (s 2 + q - 1) (by clear * - hs1013043; omega) (by clear * - hs1013043; omega)
      have A1013046 := loc2u (s 3 - q)
      have w1013047 := Wc (s 3 - q) (s 3) (by ring)
      have w1013048 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (have hR := rU_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013046 (by clear * - m0 m1 m2 m9 hlast hs1012972; omega) (by clear * - hA m3 m4 hs1012972 hs1013003 hs1013043; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 l1013018 w1013027 l1013038 w1013048 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013001 l1013018 w1013027 l1013038 w1013048 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013027 l1013038 w1013047 w1013048 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1012991 w1013047 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1012991 w1013047 hR; omega))
  ·
    have l1013049 := L6 (0) (s 3 + q) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
    have l1013050 := L6 (0) (s 3 + q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
    exact sub1013051 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012972 hs1012996 hs1013003
  ·
    have l1013487 := L7 (0) (s 3 + q) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
    have l1013488 := L7 (0) (s 3 + q - 1) (by clear * - hs1013003; omega) (by clear * - hs1013003; omega)
    have A1013489 := loc2u (s 6 - q)
    have w1013490 := Wc (s 6 - q) (s 6) (by ring)
    have w1013491 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1013492 : s 6 - q = (s 1 + 0 * K) := by have hR := rU_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013489 (by clear * - hq1 hs1012972; omega) (by clear * - m6 hs1013003; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j7 p4 p5 p6 p7 g4 g5 g7 w1012970 l1012990 w1013001 l1013487 w1013491 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w1013490 w1013491 hR; omega); (next => clear * - j4 j5 j7 p4 p5 p6 p7 g4 g5 g7 w1013001 l1013487 w1013490 w1013491 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1013001 w1013002 l1013487 l1013488 w1013491 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1013001 w1013002 l1013487 l1013488 w1013491 hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w1013001 l1013487 w1013490 hR; omega)
    clear A1013489
    have l1013493 := L1 (0) (s 6 - q) (by clear * - hs1013492; omega) (by clear * - m1 hs1013492; omega)
    have l1013494 := L0 (0) (s 6 - q - 1) (by clear * - m0 hs1013492; omega) (by clear * - hs1013492; omega)
    have A1013495 := loc2t (s 1 + q)
    have w1013496 := Wc (s 1) (s 1 + q) (by ring)
    have w1013497 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1013498 : s 1 + q = (s 6 + 0 * K) := by clear * - hs1013492; omega
    clear A1013495
    have l1013499 := L6 (0) (s 1 + q) (by clear * - hs1013492; omega) (by clear * - m6 hs1013492; omega)
    have l1013500 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs1013492; omega) (by clear * - hs1013492; omega)
    have A1013501 := loc2u (s 1 - q)
    have w1013502 := Wc (s 1 - q) (s 1) (by ring)
    have w1013503 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1013504 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by have hR := rU_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013501 (by clear * - m0 m9 hlast hs1012972; omega) (by clear * - hA m1 m2 m3 m4 m5 hs1012972 hs1013492; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j4 j5 j7 p1 p4 p5 p6 p7 g4 g5 g7 w1013001 l1013487 w1013491 l1013494 w1013503 hR; omega); (next => clear * - j4 j5 j7 p1 p4 p5 p6 p7 g4 g5 g7 w1013001 l1013487 w1013491 l1013494 w1013503 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013487 l1013488 w1013502 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013487 l1013488 w1013502 hR; omega)
    clear A1013501
    have l1013505 := L7 (-1) (s 1 - q) (by clear * - hs1013504; omega) (by clear * - hs1013504; omega)
    have l1013506 := L7 (-1) (s 1 - q - 1) (by clear * - hs1013504; omega) (by clear * - hs1013504; omega)
    have A1013507 := loc2t (s 4 + q)
    have w1013508 := Wc (s 4) (s 4 + q) (by ring)
    have w1013509 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1013510 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013507 (by clear * - m3 hs1013003; omega) (by clear * - m4 m5 hs1012972; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p5 p6 g4 g5 w1012971 l1012991 w1013509 hR; omega)
    clear A1013507
    rcases hs1013510 with hs1013510 | hs1013510
    ·
      have l1013511 := L7 (0) (s 4 + q) (by clear * - hs1013510; omega) (by clear * - hs1013510; omega)
      have l1013512 := L7 (0) (s 4 + q - 1) (by clear * - hs1013510; omega) (by clear * - hs1013510; omega)
      have A1013513 := loc2t (s 5 + q)
      have w1013514 := Wc (s 5) (s 5 + q) (by ring)
      have w1013515 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1013516 : s 5 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013513 (by clear * - m3 m4 hs1013003; omega) (by clear * - m5 hs1012972; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w1013001 l1013487 w1013514 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1013513
      rcases hs1013516 with hs1013516 | hs1013516
      ·
        have l1013517 := L8 (0) (s 5 + q) (by clear * - hs1013516; omega) (by clear * - m5 hs1012972; omega)
        have l1013518 := L7 (0) (s 5 + q - 1) (by clear * - m3 m4 hs1013003; omega) (by clear * - hs1013516; omega)
        have A1013519 := loc2t (s 7 + q)
        have w1013520 := Wc (s 7) (s 7 + q) (by ring)
        have w1013521 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs1013522 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) ∨ s 7 + q = (s 0 + 1 * K) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013519 (by clear * - m6 hs1012972; omega) (by clear * - hs1013504; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j7 p4 p5 p6 g4 g5 g7 w1013001 l1013487 w1013491 l1013494 w1013521 hR; omega)
        clear A1013519
        rcases hs1013522 with hs1013522 | hs1013522
        ·
          have l1013523 := L9 (0) (s 7 + q) (by clear * - hs1013522; omega) (by clear * - hs1013522; omega)
          have l1013524 := L9 (0) (s 7 + q - 1) (by clear * - hs1013522; omega) (by clear * - hs1013522; omega)
          have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1013503 l1013506 w1013520 l1013523; omega
          have e1 : v 1 = 1 := by clear * - j1 g1 w1013502 w1013503 l1013505 l1013506; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w1013503 l1013506 w1013520 l1013523; omega
          have e3 : v 3 = 1 := by clear * - j3 g3 w1013001 w1013002 l1013487 l1013488; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p1 p0 g4 w1013503 l1013506 w1013520 l1013523; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1013503 l1013506 w1013520 l1013523; omega
          have e6 : v 6 = 2 := by clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 g4 g5 g7 w1012970 l1012990 w1013001 l1013487 w1013491 l1013494 w1013503 l1013506 w1013520 l1013523; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w1013503 l1013506 w1013520 l1013523; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1013503 l1013506 w1013520 l1013523; omega
          have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p1 p8 p9 p0 g9 w1013503 l1013506 w1013520 l1013523; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
        ·
          have l1013525 := L0 (1) (s 7 + q) (by clear * - hs1013522; omega) (by clear * - hs1013504; omega)
          have l1013526 := L9 (0) (s 7 + q - 1) (by clear * - m6 hs1012972; omega) (by clear * - hs1013522; omega)
          have A1013527 := loc2t (s 8 + q)
          have w1013528 := Wc (s 8) (s 8 + q) (by ring)
          have w1013529 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
          have hs1013530 : s 8 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) ∨ s 8 + q = (s 4 + 1 * K) ∨ ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) := by have hR := rT_24_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013527 (by clear * - hs1013504; omega) (by clear * - hq1 hs1013516; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j4 j5 p4 p5 p6 g1 g4 g5 w1012971 l1012991 w1013001 l1013487 w1013503 l1013506 w1013528 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1012991 w1013528 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1012991 w1013528 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
          clear A1013527
          rcases hs1013530 with hs1013530 | hs1013530 | hs1013530 | hs1013530
          ·
            have l1013531 := L2 (1) (s 8 + q) (by clear * - hs1013530; omega) (by clear * - m2 hs1013530; omega)
            have l1013532 := L1 (1) (s 8 + q - 1) (by clear * - hs1013504; omega) (by clear * - hs1013530; omega)
            rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p0 g0 w1012970 l1012990 w1013490 l1013493 w1013502 w1013503 l1013505 l1013506; omega) with h1013533 | h1013533
            ·
              have e0 : v 0 = -2 := by clear * - h1013533; omega
              have e1 : v 1 = 1 := by clear * - j1 g1 w1013502 w1013503 l1013505 l1013506; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1013002 l1013488 w1013502 l1013505; omega
              have e3 : v 3 = 1 := by clear * - j3 g3 w1013001 w1013002 l1013487 l1013488; omega
              have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1013001 l1013487 w1013508 l1013511; omega
              have e5 : v 5 = -1 := by clear * - j4 j5 p1 p4 p5 p6 g4 g5 w1013001 l1013487 w1013491 l1013494 w1013503 l1013506; omega
              have e6 : v 6 = 2 := by clear * - j0 j4 j5 j6 p1 p4 p5 p6 p0 g4 g5 w1012970 l1012990 w1013001 l1013487 w1013490 w1013491 l1013493 l1013494 w1013502 w1013503 l1013505 l1013506 h1013533; omega
              have e7 : v 7 = -1 := by clear * - j7 p7 g7 w1013490 l1013493 w1013502 l1013505; omega
              have e8 : v 8 = -1 := by clear * - j8 p3 p8 g8 w1013002 l1013488 w1013528 l1013531; omega
              have e9 : v 9 = 2 := by clear * - j0 j4 j5 j9 p1 p3 p4 p5 p6 p9 p0 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013487 l1013488 w1013491 l1013494 w1013503 l1013506 w1013528 l1013531 h1013533; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T6
            ·
              have e0 : v 0 = -1 := by clear * - h1013533; omega
              have e1 : v 1 = 1 := by clear * - j1 g1 w1013502 w1013503 l1013505 l1013506; omega
              have e2 : v 2 = -1 := by clear * - k2 g2 h1013533; omega
              have e3 : v 3 = 1 := by clear * - j3 g3 w1013001 w1013002 l1013487 l1013488; omega
              have e4 : v 4 = -1 := by clear * - k4 g4 h1013533; omega
              have e5 : v 5 = -1 := by clear * - k5 g5 h1013533; omega
              have e6 : v 6 = 2 := by clear * - j3 j4 j5 j6 j7 k4 k5 k7 p4 p5 p6 p7 g3 g4 g5 g7 w1013001 w1013002 l1013487 l1013488 h1013533; omega
              have e7 : v 7 = -1 := by clear * - k7 g7 h1013533; omega
              have e8 : v 8 = -1 := by clear * - k8 g8 h1013533; omega
              have e9 : v 9 = 1 := by clear * - j0 j1 j9 p1 p3 p9 p0 g1 g9 w1013002 l1013488 w1013502 l1013505 w1013528 l1013531 h1013533; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
          ·
            have l1013534 := L2 (1) (s 8 + q) (by clear * - hs1013530; omega) (by clear * - hs1013530; omega)
            have l1013535 := L2 (1) (s 8 + q - 1) (by clear * - hs1013530; omega) (by clear * - hs1013530; omega)
            rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p0 g0 w1012970 l1012990 w1013490 l1013493 w1013502 w1013503 l1013505 l1013506; omega) with h1013536 | h1013536
            ·
              have e0 : v 0 = -2 := by clear * - h1013536; omega
              have e1 : v 1 = 1 := by clear * - j1 g1 w1013502 w1013503 l1013505 l1013506; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1013002 l1013488 w1013502 l1013505; omega
              have e3 : v 3 = 1 := by clear * - j3 g3 w1013001 w1013002 l1013487 l1013488; omega
              have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1013001 l1013487 w1013508 l1013511; omega
              have e5 : v 5 = -1 := by clear * - j4 j5 p1 p4 p5 p6 g4 g5 w1013001 l1013487 w1013491 l1013494 w1013503 l1013506; omega
              have e6 : v 6 = 2 := by clear * - j0 j4 j5 j6 p1 p4 p5 p6 p0 g4 g5 w1012970 l1012990 w1013001 l1013487 w1013490 w1013491 l1013493 l1013494 w1013502 w1013503 l1013505 l1013506 h1013536; omega
              have e7 : v 7 = -1 := by clear * - j7 p7 g7 w1013490 l1013493 w1013502 l1013505; omega
              have e8 : v 8 = -1 := by clear * - j8 p3 p8 g8 w1013002 l1013488 w1013528 l1013534; omega
              have e9 : v 9 = 2 := by clear * - j0 j4 j5 j9 p1 p3 p4 p5 p6 p9 p0 g4 g5 w1012971 l1012991 w1013001 w1013002 l1013487 l1013488 w1013491 l1013494 w1013503 l1013506 w1013528 l1013534 h1013536; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T6
            ·
              have e0 : v 0 = -1 := by clear * - h1013536; omega
              have e1 : v 1 = 1 := by clear * - j1 g1 w1013502 w1013503 l1013505 l1013506; omega
              have e2 : v 2 = -1 := by clear * - k2 g2 h1013536; omega
              have e3 : v 3 = 1 := by clear * - j3 g3 w1013001 w1013002 l1013487 l1013488; omega
              have e4 : v 4 = -1 := by clear * - k4 g4 h1013536; omega
              have e5 : v 5 = -1 := by clear * - k5 g5 h1013536; omega
              have e6 : v 6 = 2 := by clear * - j3 j4 j5 j6 j7 k4 k5 k7 p4 p5 p6 p7 g3 g4 g5 g7 w1013001 w1013002 l1013487 l1013488 h1013536; omega
              have e7 : v 7 = -1 := by clear * - k7 g7 h1013536; omega
              have e8 : v 8 = -1 := by clear * - k8 g8 h1013536; omega
              have e9 : v 9 = 1 := by clear * - j0 j1 j9 p1 p3 p9 p0 g1 g9 w1013002 l1013488 w1013502 l1013505 w1013528 l1013534 h1013536; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
          ·
            have l1013537 := L4 (1) (s 8 + q) (by clear * - hs1013530; omega) (by clear * - m4 hs1013530; omega)
            have l1013538 := L3 (1) (s 8 + q - 1) (by clear * - m3 hs1013530; omega) (by clear * - hs1013530; omega)
            rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p0 g0 w1012970 l1012990 w1013490 l1013493 w1013502 w1013503 l1013505 l1013506; omega) with h1013539 | h1013539
            ·
              have e0 : v 0 = -2 := by clear * - h1013539; omega
              have e1 : v 1 = 1 := by clear * - j1 g1 w1013502 w1013503 l1013505 l1013506; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1013002 l1013488 w1013502 l1013505; omega
              have e3 : v 3 = 1 := by clear * - j3 g3 w1013001 w1013002 l1013487 l1013488; omega
              have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1013001 l1013487 w1013508 l1013511; omega
              have e5 : v 5 = -1 := by clear * - j5 p5 p6 g5 w1012971 l1012991 w1013528 l1013537; omega
              have e6 : v 6 = 2 := by clear * - j0 j4 j5 j6 p1 p4 p5 p6 p0 g4 g5 w1012970 l1012990 w1013001 l1013487 w1013490 w1013491 l1013493 l1013494 w1013502 w1013503 l1013505 l1013506 h1013539; omega
              have e7 : v 7 = -1 := by clear * - j7 p7 g7 w1013490 l1013493 w1013502 l1013505; omega
              have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1013508 l1013511 w1013528 l1013537; omega
              have e9 : v 9 = 2 := by clear * - j0 j4 j5 j9 p1 p4 p5 p6 p9 p0 g4 g5 w1012971 l1012991 w1013001 l1013487 w1013491 l1013494 w1013503 l1013506 w1013528 l1013537 h1013539; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T6
            ·
              have e0 : v 0 = -1 := by clear * - h1013539; omega
              have e1 : v 1 = 1 := by clear * - j1 g1 w1013502 w1013503 l1013505 l1013506; omega
              have e2 : v 2 = -1 := by clear * - k2 g2 h1013539; omega
              have e3 : v 3 = 1 := by clear * - j3 g3 w1013001 w1013002 l1013487 l1013488; omega
              have e4 : v 4 = -1 := by clear * - k4 g4 h1013539; omega
              have e5 : v 5 = -1 := by clear * - k5 g5 h1013539; omega
              have e6 : v 6 = 2 := by clear * - j3 j4 j5 j6 j7 k4 k5 k7 p4 p5 p6 p7 g3 g4 g5 g7 w1013001 w1013002 l1013487 l1013488 h1013539; omega
              have e7 : v 7 = -1 := by clear * - k7 g7 h1013539; omega
              have e8 : v 8 = -1 := by clear * - k8 g8 h1013539; omega
              have e9 : v 9 = 1 := by clear * - j0 j1 j3 j4 j9 k4 p1 p4 p9 p0 g1 g3 g9 w1013002 l1013488 w1013502 l1013505 w1013528 l1013537 h1013539; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
          ·
            have l1013540 := L4 (1) (s 8 + q) (by clear * - hs1013530; omega) (by clear * - hs1013530; omega)
            have l1013541 := L4 (1) (s 8 + q - 1) (by clear * - hs1013530; omega) (by clear * - hs1013530; omega)
            rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p0 g0 w1012970 l1012990 w1013490 l1013493 w1013502 w1013503 l1013505 l1013506; omega) with h1013542 | h1013542
            ·
              have e0 : v 0 = -2 := by clear * - h1013542; omega
              have e1 : v 1 = 1 := by clear * - j1 g1 w1013502 w1013503 l1013505 l1013506; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1013002 l1013488 w1013502 l1013505; omega
              have e3 : v 3 = 1 := by clear * - j3 g3 w1013001 w1013002 l1013487 l1013488; omega
              have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1013001 l1013487 w1013508 l1013511; omega
              have e5 : v 5 = -1 := by clear * - j5 p5 p6 g5 w1012971 l1012991 w1013528 l1013540; omega
              have e6 : v 6 = 2 := by clear * - j0 j4 j5 j6 p1 p4 p5 p6 p0 g4 g5 w1012970 l1012990 w1013001 l1013487 w1013490 w1013491 l1013493 l1013494 w1013502 w1013503 l1013505 l1013506 h1013542; omega
              have e7 : v 7 = -1 := by clear * - j7 p7 g7 w1013490 l1013493 w1013502 l1013505; omega
              have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1013508 l1013511 w1013528 l1013540; omega
              have e9 : v 9 = 2 := by clear * - j0 j4 j5 j9 p1 p4 p5 p6 p9 p0 g4 g5 w1012971 l1012991 w1013001 l1013487 w1013491 l1013494 w1013503 l1013506 w1013528 l1013540 h1013542; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T6
            ·
              have e0 : v 0 = -1 := by clear * - h1013542; omega
              have e1 : v 1 = 1 := by clear * - j1 g1 w1013502 w1013503 l1013505 l1013506; omega
              have e2 : v 2 = -1 := by clear * - k2 g2 h1013542; omega
              have e3 : v 3 = 1 := by clear * - j3 g3 w1013001 w1013002 l1013487 l1013488; omega
              have e4 : v 4 = -1 := by clear * - k4 g4 h1013542; omega
              have e5 : v 5 = -1 := by clear * - k5 g5 h1013542; omega
              have e6 : v 6 = 2 := by clear * - j3 j4 j5 j6 j7 k4 k5 k7 p4 p5 p6 p7 g3 g4 g5 g7 w1013001 w1013002 l1013487 l1013488 h1013542; omega
              have e7 : v 7 = -1 := by clear * - k7 g7 h1013542; omega
              have e8 : v 8 = -1 := by clear * - k8 g8 h1013542; omega
              have e9 : v 9 = 1 := by clear * - j0 j1 j3 j4 j9 k4 p1 p4 p9 p0 g1 g3 g9 w1013002 l1013488 w1013502 l1013505 w1013528 l1013540 h1013542; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
      ·
        have l1013543 := L8 (0) (s 5 + q) (by clear * - hs1013516; omega) (by clear * - hs1013516; omega)
        have l1013544 := L8 (0) (s 5 + q - 1) (by clear * - hs1013516; omega) (by clear * - hs1013516; omega)
        rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p0 g0 w1012970 l1012990 w1013490 l1013493 w1013502 w1013503 l1013505 l1013506; omega) with h1013545 | h1013545
        ·
          have e0 : v 0 = -2 := by clear * - h1013545; omega
          have e1 : v 1 = 1 := by clear * - j1 g1 w1013502 w1013503 l1013505 l1013506; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1013002 l1013488 w1013502 l1013505; omega
          have e3 : v 3 = 1 := by clear * - j3 g3 w1013001 w1013002 l1013487 l1013488; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1013001 l1013487 w1013508 l1013511; omega
          have e5 : v 5 = -1 := by clear * - j4 j5 p1 p4 p5 p6 g4 g5 w1013001 l1013487 w1013491 l1013494 w1013503 l1013506; omega
          have e6 : v 6 = 2 := by clear * - j0 j4 j5 j6 p1 p4 p5 p6 p0 g4 g5 w1012970 l1012990 w1013001 l1013487 w1013490 w1013491 l1013493 l1013494 w1013502 w1013503 l1013505 l1013506 h1013545; omega
          have e7 : v 7 = -1 := by clear * - j7 p7 g7 w1013490 l1013493 w1013502 l1013505; omega
          have e8 : v 8 = -1 := by clear * - j5 j8 p1 p6 p8 g5 g8 w1013491 l1013494 w1013503 l1013506 w1013515 l1013544; omega
          have e9 : v 9 = 2 := by clear * - j0 j4 j5 j9 p1 p4 p5 p6 p9 p0 g4 g5 w1012971 l1012991 w1013001 l1013487 w1013491 l1013494 w1013503 l1013506 w1013515 l1013544 h1013545; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T6
        ·
          have e0 : v 0 = -1 := by clear * - h1013545; omega
          have e1 : v 1 = 1 := by clear * - j1 g1 w1013502 w1013503 l1013505 l1013506; omega
          have e2 : v 2 = -1 := by clear * - k2 g2 h1013545; omega
          have e3 : v 3 = 1 := by clear * - j1 j2 j3 k2 p2 p3 g1 g3 w1013001 l1013487 w1013503 l1013506 h1013545; omega
          have e4 : v 4 = -1 := by clear * - k4 g4 h1013545; omega
          have e5 : v 5 = -1 := by clear * - k5 g5 h1013545; omega
          have e6 : v 6 = 2 := by clear * - j0 j4 j5 j6 j7 p4 p5 p6 p7 p0 g4 g5 g7 w1012970 l1012990 w1013001 l1013487 w1013491 l1013494 h1013545; omega
          have e7 : v 7 = -1 := by clear * - k7 g7 h1013545; omega
          have e8 : v 8 = -1 := by clear * - k8 g8 h1013545; omega
          have e9 : v 9 = 1 := by clear * - j0 j5 j9 p6 p9 p0 g5 g9 w1013491 l1013494 w1013515 l1013544 h1013545; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
    ·
      have l1013546 := L8 (0) (s 4 + q) (by clear * - hs1013510; omega) (by clear * - m4 m5 hs1012972; omega)
      have l1013547 := L7 (0) (s 4 + q - 1) (by clear * - m3 hs1013003; omega) (by clear * - hs1013510; omega)
      rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p0 g0 w1012970 l1012990 w1013490 l1013493 w1013502 w1013503 l1013505 l1013506; omega) with h1013548 | h1013548
      ·
        have e0 : v 0 = -2 := by clear * - h1013548; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1013502 w1013503 l1013505 l1013506; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1013002 l1013488 w1013502 l1013505; omega
        have e3 : v 3 = 1 := by clear * - j3 g3 w1013001 w1013002 l1013487 l1013488; omega
        have e4 : v 4 = -1 := by clear * - j4 j5 p1 p4 p5 p6 g4 g5 w1013001 l1013487 w1013491 l1013494 w1013503 l1013506; omega
        have e5 : v 5 = -1 := by clear * - j4 j5 p1 p4 p5 p6 g4 g5 w1013001 l1013487 w1013491 l1013494 w1013503 l1013506; omega
        have e6 : v 6 = 2 := by clear * - j0 j4 j5 j6 p1 p4 p5 p6 p0 g4 g5 w1012970 l1012990 w1013001 l1013487 w1013490 w1013491 l1013493 l1013494 w1013502 w1013503 l1013505 l1013506 h1013548; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 g7 w1013490 l1013493 w1013502 l1013505; omega
        have e8 : v 8 = -1 := by clear * - j5 j8 p1 p5 p6 p8 g5 g8 w1013491 l1013494 w1013503 l1013506 w1013508 l1013546; omega
        have e9 : v 9 = 2 := by clear * - j0 j4 j5 j9 p1 p4 p5 p6 p9 p0 g4 g5 w1012971 l1012991 w1013001 l1013487 w1013491 l1013494 w1013503 l1013506 w1013508 l1013546 h1013548; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T6
      ·
        have e0 : v 0 = -1 := by clear * - h1013548; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1013502 w1013503 l1013505 l1013506; omega
        have e2 : v 2 = -1 := by clear * - k2 g2 h1013548; omega
        have e3 : v 3 = 1 := by clear * - j1 j2 j3 k2 p2 p3 g1 g3 w1013001 l1013487 w1013503 l1013506 h1013548; omega
        have e4 : v 4 = -1 := by clear * - k4 g4 h1013548; omega
        have e5 : v 5 = -1 := by clear * - k5 g5 h1013548; omega
        have e6 : v 6 = 2 := by clear * - j0 j4 j5 j6 j7 p4 p5 p6 p7 p0 g4 g5 g7 w1012970 l1012990 w1013001 l1013487 w1013491 l1013494 h1013548; omega
        have e7 : v 7 = -1 := by clear * - k7 g7 h1013548; omega
        have e8 : v 8 = -1 := by clear * - k8 g8 h1013548; omega
        have e9 : v 9 = 1 := by clear * - j0 j5 j9 p5 p6 p9 p0 g5 g9 w1013491 l1013494 w1013508 l1013546 h1013548; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69

theorem sub1012992 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012972 : s 6 + q = (s 9 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1012990 := L9 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m9 hlast hs1012972; omega)
  have l1012991 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1012972; omega) (by clear * - hs1012972; omega)
  have A1012993 := loc2u (s 9 - q)
  have w1012994 := Wc (s 9 - q) (s 9) (by ring)
  have w1012995 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have hs1012996 : s 9 - q = (s 6 + 0 * K) := by clear * - hs1012972; omega
  clear A1012993
  have l1012997 := L6 (0) (s 9 - q) (by clear * - hs1012972; omega) (by clear * - m6 hs1012972; omega)
  have l1012998 := L5 (0) (s 9 - q - 1) (by clear * - m5 hs1012972; omega) (by clear * - hs1012972; omega)
  exact sub1012999 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012972 hs1012996

theorem sub1013651 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012972 : s 6 + q = (s 1 + 1 * K))
    (hs1013648 : s 1 - q = (s 6 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1013642 := L1 (1) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m1 hs1012972; omega)
  have l1013643 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs1012972; omega) (by clear * - hs1012972; omega)
  have w1013646 := Wc (s 1 - q) (s 1) (by ring)
  have w1013647 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l1013649 := L6 (-1) (s 1 - q) (by clear * - hs1013648; omega) (by clear * - m6 hs1012972; omega)
  have l1013650 := L5 (-1) (s 1 - q - 1) (by clear * - m5 hs1012972; omega) (by clear * - hs1013648; omega)
  have A1013652 := loc2t (s 1 + q)
  have w1013653 := Wc (s 1) (s 1 + q) (by ring)
  have w1013654 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1013655 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 3 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_4_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013652 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012972; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w1013654 hR; omega); (next => clear * - j1 g1 w1013654 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p1 p4 p5 p6 g4 g5 w1012971 l1013643 w1013654 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w1013653 w1013654 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1013653 w1013654 hR; omega); (next => clear * - hR; omega)
  clear A1013652
  rcases hs1013655 with hs1013655 | hs1013655 | hs1013655 | hs1013655
  ·
    have l1013656 := L2 (0) (s 1 + q) (by clear * - hs1013655; omega) (by clear * - hs1013655; omega)
    have l1013657 := L2 (0) (s 1 + q - 1) (by clear * - hs1013655; omega) (by clear * - hs1013655; omega)
    have A1013658 := loc2t (s 9 + q)
    have w1013659 := Wc (s 9) (s 9 + q) (by ring)
    have w1013660 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013661 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013658 (by clear * - m6 m7 m8 hs1012972; omega) (by clear * - m0 m9 hlast hs1013655; omega); rcases hR with hR | hR | hR; (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012970 l1013642 w1013660 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012970 l1013642 w1013660 hR; omega); (next => clear * - hR; omega)
    clear A1013658
    have l1013662 := L2 (1) (s 9 + q) (by clear * - hs1013661; omega) (by clear * - hs1013661; omega)
    have l1013663 := L2 (1) (s 9 + q - 1) (by clear * - hs1013661; omega) (by clear * - hs1013661; omega)
    have A1013664 := loc2t (s 0 + q)
    have w1013665 := Wc (s 0) (s 0 + q) (by ring)
    have w1013666 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013667 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - m0 m9 hlast hs1013655 hs1013661; omega
    clear A1013664
    have l1013668 := L2 (0) (s 0 + q) (by clear * - hs1013667; omega) (by clear * - hs1013667; omega)
    have l1013669 := L2 (0) (s 0 + q - 1) (by clear * - hs1013667; omega) (by clear * - hs1013667; omega)
    have A1013670 := loc2t (s 3 + q)
    have w1013671 := Wc (s 3) (s 3 + q) (by ring)
    have w1013672 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1013673 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) ∨ s 3 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013670 (by clear * - hA m0 m6 m7 m8 m9 hlast hs1012972 hs1013655; omega) (by clear * - m3 m4 m5 hs1012972; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 p3 p7 p8 p9 g7 g8 w1013660 l1013663 w1013672 hR; omega); (next => clear * - j3 j7 p7 g3 g7 w1013671 w1013672 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j8 p1 p3 p4 p5 p6 p8 g4 g5 g8 w1012971 l1013643 w1013654 l1013657 w1013671 w1013672 hR; omega); (next => clear * - j4 j5 j7 j8 p1 p4 p5 p6 p7 p8 g4 g5 g7 g8 w1012970 w1012971 l1013642 l1013643 w1013653 w1013654 l1013656 l1013657 w1013671 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1013653 l1013656 w1013671 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1013653 l1013656 w1013671 hR; omega)
    clear A1013670
    rcases hs1013673 with hs1013673 | hs1013673 | hs1013673
    ·
      have l1013674 := L7 (0) (s 3 + q) (by clear * - hs1013673; omega) (by clear * - hs1013673; omega)
      have l1013675 := L7 (0) (s 3 + q - 1) (by clear * - hs1013673; omega) (by clear * - hs1013673; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1013654 l1013657 w1013659 l1013662; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1013653 w1013654 l1013656 l1013657; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w1013654 l1013657 w1013659 l1013662; omega
      have e3 : v 3 = 1 := by clear * - j3 g3 w1013671 w1013672 l1013674 l1013675; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p1 p0 g4 w1013654 l1013657 w1013659 l1013662; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1013654 l1013657 w1013659 l1013662; omega
      have e6 : v 6 = 2 := by clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 g4 g5 g7 w1012970 w1012971 l1013642 l1013643 w1013653 w1013654 l1013656 l1013657 w1013671 l1013674; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w1013654 l1013657 w1013659 l1013662; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1013654 l1013657 w1013659 l1013662; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1013659 w1013660 l1013662 l1013663; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
    ·
      have l1013676 := L9 (0) (s 3 + q) (by clear * - hs1013673; omega) (by clear * - m9 hlast hs1013673; omega)
      have l1013677 := L8 (0) (s 3 + q - 1) (by clear * - m8 hs1013673; omega) (by clear * - hs1013673; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1013654 l1013657 w1013659 l1013662; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1013653 w1013654 l1013656 l1013657; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w1013654 l1013657 w1013659 l1013662; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1013659 l1013662 w1013671 l1013676; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p1 p0 g4 w1013654 l1013657 w1013659 l1013662; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1013654 l1013657 w1013659 l1013662; omega
      have e6 : v 6 = 2 := by clear * - j4 j5 j6 j7 j8 p1 p4 p5 p6 p7 p8 p9 g4 g5 g7 g8 w1012970 w1012971 l1013642 l1013643 w1013653 w1013654 l1013656 l1013657 w1013659 w1013660 l1013662 l1013663 w1013671 l1013676; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w1013654 l1013657 w1013659 l1013662; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1013654 l1013657 w1013659 l1013662; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1013659 w1013660 l1013662 l1013663; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
    ·
      have l1013678 := L9 (0) (s 3 + q) (by clear * - hs1013673; omega) (by clear * - hs1013673; omega)
      have l1013679 := L9 (0) (s 3 + q - 1) (by clear * - hs1013673; omega) (by clear * - hs1013673; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1013654 l1013657 w1013659 l1013662; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1013653 w1013654 l1013656 l1013657; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w1013654 l1013657 w1013659 l1013662; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1013659 l1013662 w1013671 l1013678; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p1 p0 g4 w1013654 l1013657 w1013659 l1013662; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1013654 l1013657 w1013659 l1013662; omega
      have e6 : v 6 = 2 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k7 k8 p3 p4 p5 p6 p7 p8 p9 p0 g3 g4 g5 g7 g8 g9 w1013660 l1013663 w1013665 l1013668 w1013671 w1013672 l1013678 l1013679; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w1013654 l1013657 w1013659 l1013662; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1013654 l1013657 w1013659 l1013662; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1013659 w1013660 l1013662 l1013663; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
  ·
    have l1013680 := L3 (0) (s 1 + q) (by clear * - hs1013655; omega) (by clear * - m3 hs1013655; omega)
    have l1013681 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs1013655; omega) (by clear * - hs1013655; omega)
    have A1013682 := loc2t (s 9 + q)
    have w1013683 := Wc (s 9) (s 9 + q) (by ring)
    have w1013684 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013685 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013682 (by clear * - m6 m7 m8 hs1012972; omega) (by clear * - m0 m9 hlast hs1013655; omega); rcases hR with hR | hR | hR; (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012970 l1013642 w1013684 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012970 l1013642 w1013684 hR; omega); (next => clear * - hR; omega)
    clear A1013682
    have l1013686 := L2 (1) (s 9 + q) (by clear * - hs1013685; omega) (by clear * - hs1013685; omega)
    have l1013687 := L2 (1) (s 9 + q - 1) (by clear * - hs1013685; omega) (by clear * - hs1013685; omega)
    have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1013654 l1013681 w1013683 l1013686; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 p0 g1 w1013654 l1013681 w1013683 l1013686; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w1013654 l1013681 w1013683 l1013686; omega
    have e3 : v 3 = 1 := by clear * - j0 j2 j3 k2 p1 p2 p3 p0 g3 w1013653 w1013654 l1013680 l1013681 w1013683 l1013686; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p1 p0 g4 w1013654 l1013681 w1013683 l1013686; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1013654 l1013681 w1013683 l1013686; omega
    have e6 : v 6 = 2 := by clear * - j0 j2 j4 j5 j6 j7 j8 k2 p1 p2 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g8 w1012970 w1012971 l1013642 l1013643 w1013653 w1013654 l1013680 l1013681 w1013683 w1013684 l1013686 l1013687; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w1013654 l1013681 w1013683 l1013686; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1013654 l1013681 w1013683 l1013686; omega
    have e9 : v 9 = 1 := by clear * - j9 g9 w1013683 w1013684 l1013686 l1013687; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
  ·
    have l1013688 := L4 (0) (s 1 + q) (by clear * - hs1013655; omega) (by clear * - hs1013655; omega)
    have l1013689 := L4 (0) (s 1 + q - 1) (by clear * - hs1013655; omega) (by clear * - hs1013655; omega)
    have A1013690 := loc2t (s 9 + q)
    have w1013691 := Wc (s 9) (s 9 + q) (by ring)
    have w1013692 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013693 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) ∨ s 9 + q = (s 3 + 1 * K) ∨ ((s 4 + 1 * K) < s 9 + q ∧ s 9 + q < (s 5 + 1 * K)) := by have hR := rT_24_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013690 (by clear * - m6 m7 m8 hs1012972; omega) (by clear * - m0 m9 hlast hs1013655; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012970 l1013642 w1013692 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012970 l1013642 w1013692 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j7 j8 k2 p1 p2 p3 p7 p8 p9 p0 g3 g7 g8 w1012970 l1013642 w1013653 w1013654 l1013688 l1013689 w1013691 w1013692 hR; omega); (next => clear * - j0 j2 j3 j7 j8 k2 p1 p2 p3 p7 p8 p9 p0 g3 g7 g8 w1012970 l1013642 w1013654 l1013689 w1013691 w1013692 hR; omega); (next => clear * - hR; omega)
    clear A1013690
    rcases hs1013693 with hs1013693 | hs1013693 | hs1013693
    ·
      have l1013694 := L2 (1) (s 9 + q) (by clear * - hs1013693; omega) (by clear * - hs1013693; omega)
      have l1013695 := L2 (1) (s 9 + q - 1) (by clear * - hs1013693; omega) (by clear * - hs1013693; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 p0 g0 g2 w1013653 w1013654 l1013688 l1013689 w1013691 l1013694; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1013653 w1013654 l1013688 l1013689; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 p0 g2 w1013653 w1013654 l1013688 l1013689 w1013691 l1013694; omega
      have e3 : v 3 = 1 := by clear * - j0 j3 j4 k4 p1 p3 p4 p0 g3 w1013654 l1013689 w1013691 l1013694; omega
      have e4 : v 4 = -1 := by clear * - j0 j2 k4 p1 p2 p0 g2 g4 w1013653 w1013654 l1013688 l1013689 w1013691 l1013694; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 p0 g2 g5 w1013653 w1013654 l1013688 l1013689 w1013691 l1013694; omega
      have e6 : v 6 = 2 := by clear * - j0 j5 j6 j7 j8 p1 p5 p6 p7 p8 p9 p0 g0 g5 g7 g8 w1012970 w1012971 l1013642 l1013643 w1013653 w1013654 l1013688 l1013689 w1013691 w1013692 l1013694 l1013695; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 p0 g2 g7 w1013653 w1013654 l1013688 l1013689 w1013691 l1013694; omega
      have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 p0 g2 g8 w1013653 w1013654 l1013688 l1013689 w1013691 l1013694; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1013691 w1013692 l1013694 l1013695; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
    ·
      have l1013696 := L3 (1) (s 9 + q) (by clear * - hs1013693; omega) (by clear * - m3 hs1013693; omega)
      have l1013697 := L2 (1) (s 9 + q - 1) (by clear * - m2 hs1013693; omega) (by clear * - hs1013693; omega)
      have A1013698 := loc2t (s 0 + q)
      have w1013699 := Wc (s 0) (s 0 + q) (by ring)
      have w1013700 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1013701 : s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013698 (by clear * - m9 hlast hs1013693; omega) (by clear * - m0 hs1013655; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1013691 l1013696 w1013699 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1013698
      rcases hs1013701 with hs1013701 | hs1013701
      ·
        have l1013702 := L4 (0) (s 0 + q) (by clear * - hs1013701; omega) (by clear * - m0 hs1013655; omega)
        have l1013703 := L3 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1013693; omega) (by clear * - hs1013701; omega)
        have A1013704 := loc2t (s 3 + q)
        have w1013705 := Wc (s 3) (s 3 + q) (by ring)
        have w1013706 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs1013707 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013704 (by clear * - m1 m2 hs1013655; omega) (by clear * - m5 hs1012972 hs1013655 hs1013693; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p5 p0 g1 g3 g5 w1013654 l1013689 w1013691 l1013696 w1013705 hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p5 p0 g1 g3 g5 w1013654 l1013689 w1013691 l1013696 w1013705 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p3 p7 p8 p9 g7 g8 w1013692 l1013697 w1013706 hR; omega); (next => clear * - j3 j7 p7 g3 g7 w1013705 w1013706 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p8 g3 g8 w1013705 w1013706 hR; omega); (next => clear * - j0 j2 j3 j7 j8 k2 p1 p2 p3 p7 p8 p0 g3 g7 g8 w1012970 l1013642 w1013653 w1013654 l1013688 l1013689 w1013691 l1013696 w1013705 hR; omega)
        clear A1013704
        rcases hs1013707 with hs1013707 | hs1013707 | hs1013707
        ·
          have l1013708 := L4 (0) (s 3 + q) (by clear * - hs1013707; omega) (by clear * - hs1013707; omega)
          have l1013709 := L4 (0) (s 3 + q - 1) (by clear * - hs1013707; omega) (by clear * - hs1013707; omega)
          rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p0 g0 w1013654 l1013689 w1013691 l1013696 w1013705 l1013708; omega) with h1013710 | h1013710
          ·
            have e0 : v 0 = -2 := by clear * - h1013710; omega
            have e1 : v 1 = 1 := by clear * - j1 g1 w1013653 w1013654 l1013688 l1013689; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1013653 l1013688 w1013706 l1013709; omega
            have e3 : v 3 = 1 := by clear * - j3 g3 w1013705 w1013706 l1013708 l1013709; omega
            have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1013705 l1013708; omega
            have e5 : v 5 = -1 := by clear * - j5 p1 p5 p6 g5 w1012971 l1013643 w1013654 l1013689; omega
            have e6 : v 6 = 2 := by clear * - j5 j6 j7 j8 p1 p3 p5 p6 p7 p8 p9 g5 g7 g8 w1012970 w1012971 l1013642 l1013643 w1013653 w1013654 l1013688 l1013689 w1013692 l1013697 w1013706 l1013709; omega
            have e7 : v 7 = -1 := by clear * - j7 j8 p3 p7 p8 p9 g7 g8 w1012970 l1013642 w1013653 l1013688 w1013692 l1013697 w1013706 l1013709; omega
            have e8 : v 8 = -1 := by clear * - j7 j8 p3 p7 p8 p9 g7 g8 w1012970 l1013642 w1013653 l1013688 w1013692 l1013697 w1013706 l1013709; omega
            have e9 : v 9 = 2 := by clear * - j0 j5 j7 j8 j9 p1 p3 p5 p6 p7 p8 p9 p0 g5 g7 g8 w1012970 w1012971 l1013642 l1013643 w1013653 w1013654 l1013688 l1013689 w1013692 l1013697 w1013706 l1013709 h1013710; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T6
          ·
            have e0 : v 0 = -1 := by clear * - h1013710; omega
            have e1 : v 1 = 1 := by clear * - j1 g1 w1013653 w1013654 l1013688 l1013689; omega
            have e2 : v 2 = -1 := by clear * - k2 g2 h1013710; omega
            have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1013691 l1013696 h1013710; omega
            have e4 : v 4 = -1 := by clear * - k4 g4 h1013710; omega
            have e5 : v 5 = -1 := by clear * - k5 g5 h1013710; omega
            have e6 : v 6 = 2 := by clear * - j1 j2 j5 j6 j7 j8 k2 k5 p2 p5 p6 p7 p8 p9 g1 g5 g7 g8 w1012970 l1013642 w1013653 w1013654 l1013688 l1013689 w1013692 l1013697 h1013710; omega
            have e7 : v 7 = -1 := by clear * - k7 g7 h1013710; omega
            have e8 : v 8 = -1 := by clear * - k8 g8 h1013710; omega
            have e9 : v 9 = 1 := by clear * - j0 j1 j2 j9 k2 p1 p2 p0 g1 g9 w1013692 l1013697 h1013710; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
        ·
          have l1013711 := L6 (0) (s 3 + q) (by clear * - hs1013707; omega) (by clear * - m6 hs1013707; omega)
          have l1013712 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs1013707; omega) (by clear * - hs1013707; omega)
          have A1013713 := loc2t (s 5 + q)
          have w1013714 := Wc (s 5) (s 5 + q) (by ring)
          have w1013715 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
          have hs1013716 : s 5 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_19_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013713 (by clear * - hA hs1012972 hs1013655 hs1013693 hs1013707; omega) (by clear * - m5 hs1012972; omega); rcases hR with hR | hR | hR | hR; (next => clear * - j0 j5 p1 p5 p0 g0 g5 w1013654 l1013689 w1013714 hR; omega); (next => clear * - j0 j5 p1 p5 p0 g0 g5 w1013654 l1013689 w1013714 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
          clear A1013713
          rcases hs1013716 with hs1013716 | hs1013716
          ·
            have l1013717 := L0 (1) (s 5 + q) (by clear * - hs1013716; omega) (by clear * - m5 hs1012972; omega)
            have l1013718 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs1013716; omega) (by clear * - hs1013716; omega)
            have e0 : v 0 = -1 := by clear * - j0 p1 p5 p0 g0 w1013654 l1013689 w1013715 l1013718; omega
            have e1 : v 1 = 1 := by clear * - j1 g1 w1013653 w1013654 l1013688 l1013689; omega
            have e2 : v 2 = -1 := by clear * - j0 k2 p1 p5 p0 g2 w1013654 l1013689 w1013715 l1013718; omega
            have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p5 p0 g1 g3 w1013654 l1013689 w1013691 l1013696 w1013715 l1013718; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 p1 p5 p0 g4 w1013654 l1013689 w1013715 l1013718; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p1 p5 p0 g5 w1013654 l1013689 w1013715 l1013718; omega
            have e6 : v 6 = 2 := by clear * - j0 j1 j2 j5 j6 j7 j8 k2 p1 p2 p5 p6 p7 p8 p9 p0 g1 g5 g7 g8 w1012970 w1012971 l1013642 l1013643 w1013653 w1013654 l1013688 l1013689 w1013692 l1013697 w1013715 l1013718; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p1 p5 p0 g7 w1013654 l1013689 w1013715 l1013718; omega
            have e8 : v 8 = -1 := by clear * - j0 k8 p1 p5 p0 g8 w1013654 l1013689 w1013715 l1013718; omega
            have e9 : v 9 = 1 := by clear * - j0 j1 j2 j9 k2 p1 p2 p5 p0 g1 g9 w1013654 l1013689 w1013692 l1013697 w1013715 l1013718; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
          ·
            have l1013719 := L0 (1) (s 5 + q) (by clear * - hs1013716; omega) (by clear * - hs1013716; omega)
            have l1013720 := L0 (1) (s 5 + q - 1) (by clear * - hs1013716; omega) (by clear * - hs1013716; omega)
            have A1013721 := loc2u (s 0 - q)
            have w1013722 := Wc (s 0 - q) (s 0) (by ring)
            have w1013723 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
            have hs1013724 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) := by clear * - hs1013655 hs1013701 hs1013716; omega
            clear A1013721
            have l1013725 := L4 (-1) (s 0 - q) (by clear * - hs1013724; omega) (by clear * - hs1013716; omega)
            have l1013726 := L4 (-1) (s 0 - q - 1) (by clear * - hs1013724; omega) (by clear * - hs1013716; omega)
            have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1013654 l1013689 w1013723 l1013726; omega
            have e1 : v 1 = 1 := by clear * - j1 g1 w1013653 w1013654 l1013688 l1013689; omega
            have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w1013654 l1013689 w1013723 l1013726; omega
            have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1013654 l1013689 w1013691 l1013696 w1013723 l1013726; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 p1 g4 w1013654 l1013689 w1013723 l1013726; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w1013654 l1013689 w1013723 l1013726; omega
            have e6 : v 6 = 2 := by clear * - j0 j1 j2 j5 j6 j7 j8 k2 p1 p2 p5 p6 p7 p8 p9 g1 g5 g7 g8 w1012970 w1012971 l1013642 l1013643 w1013653 w1013654 l1013688 l1013689 w1013692 l1013697 w1013723 l1013726; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w1013654 l1013689 w1013723 l1013726; omega
            have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1013654 l1013689 w1013723 l1013726; omega
            have e9 : v 9 = 1 := by clear * - j0 j1 j2 j9 k2 p1 p2 p0 g1 g9 w1013654 l1013689 w1013692 l1013697 w1013723 l1013726; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
        ·
          have l1013727 := L7 (0) (s 3 + q) (by clear * - hs1013707; omega) (by clear * - hs1013707; omega)
          have l1013728 := L7 (0) (s 3 + q - 1) (by clear * - hs1013707; omega) (by clear * - hs1013707; omega)
          rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 j2 p1 p2 p3 p0 g0 g2 w1013653 w1013654 l1013688 l1013689 w1013691 l1013696 w1013705 w1013706 l1013727 l1013728; omega) with h1013729 | h1013729
          ·
            have e0 : v 0 = -2 := by clear * - h1013729; omega
            have e1 : v 1 = 1 := by clear * - j1 g1 w1013653 w1013654 l1013688 l1013689; omega
            have e2 : v 2 = -1 := by clear * - j0 j2 p1 p2 p3 p0 g2 w1013653 w1013654 l1013688 l1013689 w1013691 l1013696 w1013705 w1013706 l1013727 l1013728 h1013729; omega
            have e3 : v 3 = 1 := by clear * - j3 g3 w1013705 w1013706 l1013727 l1013728; omega
            have e4 : v 4 = -1 := by clear * - j2 j4 p2 p3 p4 g2 g4 w1013653 l1013688 w1013705 w1013706 l1013727 l1013728; omega
            have e5 : v 5 = -1 := by clear * - j5 p1 p5 p6 g5 w1012971 l1013643 w1013654 l1013689; omega
            have e6 : v 6 = 2 := by clear * - j0 j5 j6 j7 p1 p5 p6 p7 p0 g5 g7 w1012970 w1012971 l1013642 l1013643 w1013653 w1013654 l1013688 l1013689 w1013691 l1013696 w1013705 l1013727 h1013729; omega
            have e7 : v 7 = -1 := by clear * - j0 j7 p1 p7 p0 g7 w1012970 l1013642 w1013653 w1013654 l1013688 l1013689 w1013691 l1013696 w1013705 l1013727 h1013729; omega
            have e8 : v 8 = -1 := by clear * - j8 p3 p8 p9 g8 w1013692 l1013697 w1013706 l1013728; omega
            have e9 : v 9 = 2 := by clear * - j0 j2 j8 j9 p1 p2 p3 p8 p9 p0 g2 g8 w1013653 w1013654 l1013688 l1013689 w1013691 w1013692 l1013696 l1013697 w1013705 w1013706 l1013727 l1013728 h1013729; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T6
          ·
            have e0 : v 0 = -1 := by clear * - h1013729; omega
            have e1 : v 1 = 1 := by clear * - j1 g1 w1013653 w1013654 l1013688 l1013689; omega
            have e2 : v 2 = -1 := by clear * - k2 g2 h1013729; omega
            have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1013691 l1013696 h1013729; omega
            have e4 : v 4 = -1 := by clear * - k4 g4 h1013729; omega
            have e5 : v 5 = -1 := by clear * - k5 g5 h1013729; omega
            have e6 : v 6 = 2 := by clear * - j1 j2 j5 j6 j7 j8 k2 k5 p2 p5 p6 p7 p8 p9 g1 g5 g7 g8 w1012970 l1013642 w1013653 w1013654 l1013688 l1013689 w1013692 l1013697 h1013729; omega
            have e7 : v 7 = -1 := by clear * - k7 g7 h1013729; omega
            have e8 : v 8 = -1 := by clear * - k8 g8 h1013729; omega
            have e9 : v 9 = 1 := by clear * - j0 j1 j2 j9 k2 p1 p2 p0 g1 g9 w1013692 l1013697 h1013729; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
      ·
        have l1013730 := L4 (0) (s 0 + q) (by clear * - hs1013701; omega) (by clear * - hs1013701; omega)
        have l1013731 := L4 (0) (s 0 + q - 1) (by clear * - hs1013701; omega) (by clear * - hs1013701; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1013654 l1013689 w1013700 l1013731; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1013653 w1013654 l1013688 l1013689; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w1013654 l1013689 w1013700 l1013731; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1013654 l1013689 w1013691 l1013696 w1013700 l1013731; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p1 g4 w1013654 l1013689 w1013700 l1013731; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w1013654 l1013689 w1013700 l1013731; omega
        have e6 : v 6 = 2 := by clear * - j0 j1 j2 j5 j6 j7 j8 k2 p1 p2 p5 p6 p7 p8 p9 g1 g5 g7 g8 w1012970 w1012971 l1013642 l1013643 w1013653 w1013654 l1013688 l1013689 w1013692 l1013697 w1013700 l1013731; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w1013654 l1013689 w1013700 l1013731; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1013654 l1013689 w1013700 l1013731; omega
        have e9 : v 9 = 1 := by clear * - j0 j1 j2 j9 k2 p1 p2 p0 g1 g9 w1013654 l1013689 w1013692 l1013697 w1013700 l1013731; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
    ·
      have l1013732 := L4 (1) (s 9 + q) (by clear * - hs1013693; omega) (by clear * - hs1013693; omega)
      have l1013733 := L4 (1) (s 9 + q - 1) (by clear * - hs1013693; omega) (by clear * - hs1013693; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1013654 l1013689 w1013691 l1013732; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1013653 w1013654 l1013688 l1013689; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w1013654 l1013689 w1013691 l1013732; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p0 g1 g3 w1013654 l1013689 w1013691 l1013732; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p1 p0 g4 w1013654 l1013689 w1013691 l1013732; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1013654 l1013689 w1013691 l1013732; omega
      have e6 : v 6 = 2 := by clear * - j5 j6 j7 j8 p1 p5 p6 p7 p8 p9 g5 g7 g8 w1012970 w1012971 l1013642 l1013643 w1013653 w1013654 l1013688 l1013689 w1013692 l1013733; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w1013654 l1013689 w1013691 l1013732; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1013654 l1013689 w1013691 l1013732; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1013691 w1013692 l1013732 l1013733; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
  ·
    have l1013734 := L5 (0) (s 1 + q) (by clear * - hs1013655; omega) (by clear * - hs1013655; omega)
    have l1013735 := L5 (0) (s 1 + q - 1) (by clear * - hs1013655; omega) (by clear * - hs1013655; omega)
    have A1013736 := loc2u (s 3 - q)
    have w1013737 := Wc (s 3 - q) (s 3) (by ring)
    have w1013738 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1013739 : s 3 - q = (s 9 - 1 * K) := by have hR := rU_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013736 (by clear * - m1 m2 hs1012972; omega) (by clear * - m3 m4 hs1013655; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013653 l1013734 w1013737 w1013738 hR; omega); (next => clear * - j2 j6 p2 p3 p6 g2 g6 w1013653 l1013734 w1013738 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013653 l1013734 w1013737 w1013738 hR; omega); (next => clear * - j4 j5 j7 j8 p4 p5 p7 p8 g4 g5 g7 g8 w1012970 l1013642 w1013653 l1013734 w1013737 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013653 l1013734 w1013737 w1013738 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013653 l1013734 w1013737 w1013738 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1013737 w1013738 hR; omega); (next => clear * - j1 j4 j5 p1 p4 p5 g1 g4 g5 w1013653 l1013734 w1013737 hR; omega)
    clear A1013736
    have l1013740 := L9 (-1) (s 3 - q) (by clear * - hs1013739; omega) (by clear * - m9 hlast hs1013739; omega)
    have l1013741 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hs1013739; omega) (by clear * - hs1013739; omega)
    have A1013742 := loc2t (s 0 + q)
    have w1013743 := Wc (s 0) (s 0 + q) (by ring)
    have w1013744 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013745 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013742 (by clear * - m9 hlast hs1013739; omega) (by clear * - m0 hs1013655; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1013737 l1013740 w1013743 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w1013653 l1013734 w1013743 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w1013653 l1013734 w1013743 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w1013737 l1013740 w1013744 hR; omega)
    clear A1013742
    have l1013746 := L5 (0) (s 0 + q) (by clear * - hs1013745; omega) (by clear * - hq1 m0 hs1013648; omega)
    have l1013747 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1013745; omega) (by clear * - hs1013745; omega)
    have A1013748 := loc2t (s 3 + q)
    have w1013749 := Wc (s 3) (s 3 + q) (by ring)
    have w1013750 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1013751 : s 3 + q = (s 6 + 0 * K) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013748 (by clear * - m6 m7 m8 hs1012972 hs1013655 hs1013739; omega) (by clear * - hq1 hs1013739; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w1013749 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013653 l1013734 w1013749 w1013750 hR; omega); (next => clear * - j2 j6 p2 p3 p6 g2 g6 w1013653 l1013734 w1013750 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013653 l1013734 w1013749 w1013750 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013653 l1013734 w1013738 l1013741 w1013749 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013653 l1013734 w1013738 l1013741 w1013749 hR; omega)
    clear A1013748
    have l1013752 := L6 (0) (s 3 + q) (by clear * - hs1013751; omega) (by clear * - m6 hs1013751; omega)
    have l1013753 := L5 (0) (s 3 + q - 1) (by clear * - m6 m7 m8 hs1012972 hs1013655 hs1013739; omega) (by clear * - hs1013751; omega)
    have A1013754 := loc2t (s 2 + q)
    have w1013755 := Wc (s 2) (s 2 + q) (by ring)
    have w1013756 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1013757 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m1 m2 hs1013655 hs1013751; omega
    clear A1013754
    have l1013758 := L5 (0) (s 2 + q) (by clear * - hs1013757; omega) (by clear * - hs1013757; omega)
    have l1013759 := L5 (0) (s 2 + q - 1) (by clear * - hs1013757; omega) (by clear * - hs1013757; omega)
    have A1013760 := loc2t (s 9 + q)
    have w1013761 := Wc (s 9) (s 9 + q) (by ring)
    have w1013762 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013763 : s 9 + q = (s 3 + 1 * K) := by clear * - hs1013739; omega
    clear A1013760
    have l1013764 := L3 (1) (s 9 + q) (by clear * - hs1013739; omega) (by clear * - m3 hs1013739; omega)
    have l1013765 := L2 (1) (s 9 + q - 1) (by clear * - m2 hs1013739; omega) (by clear * - hs1013739; omega)
    have A1013766 := loc2u (s 0 - q)
    have w1013767 := Wc (s 0 - q) (s 0) (by ring)
    have w1013768 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013766 (by clear * - m1 hs1012972 hs1013745 hs1013757; omega) (by clear * - m0 hs1012972; omega); clear * - j4 j5 p4 p5 p0 g4 g5 w1013737 l1013740 w1013768 hR; omega)

theorem sub1013644 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012972 : s 6 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1013642 := L1 (1) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m1 hs1012972; omega)
  have l1013643 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs1012972; omega) (by clear * - hs1012972; omega)
  have A1013645 := loc2u (s 1 - q)
  have w1013646 := Wc (s 1 - q) (s 1) (by ring)
  have w1013647 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs1013648 : s 1 - q = (s 6 - 1 * K) := by clear * - hs1012972; omega
  clear A1013645
  have l1013649 := L6 (-1) (s 1 - q) (by clear * - hs1013648; omega) (by clear * - m6 hs1012972; omega)
  have l1013650 := L5 (-1) (s 1 - q - 1) (by clear * - m5 hs1012972; omega) (by clear * - hs1013648; omega)
  exact sub1013651 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012972 hs1013648

theorem sub1012968 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1012969 := loc2t (s 6 + q)
  have w1012970 := Wc (s 6) (s 6 + q) (by ring)
  have w1012971 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1012972 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ s 6 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) ∨ s 6 + q = (s 3 + 1 * K) ∨ ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by have hR := rT_14_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012969 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w1012971 hR; omega); (next => clear * - j6 g6 w1012971 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w1012970 w1012971 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1012970 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 p0 g0 g6 w1012970 w1012971 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j6 p2 g2 g6 w1012970 w1012971 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 p6 g6 w1012970 hR; omega); (next => clear * - j6 p6 g6 w1012970 hR; omega)
  clear A1012969
  rcases hs1012972 with hs1012972 | hs1012972 | hs1012972 | hs1012972 | hs1012972 | hs1012972 | hs1012972 | hs1012972 | hs1012972
  ·
    have l1012973 := L7 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - hs1012972; omega)
    have l1012974 := L7 (0) (s 6 + q - 1) (by clear * - hs1012972; omega) (by clear * - hs1012972; omega)
    have A1012975 := loc2u (s 9 - q)
    have w1012976 := Wc (s 9 - q) (s 9) (by ring)
    have w1012977 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs1012978 : ((s 7 + 0 * K) < s 9 - q ∧ s 9 - q < (s 8 + 0 * K)) := by have hR := rU_34_38 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012975 (by clear * - m8 hs1012972; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j6 j8 p8 p9 g6 g8 w1012971 l1012974 w1012977 hR; omega); (next => clear * - j6 j8 p8 p9 g6 g8 w1012971 l1012974 w1012977 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1012976 hR; omega); (next => clear * - j9 p9 g9 w1012976 hR; omega)
    clear A1012975
    have l1012979 := L7 (0) (s 9 - q) (by clear * - hs1012978; omega) (by clear * - hs1012978; omega)
    have l1012980 := L7 (0) (s 9 - q - 1) (by clear * - hs1012978; omega) (by clear * - hs1012978; omega)
    have A1012981 := loc2u (s 3 - q)
    have w1012982 := Wc (s 3 - q) (s 3) (by ring)
    have w1012983 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1012984 : ((s 1 + 0 * K) < s 3 - q ∧ s 3 - q < (s 2 + 0 * K)) := by have hR := rU_16_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012981 (by clear * - m0 m1 m2 m9 hlast hs1012978; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1012974 w1012982 hR; omega); (next => clear * - j4 j5 p4 p5 p6 p9 g4 g5 w1012971 l1012974 w1012977 l1012980 w1012982 hR; omega); (next => clear * - j4 j5 p4 p5 p6 p9 g4 g5 w1012971 l1012974 w1012977 l1012980 w1012982 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1012974 w1012976 l1012979 w1012982 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1012974 w1012976 l1012979 w1012982 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w1012982 w1012983 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p6 p0 g1 g3 g4 g5 w1012971 l1012974 w1012976 l1012979 w1012982 hR; omega); (next => clear * - j0 j2 j4 j5 k2 p2 p3 p4 p5 p6 p0 g4 g5 w1012971 l1012974 w1012976 l1012979 w1012982 w1012983 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w1012982 hR; omega); (next => clear * - j3 p3 g3 w1012982 hR; omega)
    clear A1012981
    have l1012985 := L1 (0) (s 3 - q) (by clear * - hs1012984; omega) (by clear * - hs1012984; omega)
    have l1012986 := L1 (0) (s 3 - q - 1) (by clear * - hs1012984; omega) (by clear * - hs1012984; omega)
    have A1012987 := loc2t (s 0 + q)
    have w1012988 := Wc (s 0) (s 0 + q) (by ring)
    have w1012989 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012987 (by clear * - hA m0 m3 m4 m5 m8 m9 hlast hs1012972 hs1012984; omega) (by clear * - m0 hs1012984; omega); rcases hR with hR | hR | hR; (next => clear * - j1 p1 g1 w1012988 hR; omega); (next => clear * - j0 j4 j5 p3 p4 p5 p6 p0 g0 g4 g5 w1012971 l1012974 w1012976 l1012979 w1012982 w1012983 l1012985 l1012986 w1012988 hR; omega); (next => clear * - j0 j4 j5 p3 p4 p5 p6 p0 g0 g4 g5 w1012971 l1012974 w1012976 l1012979 w1012982 w1012983 l1012985 l1012986 w1012988 hR; omega))
  ·
    have l1012990 := L9 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m9 hlast hs1012972; omega)
    have l1012991 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1012972; omega) (by clear * - hs1012972; omega)
    exact sub1012992 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012972
  ·
    have l1013549 := L9 (0) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - hs1012972; omega)
    have l1013550 := L9 (0) (s 6 + q - 1) (by clear * - hs1012972; omega) (by clear * - hs1012972; omega)
    have A1013551 := loc2u (s 3 - q)
    have w1013552 := Wc (s 3 - q) (s 3) (by ring)
    have w1013553 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1013554 : ((s 6 - 1 * K) < s 3 - q ∧ s 3 - q < (s 7 - 1 * K)) ∨ ((s 1 + 0 * K) < s 3 - q ∧ s 3 - q < (s 2 + 0 * K)) := by have hR := rU_14_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013551 (by clear * - m0 m1 m2 hs1012972; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j7 p7 g3 g7 w1013552 w1013553 hR; omega); (next => clear * - j4 j5 j7 p4 p5 p6 p7 g4 g5 g7 w1012970 w1012971 l1013549 l1013550 w1013552 hR; omega); (next => clear * - j4 j5 j7 j8 p4 p5 p6 p7 p8 g4 g5 g7 g8 w1012970 w1012971 l1013549 l1013550 w1013552 hR; omega); (next => clear * - j4 j5 j7 j8 p4 p5 p6 p7 p8 g4 g5 g7 g8 w1012970 w1012971 l1013549 l1013550 w1013552 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1013550 w1013552 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1013550 w1013552 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1013552 w1013553 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p6 p0 g1 g3 g4 g5 w1012971 l1013550 w1013552 hR; omega); (next => clear * - j0 j2 j4 j5 k2 p2 p3 p4 p5 p6 p0 g4 g5 w1012971 l1013550 w1013552 w1013553 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w1013552 hR; omega); (next => clear * - j3 p3 g3 w1013552 hR; omega)
    clear A1013551
    rcases hs1013554 with hs1013554 | hs1013554
    ·
      have l1013555 := L6 (-1) (s 3 - q) (by clear * - hs1013554; omega) (by clear * - hs1013554; omega)
      have l1013556 := L6 (-1) (s 3 - q - 1) (by clear * - hs1013554; omega) (by clear * - hs1013554; omega)
      have A1013557 := loc2t (s 1 + q)
      have w1013558 := Wc (s 1) (s 1 + q) (by ring)
      have w1013559 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1013560 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013557 (by clear * - m0 m7 m8 hs1012972 hs1013554; omega) (by clear * - hq1 m1 m2 hs1013554; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 p1 p0 g0 g3 w1012970 l1013549 w1013553 l1013556 w1013559 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1012970 l1013549 w1013553 l1013556 w1013559 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w1012971 l1013550 w1013559 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w1012971 l1013550 w1013559 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1013552 w1013553 l1013555 l1013556 w1013558 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p1 p4 p5 p6 p0 g0 g4 g5 w1012971 l1013550 w1013552 l1013555 w1013559 hR; omega)
      clear A1013557
      have l1013561 := L6 (0) (s 1 + q) (by clear * - hs1013560; omega) (by clear * - hq1 m1 m2 hs1013554; omega)
      have l1013562 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs1013560; omega) (by clear * - hs1013560; omega)
      have A1013563 := loc2t (s 2 + q)
      have w1013564 := Wc (s 2) (s 2 + q) (by ring)
      have w1013565 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1013566 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 hs1013554 hs1013560; omega
      clear A1013563
      have l1013567 := L6 (0) (s 2 + q) (by clear * - hs1013566; omega) (by clear * - hs1013566; omega)
      have l1013568 := L6 (0) (s 2 + q - 1) (by clear * - hs1013566; omega) (by clear * - hs1013566; omega)
      have A1013569 := loc2t (s 3 + q)
      have w1013570 := Wc (s 3) (s 3 + q) (by ring)
      have w1013571 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1013572 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 hs1013554 hs1013560; omega
      clear A1013569
      have l1013573 := L6 (0) (s 3 + q) (by clear * - hs1013572; omega) (by clear * - hs1013572; omega)
      have l1013574 := L6 (0) (s 3 + q - 1) (by clear * - hs1013572; omega) (by clear * - hs1013572; omega)
      have A1013575 := loc2t (s 9 + q)
      have w1013576 := Wc (s 9) (s 9 + q) (by ring)
      have w1013577 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      have hs1013578 : ((s 5 + 1 * K) < s 9 + q ∧ s 9 + q < (s 6 + 1 * K)) := by have hR := rT_28_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013575 (by clear * - m7 m8 hs1013554; omega) (by clear * - hq1 hs1012972; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1013550 w1013576 hR; omega); (next => clear * - j4 j5 j7 j8 p4 p5 p6 p7 p8 p9 g4 g5 g7 g8 w1012970 w1012971 l1013549 l1013550 w1013577 hR; omega); (next => clear * - j5 j7 j8 p5 p6 p7 p8 p9 g5 g7 g8 w1012970 w1012971 l1013549 l1013550 w1013577 hR; omega); (next => clear * - j5 j7 j8 p5 p6 p7 p8 p9 g5 g7 g8 w1012970 w1012971 l1013549 l1013550 w1013577 hR; omega); (next => clear * - hR; omega)
      clear A1013575
      have l1013579 := L5 (1) (s 9 + q) (by clear * - hs1013578; omega) (by clear * - hs1013578; omega)
      have l1013580 := L5 (1) (s 9 + q - 1) (by clear * - hs1013578; omega) (by clear * - hs1013578; omega)
      have A1013581 := loc2t (s 0 + q)
      have w1013582 := Wc (s 0) (s 0 + q) (by ring)
      have w1013583 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1013584 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by clear * - m0 hs1012972 hs1013560 hs1013578; omega
      clear A1013581
      have l1013585 := L5 (0) (s 0 + q) (by clear * - hs1013584; omega) (by clear * - hs1013584; omega)
      have l1013586 := L5 (0) (s 0 + q - 1) (by clear * - hs1013584; omega) (by clear * - hs1013584; omega)
      have A1013587 := loc2u (s 0 - q)
      have w1013588 := Wc (s 0 - q) (s 0) (by ring)
      have w1013589 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (have hR := rU_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013587 (by clear * - hs1012972; omega) (by clear * - m0 m1 m2 hs1013554; omega); clear * - j0 j4 j5 p4 p5 p6 p0 g0 g4 g5 w1012971 l1013550 w1013552 l1013555 w1013588 hR; omega)
    ·
      have l1013590 := L1 (0) (s 3 - q) (by clear * - hs1013554; omega) (by clear * - hs1013554; omega)
      have l1013591 := L1 (0) (s 3 - q - 1) (by clear * - hs1013554; omega) (by clear * - hs1013554; omega)
      have A1013592 := loc2t (s 0 + q)
      have w1013593 := Wc (s 0) (s 0 + q) (by ring)
      have w1013594 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      exfalso; (have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013592 (by clear * - hA m0 m3 m4 m5 hs1012972 hs1013554; omega) (by clear * - m0 hs1013554; omega); rcases hR with hR | hR | hR; (next => clear * - j1 p1 g1 w1013593 hR; omega); (next => clear * - j0 j4 j5 p3 p4 p5 p6 p0 g0 g4 g5 w1012971 l1013550 w1013552 w1013553 l1013590 l1013591 w1013593 hR; omega); (next => clear * - j0 j4 j5 p3 p4 p5 p6 p0 g0 g4 g5 w1012971 l1013550 w1013552 w1013553 l1013590 l1013591 w1013593 hR; omega))
  ·
    have l1013595 := L0 (1) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - hs1012972; omega)
    have l1013596 := L0 (1) (s 6 + q - 1) (by clear * - hs1012972; omega) (by clear * - hs1012972; omega)
    have A1013597 := loc2t (s 9 + q)
    have w1013598 := Wc (s 9) (s 9 + q) (by ring)
    have w1013599 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013600 : s 9 + q = (s 3 + 1 * K) := by have hR := rT_22_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013597 (by clear * - m6 m7 m8 hs1012972; omega) (by clear * - hq1 m9 hlast hs1012972; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012970 l1013595 w1013599 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012970 l1013595 w1013599 hR; omega); (next => clear * - j1 j7 j8 p1 p7 p8 p9 g1 g7 g8 w1012970 l1013595 w1013599 hR; omega); (next => clear * - j0 j2 j7 j8 p2 p7 p8 p9 p0 g0 g2 g7 g8 w1012970 l1013595 w1013598 w1013599 hR; omega); (next => clear * - j0 j7 j8 p7 p8 p9 p0 g0 g7 g8 w1012970 l1013595 w1013598 w1013599 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j7 j8 p4 p5 p6 p7 p8 p9 g4 g5 g7 g8 w1012970 w1012971 l1013595 l1013596 w1013599 hR; omega); (next => clear * - j4 j5 j7 j8 p4 p5 p6 p7 p8 p9 g4 g5 g7 g8 w1012970 w1012971 l1013595 l1013596 w1013599 hR; omega); (next => clear * - j5 j7 j8 p5 p6 p7 p8 p9 g5 g7 g8 w1012970 w1012971 l1013595 l1013596 w1013599 hR; omega); (next => clear * - j0 j6 p6 p0 g0 g6 w1012970 l1013595 w1013598 hR; omega); (next => clear * - j0 j6 p6 p0 g0 g6 w1012970 l1013595 w1013598 hR; omega)
    clear A1013597
    have l1013601 := L3 (1) (s 9 + q) (by clear * - hs1013600; omega) (by clear * - m3 hs1013600; omega)
    have l1013602 := L2 (1) (s 9 + q - 1) (by clear * - m2 hs1013600; omega) (by clear * - hs1013600; omega)
    have A1013603 := loc2t (s 3 + q)
    have w1013604 := Wc (s 3) (s 3 + q) (by ring)
    have w1013605 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1013606 : s 3 + q = (s 6 + 0 * K) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013603 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1013600; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w1013605 hR; omega); (next => clear * - j3 g3 w1013605 hR; omega); (next => clear * - j0 j1 j2 j7 j8 k2 p1 p2 p3 p7 p8 p9 p0 g1 g7 g8 w1012970 l1013595 w1013598 w1013599 l1013601 l1013602 w1013604 w1013605 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1013604 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1013604 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p3 p7 p8 p9 g7 g8 w1013599 l1013602 w1013605 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 p0 g1 g3 g7 w1012970 l1013595 w1013598 l1013601 w1013604 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 p0 g1 g3 g7 w1012970 l1013595 w1013598 l1013601 w1013604 hR; omega); (next => clear * - j3 j8 p8 g3 g8 w1013604 w1013605 hR; omega); (next => clear * - j0 j1 j2 j3 j7 j8 k2 p1 p2 p3 p7 p8 p0 g1 g3 g7 g8 w1012970 l1013595 w1013598 l1013601 w1013604 hR; omega)
    clear A1013603
    have l1013607 := L6 (0) (s 3 + q) (by clear * - hs1013606; omega) (by clear * - m6 hs1013606; omega)
    have l1013608 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs1013606; omega) (by clear * - hs1013606; omega)
    have A1013609 := loc2t (s 0 + q)
    have w1013610 := Wc (s 0) (s 0 + q) (by ring)
    have w1013611 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013612 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013609 (by clear * - m9 hlast hs1013600; omega) (by clear * - hq1 hs1012972; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1013598 l1013601 w1013610 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j7 j8 k2 p1 p2 p7 p8 p9 g1 g7 g8 w1012970 l1013595 w1013599 l1013602 w1013610 w1013611 hR; omega); (next => clear * - j0 j1 j2 j4 j7 j8 k2 p1 p2 p4 p7 p8 p9 g1 g4 g7 g8 w1012970 l1013595 w1013599 l1013602 w1013604 l1013607 w1013611 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w1013598 l1013601 w1013611 hR; omega)
    clear A1013609
    have l1013613 := L4 (0) (s 0 + q) (by clear * - hs1013612; omega) (by clear * - m4 hs1013612; omega)
    have l1013614 := L3 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1013600; omega) (by clear * - hs1013612; omega)
    have A1013615 := loc2t (s 1 + q)
    have w1013616 := Wc (s 1) (s 1 + q) (by ring)
    have w1013617 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1013618 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013615 (by clear * - hs1012972 hs1013612; omega) (by clear * - m1 m2 hs1013606; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j4 j5 p1 p4 p5 g1 g4 g5 w1012970 l1013595 w1013604 l1013607 w1013616 hR; omega); (next => clear * - j1 j4 j5 p1 p4 p5 g1 g4 g5 w1012970 l1013595 w1013604 l1013607 w1013616 hR; omega)
    clear A1013615
    have l1013619 := L4 (0) (s 1 + q) (by clear * - hs1013618; omega) (by clear * - hs1013618; omega)
    have l1013620 := L4 (0) (s 1 + q - 1) (by clear * - hs1013618; omega) (by clear * - hs1013618; omega)
    have A1013621 := loc2t (s 2 + q)
    have w1013622 := Wc (s 2) (s 2 + q) (by ring)
    have w1013623 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1013624 : s 2 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013621 (by clear * - m1 hs1013618; omega) (by clear * - m2 hs1013606; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j7 j8 p1 p7 p8 p9 g1 g7 g8 w1012970 l1013595 w1013599 l1013602 w1013616 l1013619 w1013622 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p1 p2 p5 g1 g5 w1013610 l1013613 w1013623 hR; omega)
    clear A1013621
    have l1013625 := L5 (0) (s 2 + q) (by clear * - hs1013624; omega) (by clear * - m2 hs1013606; omega)
    have l1013626 := L4 (0) (s 2 + q - 1) (by clear * - m1 hs1013618; omega) (by clear * - hs1013624; omega)
    have A1013627 := loc2t (s 5 + q)
    have w1013628 := Wc (s 5) (s 5 + q) (by ring)
    have w1013629 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1013630 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013627 (by clear * - hA hs1012972 hs1013600 hs1013606 hs1013618; omega) (by clear * - m5 hs1012972; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j5 p5 p0 g0 g5 w1013610 l1013613 w1013628 hR; omega); (next => clear * - j0 j1 j2 j7 j8 k2 p1 p2 p5 p7 p8 p9 p0 g1 g7 g8 w1012970 l1013595 w1013599 l1013602 w1013610 l1013613 w1013629 hR; omega); (next => clear * - hR; omega)
    clear A1013627
    have l1013631 := L0 (1) (s 5 + q) (by clear * - hs1013630; omega) (by clear * - hs1013630; omega)
    have l1013632 := L0 (1) (s 5 + q - 1) (by clear * - hs1013630; omega) (by clear * - hs1013630; omega)
    have A1013633 := loc2t (s 8 + q)
    have w1013634 := Wc (s 8) (s 8 + q) (by ring)
    have w1013635 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1013636 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013633 (by clear * - m5 m6 m7 hs1013630; omega) (by clear * - m8 hs1013600; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j7 j8 p7 p8 g7 g8 w1012970 l1013595 w1013634 hR; omega); (next => clear * - j1 j7 j8 p1 p7 p8 g1 g7 g8 w1012970 l1013595 w1013634 hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w1012970 l1013595 w1013635 hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w1012970 l1013595 w1013635 hR; omega); (next => clear * - hR; omega)
    clear A1013633
    have l1013637 := L2 (1) (s 8 + q) (by clear * - hs1013636; omega) (by clear * - hs1013636; omega)
    have l1013638 := L2 (1) (s 8 + q - 1) (by clear * - hs1013636; omega) (by clear * - hs1013636; omega)
    have A1013639 := loc2u (s 0 - q)
    have w1013640 := Wc (s 0 - q) (s 0) (by ring)
    have w1013641 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_10_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013639 (by clear * - m5 hs1012972 hs1013612 hs1013618; omega) (by clear * - hs1013630; omega); clear * - j0 j1 j2 j7 j8 k2 p1 p2 p7 p8 p9 g1 g7 g8 w1012970 l1013595 w1013599 l1013602 w1013610 l1013613 w1013641 hR; omega)
  ·
    have l1013642 := L1 (1) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m1 hs1012972; omega)
    have l1013643 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs1012972; omega) (by clear * - hs1012972; omega)
    exact sub1013644 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012972
  ·
    have l1013769 := L1 (1) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - hs1012972; omega)
    have l1013770 := L1 (1) (s 6 + q - 1) (by clear * - hs1012972; omega) (by clear * - hs1012972; omega)
    have A1013771 := loc2u (s 3 - q)
    have w1013772 := Wc (s 3 - q) (s 3) (by ring)
    have w1013773 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1013774 : s 3 - q = (s 9 - 1 * K) := by have hR := rU_14_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013771 (by clear * - m2 hs1012972; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1013770 w1013772 w1013773 hR; omega); (next => clear * - j2 j6 p2 p3 g2 g6 w1012971 l1013770 w1013773 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1013770 w1013772 w1013773 hR; omega); (next => clear * - j4 j5 j7 j8 p4 p5 p6 p7 p8 g4 g5 g7 g8 w1012970 w1012971 l1013769 l1013770 w1013772 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1013770 w1013772 w1013773 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1013770 w1013772 w1013773 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w1013772 w1013773 hR; omega); (next => clear * - j1 j4 j5 p1 p4 p5 p6 g1 g4 g5 w1012971 l1013770 w1013772 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1013770 w1013772 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012971 l1013770 w1013772 hR; omega); (next => clear * - j3 p3 g3 w1013772 hR; omega); (next => clear * - j3 p3 g3 w1013772 hR; omega)
    clear A1013771
    have l1013775 := L9 (-1) (s 3 - q) (by clear * - hs1013774; omega) (by clear * - m9 hlast hs1013774; omega)
    have l1013776 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hs1013774; omega) (by clear * - hs1013774; omega)
    have A1013777 := loc2t (s 0 + q)
    have w1013778 := Wc (s 0) (s 0 + q) (by ring)
    have w1013779 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013780 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013777 (by clear * - m9 hlast hs1013774; omega) (by clear * - hq1 m0 hs1012972; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1013772 l1013775 w1013778 hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w1012971 l1013770 w1013778 hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w1012971 l1013770 w1013778 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w1013772 l1013775 w1013779 hR; omega)
    clear A1013777
    have l1013781 := L5 (0) (s 0 + q) (by clear * - hs1013780; omega) (by clear * - hq1 m0 hs1012972; omega)
    have l1013782 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1013780; omega) (by clear * - hs1013780; omega)
    have A1013783 := loc2t (s 1 + q)
    have w1013784 := Wc (s 1) (s 1 + q) (by ring)
    have w1013785 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1013786 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 hs1012972 hs1013780; omega
    clear A1013783
    have l1013787 := L5 (0) (s 1 + q) (by clear * - hs1013786; omega) (by clear * - hs1013786; omega)
    have l1013788 := L5 (0) (s 1 + q - 1) (by clear * - hs1013786; omega) (by clear * - hs1013786; omega)
    have A1013789 := loc2t (s 3 + q)
    have w1013790 := Wc (s 3) (s 3 + q) (by ring)
    have w1013791 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1013792 : s 3 + q = (s 6 + 0 * K) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013789 (by clear * - m6 m7 m8 hs1012972 hs1013774 hs1013786; omega) (by clear * - hq1 hs1013774; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w1013790 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1013770 w1013790 w1013791 hR; omega); (next => clear * - j2 j6 p2 p3 g2 g6 w1012971 l1013770 w1013791 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1013770 w1013790 w1013791 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1013770 w1013773 l1013776 w1013790 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012971 l1013770 w1013773 l1013776 w1013790 hR; omega)
    clear A1013789
    have l1013793 := L6 (0) (s 3 + q) (by clear * - hs1013792; omega) (by clear * - m6 hs1013792; omega)
    have l1013794 := L5 (0) (s 3 + q - 1) (by clear * - m6 m7 m8 hs1012972 hs1013774 hs1013786; omega) (by clear * - hs1013792; omega)
    have A1013795 := loc2t (s 2 + q)
    have w1013796 := Wc (s 2) (s 2 + q) (by ring)
    have w1013797 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1013798 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m0 m2 hs1012972 hs1013780 hs1013792; omega
    clear A1013795
    have l1013799 := L5 (0) (s 2 + q) (by clear * - hs1013798; omega) (by clear * - hs1013798; omega)
    have l1013800 := L5 (0) (s 2 + q - 1) (by clear * - hs1013798; omega) (by clear * - hs1013798; omega)
    have A1013801 := loc2t (s 9 + q)
    have w1013802 := Wc (s 9) (s 9 + q) (by ring)
    have w1013803 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013804 : s 9 + q = (s 3 + 1 * K) := by clear * - hs1013774; omega
    clear A1013801
    have l1013805 := L3 (1) (s 9 + q) (by clear * - hs1013774; omega) (by clear * - m3 hs1013774; omega)
    have l1013806 := L2 (1) (s 9 + q - 1) (by clear * - m2 hs1013774; omega) (by clear * - hs1013804; omega)
    have A1013807 := loc2u (s 0 - q)
    have w1013808 := Wc (s 0 - q) (s 0) (by ring)
    have w1013809 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013807 (by clear * - hs1012972 hs1013780 hs1013798; omega) (by clear * - m0 hs1012972; omega); clear * - j4 j5 p4 p5 p0 g4 g5 w1013772 l1013775 w1013809 hR; omega)
  ·
    have l1013810 := L2 (1) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - hs1012972; omega)
    have l1013811 := L2 (1) (s 6 + q - 1) (by clear * - hs1012972; omega) (by clear * - hs1012972; omega)
    have A1013812 := loc2t (s 9 + q)
    have w1013813 := Wc (s 9) (s 9 + q) (by ring)
    have w1013814 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013815 : ((s 5 + 1 * K) < s 9 + q ∧ s 9 + q < (s 6 + 1 * K)) := by have hR := rT_26_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013812 (by clear * - m6 m7 m8 hs1012972; omega) (by clear * - hq1 m0 m1 m9 hlast hs1012972; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012970 l1013810 w1013814 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012970 l1013810 w1013814 hR; omega); (next => clear * - j3 j7 j8 p3 p7 p8 p9 g3 g7 g8 w1012970 l1013810 w1013814 hR; omega); (next => clear * - j4 j5 j7 j8 p4 p5 p6 p7 p8 p9 g4 g5 g7 g8 w1012970 w1012971 l1013810 l1013811 w1013814 hR; omega); (next => clear * - j5 j7 j8 p5 p6 p7 p8 p9 g5 g7 g8 w1012970 w1012971 l1013810 l1013811 w1013814 hR; omega); (next => clear * - j5 j7 j8 p5 p6 p7 p8 p9 g5 g7 g8 w1012970 w1012971 l1013810 l1013811 w1013814 hR; omega); (next => clear * - hR; omega)
    clear A1013812
    have l1013816 := L5 (1) (s 9 + q) (by clear * - hs1013815; omega) (by clear * - hs1013815; omega)
    have l1013817 := L5 (1) (s 9 + q - 1) (by clear * - hs1013815; omega) (by clear * - hs1013815; omega)
    have A1013818 := loc2t (s 0 + q)
    have w1013819 := Wc (s 0) (s 0 + q) (by ring)
    have w1013820 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013821 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m9 hlast hs1012972 hs1013815; omega
    clear A1013818
    have l1013822 := L5 (0) (s 0 + q) (by clear * - hs1013821; omega) (by clear * - hs1013821; omega)
    have l1013823 := L5 (0) (s 0 + q - 1) (by clear * - hs1013821; omega) (by clear * - hs1013821; omega)
    have A1013824 := loc2t (s 1 + q)
    have w1013825 := Wc (s 1) (s 1 + q) (by ring)
    have w1013826 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013824 (by clear * - m0 m9 hlast hs1013815; omega) (by clear * - hq1 m1 hs1012972; omega); clear * - j2 j6 p2 p6 g2 g6 w1012970 l1013810 w1013825 hR; omega)
  ·
    have l1013827 := L3 (1) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - m3 hs1012972; omega)
    have l1013828 := L2 (1) (s 6 + q - 1) (by clear * - m2 hs1012972; omega) (by clear * - hs1012972; omega)
    have A1013829 := loc2t (s 3 + q)
    have w1013830 := Wc (s 3) (s 3 + q) (by ring)
    have w1013831 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1013832 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013829 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012972; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 g3 w1013831 hR; omega); (next => clear * - j3 g3 w1013831 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1013830 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1013830 hR; omega)
    clear A1013829
    have l1013833 := L4 (0) (s 3 + q) (by clear * - hs1013832; omega) (by clear * - hs1013832; omega)
    have l1013834 := L4 (0) (s 3 + q - 1) (by clear * - hs1013832; omega) (by clear * - hs1013832; omega)
    have A1013835 := loc2t (s 9 + q)
    have w1013836 := Wc (s 9) (s 9 + q) (by ring)
    have w1013837 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1013838 : ((s 4 + 1 * K) < s 9 + q ∧ s 9 + q < (s 5 + 1 * K)) := by have hR := rT_28_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013835 (by clear * - m6 m7 m8 hs1012972; omega) (by clear * - m0 m1 m2 m9 hlast hs1013832; omega); rcases hR with hR | hR | hR; (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012970 l1013827 w1013837 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012970 l1013827 w1013837 hR; omega); (next => clear * - hR; omega)
    clear A1013835
    have l1013839 := L4 (1) (s 9 + q) (by clear * - hs1013838; omega) (by clear * - hs1013838; omega)
    have l1013840 := L4 (1) (s 9 + q - 1) (by clear * - hs1013838; omega) (by clear * - hs1013838; omega)
    have A1013841 := loc2t (s 0 + q)
    have w1013842 := Wc (s 0) (s 0 + q) (by ring)
    have w1013843 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013844 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m9 hlast hs1013832 hs1013838; omega
    clear A1013841
    have l1013845 := L4 (0) (s 0 + q) (by clear * - hs1013844; omega) (by clear * - hs1013844; omega)
    have l1013846 := L4 (0) (s 0 + q - 1) (by clear * - hs1013844; omega) (by clear * - hs1013844; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1013836 l1013839 w1013842 l1013845; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1013830 l1013833 w1013836 l1013839 w1013842 l1013845; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1013836 l1013839 w1013842 l1013845; omega
    have e3 : v 3 = 1 := by clear * - j3 g3 w1013830 w1013831 l1013833 l1013834; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1013836 l1013839 w1013842 l1013845; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1013836 l1013839 w1013842 l1013845; omega
    have e6 : v 6 = 2 := by clear * - j5 j6 j7 j8 p3 p5 p6 p7 p8 p9 g5 g7 g8 w1012970 w1012971 l1013827 l1013828 w1013830 w1013831 l1013833 l1013834 w1013837 l1013840; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1013836 l1013839 w1013842 l1013845; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1013836 l1013839 w1013842 l1013845; omega
    have e9 : v 9 = 1 := by clear * - j9 g9 w1013836 w1013837 l1013839 l1013840; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T69
  ·
    have l1013847 := L4 (1) (s 6 + q) (by clear * - hs1012972; omega) (by clear * - hs1012972; omega)
    have l1013848 := L4 (1) (s 6 + q - 1) (by clear * - hs1012972; omega) (by clear * - hs1012972; omega)
    have A1013849 := loc2t (s 3 + q)
    have w1013850 := Wc (s 3) (s 3 + q) (by ring)
    have w1013851 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1013852 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013849 (by clear * - m0 m1 m2 m6 m7 m8 m9 hlast hs1012972; omega) (by clear * - hq1 m3 hs1012972; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j5 p5 g3 g5 w1013850 w1013851 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1013850 hR; omega)
    clear A1013849
    have l1013853 := L4 (0) (s 3 + q) (by clear * - hs1013852; omega) (by clear * - hs1013852; omega)
    have l1013854 := L4 (0) (s 3 + q - 1) (by clear * - hs1013852; omega) (by clear * - hs1013852; omega)
    have A1013855 := loc2t (s 0 + q)
    have w1013856 := Wc (s 0) (s 0 + q) (by ring)
    have w1013857 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1013858 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m6 m7 m8 m9 hlast hs1012972 hs1013852; omega
    clear A1013855
    have l1013859 := L4 (0) (s 0 + q) (by clear * - hs1013858; omega) (by clear * - hs1013858; omega)
    have l1013860 := L4 (0) (s 0 + q - 1) (by clear * - hs1013858; omega) (by clear * - hs1013858; omega)
    have A1013861 := loc2t (s 1 + q)
    have w1013862 := Wc (s 1) (s 1 + q) (by ring)
    have w1013863 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1013864 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m6 m7 m8 m9 hlast hs1012972 hs1013852; omega
    clear A1013861
    have l1013865 := L4 (0) (s 1 + q) (by clear * - hs1013864; omega) (by clear * - hs1013864; omega)
    have l1013866 := L4 (0) (s 1 + q - 1) (by clear * - hs1013864; omega) (by clear * - hs1013864; omega)
    have A1013867 := loc2t (s 2 + q)
    have w1013868 := Wc (s 2) (s 2 + q) (by ring)
    have w1013869 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1013870 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m6 m7 m8 m9 hlast hs1012972 hs1013852; omega
    clear A1013867
    have l1013871 := L4 (0) (s 2 + q) (by clear * - hs1013870; omega) (by clear * - hs1013870; omega)
    have l1013872 := L4 (0) (s 2 + q - 1) (by clear * - hs1013870; omega) (by clear * - hs1013870; omega)
    have A1013873 := loc2t (s 7 + q)
    have w1013874 := Wc (s 7) (s 7 + q) (by ring)
    have w1013875 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1013876 : ((s 4 + 1 * K) < s 7 + q ∧ s 7 + q < (s 5 + 1 * K)) := by clear * - m0 m1 m2 m6 m7 m8 m9 hlast hs1012972 hs1013852; omega
    clear A1013873
    have l1013877 := L4 (1) (s 7 + q) (by clear * - hs1013876; omega) (by clear * - hs1013876; omega)
    have l1013878 := L4 (1) (s 7 + q - 1) (by clear * - hs1013876; omega) (by clear * - hs1013876; omega)
    have A1013879 := loc2t (s 8 + q)
    have w1013880 := Wc (s 8) (s 8 + q) (by ring)
    have w1013881 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_30_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013879 (by clear * - m6 m7 hs1012972; omega) (by clear * - m0 m1 m2 m8 m9 hlast hs1013852; omega); clear * - j7 j8 p7 p8 g7 g8 w1012970 l1013847 w1013880 hR; omega)
theorem sub2007132 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2007133 := loc2t (s 0 + q)
  have w2007134 := Wc (s 0) (s 0 + q) (by ring)
  have w2007135 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2007136 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 0 + q ∧ s 0 + q < (s 8 + 0 * K)) ∨ s 0 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007133 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w2007134 hR; omega); (next => clear * - j1 p1 g1 w2007134 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007134 w2007135 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007134 w2007135 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 p6 g0 g6 w2007134 w2007135 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p8 g0 g8 w2007134 w2007135 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2007134 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A2007133
  rcases hs2007136 with hs2007136 | hs2007136 | hs2007136 | hs2007136 | hs2007136 | hs2007136 | hs2007136 | hs2007136 | hs2007136 | hs2007136 | hs2007136 | hs2007136
  ·
    have l2007137 := L0 (0) (s 0 + q) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    have l2007138 := L0 (0) (s 0 + q - 1) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g8 w2007135 l2007138; omega) with h2007139 | h2007139
    ·
      rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g8 w2007135 l2007138; omega) with h2007140 | h2007140
      ·
        rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g8 w2007135 l2007138; omega) with h2007141 | h2007141
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w2007135 l2007138; omega
          have e1 : v 1 = 1 := by clear * - h2007139; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007135 l2007138; omega
          have e3 : v 3 = 1 := by clear * - h2007140; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007135 l2007138; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007135 l2007138; omega
          have e6 : v 6 = 1 := by clear * - h2007141; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007135 l2007138; omega
          have e8 : v 8 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g5 g7 g9 w2007135 l2007138 h2007139 h2007140 h2007141; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007135 l2007138; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w2007135 l2007138; omega
          have e1 : v 1 = 1 := by clear * - h2007139; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007135 l2007138; omega
          have e3 : v 3 = 1 := by clear * - h2007140; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007135 l2007138; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007135 l2007138; omega
          have e6 : v 6 = 2 := by clear * - h2007141; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007135 l2007138; omega
          have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g8 w2007135 l2007138 h2007141; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007135 l2007138; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w2007135 l2007138; omega
        have e1 : v 1 = 1 := by clear * - h2007139; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007135 l2007138; omega
        have e3 : v 3 = 2 := by clear * - h2007140; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007135 l2007138; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007135 l2007138; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g8 w2007135 l2007138 h2007140; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007135 l2007138; omega
        have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g8 w2007135 l2007138 h2007140; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007135 l2007138; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w2007135 l2007138; omega
      have e1 : v 1 = 2 := by clear * - h2007139; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007135 l2007138; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 w2007135 l2007138 h2007139; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007135 l2007138; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007135 l2007138; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 w2007135 l2007138 h2007139; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007135 l2007138; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 w2007135 l2007138 h2007139; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007135 l2007138; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
  ·
    have l2007142 := L2 (0) (s 0 + q) (by clear * - hs2007136; omega) (by clear * - m2 hs2007136; omega)
    have l2007143 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2007136; omega) (by clear * - hs2007136; omega)
    have A2007144 := loc2u (s 2 - q)
    have w2007145 := Wc (s 2 - q) (s 2) (by ring)
    have w2007146 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs2007147 : s 2 - q = (s 0 + 0 * K) := by clear * - hs2007136; omega
    clear A2007144
    have l2007148 := L0 (0) (s 2 - q) (by clear * - hs2007136; omega) (by clear * - m0 hs2007136; omega)
    have l2007149 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs2007136; omega) (by clear * - hs2007136; omega)
    have A2007150 := loc2t (s 9 + q)
    have w2007151 := Wc (s 9) (s 9 + q) (by ring)
    have w2007152 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs2007153 : ((s 9 + 0 * K) < s 9 + q ∧ s 9 + q < (s 0 + 1 * K)) ∨ s 9 + q = (s 0 + 1 * K) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007150 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs2007136; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p0 g1 g9 w2007135 l2007143 w2007152 hR; omega); (next => clear * - j0 j9 p0 g0 g9 w2007152 hR; omega); (next => clear * - hR; omega)
    clear A2007150
    rcases hs2007153 with hs2007153 | hs2007153 | hs2007153
    ·
      have l2007154 := L9 (0) (s 9 + q) (by clear * - hs2007153; omega) (by clear * - hs2007153; omega)
      have l2007155 := L9 (0) (s 9 + q - 1) (by clear * - hs2007153; omega) (by clear * - hs2007153; omega)
      have A2007156 := loc2t (s 2 + q)
      have w2007157 := Wc (s 2) (s 2 + q) (by ring)
      have w2007158 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2007159 : ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 m8 hs2007136 hs2007153; omega
      clear A2007156
      have l2007160 := L9 (0) (s 2 + q) (by clear * - hs2007159; omega) (by clear * - hs2007159; omega)
      have l2007161 := L9 (0) (s 2 + q - 1) (by clear * - hs2007159; omega) (by clear * - hs2007159; omega)
      rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 w2007134 l2007142 w2007152 l2007155 w2007157 l2007160; omega) with h2007162 | h2007162
      ·
        rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 w2007134 l2007142 w2007152 l2007155 w2007157 l2007160; omega) with h2007163 | h2007163
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007142 w2007157 l2007160; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w2007134 w2007135 l2007142 l2007143 w2007157 l2007160; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007142 w2007157 l2007160; omega
          have e3 : v 3 = 1 := by clear * - h2007162; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007142 w2007157 l2007160; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007142 w2007157 l2007160; omega
          have e6 : v 6 = 1 := by clear * - h2007163; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007142 w2007157 l2007160; omega
          have e8 : v 8 = 2 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k7 k9 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g9 w2007134 l2007142 w2007157 l2007160 h2007162 h2007163; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007142 w2007157 l2007160; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007142 w2007157 l2007160; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w2007134 w2007135 l2007142 l2007143 w2007157 l2007160; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007142 w2007157 l2007160; omega
          have e3 : v 3 = 1 := by clear * - h2007162; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007142 w2007157 l2007160; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007142 w2007157 l2007160; omega
          have e6 : v 6 = 2 := by clear * - h2007163; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007142 w2007157 l2007160; omega
          have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g8 w2007134 l2007142 w2007152 l2007155 w2007157 l2007160 h2007163; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007142 w2007157 l2007160; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007142 w2007157 l2007160; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w2007134 w2007135 l2007142 l2007143 w2007157 l2007160; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007142 w2007157 l2007160; omega
        have e3 : v 3 = 2 := by clear * - h2007162; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007142 w2007157 l2007160; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007142 w2007157 l2007160; omega
        have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p9 p0 g6 g8 w2007134 l2007142 w2007152 l2007155 w2007157 l2007160 h2007162; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007142 w2007157 l2007160; omega
        have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p9 p0 g6 g8 w2007134 l2007142 w2007152 l2007155 w2007157 l2007160 h2007162; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007142 w2007157 l2007160; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
    ·
      have l2007164 := L0 (1) (s 9 + q) (by clear * - hs2007153; omega) (by clear * - m0 hs2007153; omega)
      have l2007165 := L9 (0) (s 9 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs2007153; omega)
      rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g8 w2007151 w2007152 l2007164 l2007165; omega) with h2007166 | h2007166
      ·
        rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g8 w2007151 w2007152 l2007164 l2007165; omega) with h2007167 | h2007167
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007151 l2007164; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w2007135 l2007143 w2007151 l2007164; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007151 l2007164; omega
          have e3 : v 3 = 1 := by clear * - h2007166; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007151 l2007164; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007151 l2007164; omega
          have e6 : v 6 = 1 := by clear * - h2007167; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007151 l2007164; omega
          have e8 : v 8 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g7 g9 w2007134 l2007142 w2007151 l2007164 h2007166 h2007167; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007151 l2007164; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007151 l2007164; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w2007135 l2007143 w2007151 l2007164; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007151 l2007164; omega
          have e3 : v 3 = 1 := by clear * - h2007166; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007151 l2007164; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007151 l2007164; omega
          have e6 : v 6 = 2 := by clear * - h2007167; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007151 l2007164; omega
          have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g8 w2007151 w2007152 l2007164 l2007165 h2007167; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007151 l2007164; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007151 l2007164; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w2007135 l2007143 w2007151 l2007164; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007151 l2007164; omega
        have e3 : v 3 = 2 := by clear * - h2007166; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007151 l2007164; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007151 l2007164; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g8 w2007151 w2007152 l2007164 l2007165 h2007166; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007151 l2007164; omega
        have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g8 w2007151 w2007152 l2007164 l2007165 h2007166; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007151 l2007164; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
    ·
      have l2007168 := L1 (1) (s 9 + q) (by clear * - hs2007153; omega) (by clear * - hs2007153; omega)
      have l2007169 := L1 (1) (s 9 + q - 1) (by clear * - hs2007153; omega) (by clear * - hs2007153; omega)
      have A2007170 := loc2u (s 3 - q)
      have w2007171 := Wc (s 3 - q) (s 3) (by ring)
      have w2007172 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs2007173 : s 3 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 3 - q ∧ s 3 - q < (s 2 + 0 * K)) := by have hR := rU_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007170 (by clear * - m2 hs2007136; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j9 k2 p2 p3 p0 g3 g9 w2007152 l2007169 w2007171 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w2007171 hR; omega); (next => clear * - j3 p3 g3 w2007171 hR; omega)
      clear A2007170
      rcases hs2007173 with hs2007173 | hs2007173
      ·
        have l2007174 := L1 (0) (s 3 - q) (by clear * - hs2007173; omega) (by clear * - hs2007153 hs2007173; omega)
        have l2007175 := L0 (0) (s 3 - q - 1) (by clear * - m2 hs2007136; omega) (by clear * - hs2007173; omega)
        have A2007176 := loc2t (s 1 + q)
        have w2007177 := Wc (s 1) (s 1 + q) (by ring)
        have w2007178 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs2007179 : s 1 + q = (s 3 + 0 * K) := by clear * - hs2007173; omega
        clear A2007176
        have l2007180 := L3 (0) (s 1 + q) (by clear * - hs2007173; omega) (by clear * - m3 hs2007173; omega)
        have l2007181 := L2 (0) (s 1 + q - 1) (by clear * - m0 hs2007136; omega) (by clear * - hs2007173; omega)
        have A2007182 := loc2u (s 1 - q)
        have w2007183 := Wc (s 1 - q) (s 1) (by ring)
        have w2007184 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs2007185 : ((s 4 - 1 * K) < s 1 - q ∧ s 1 - q < (s 5 - 1 * K)) ∨ s 1 - q = (s 6 - 1 * K) ∨ ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) ∨ ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) ∨ s 1 - q = (s 8 - 1 * K) := by have hR := rU_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007182 (by clear * - hq1 hs2007173; omega) (by clear * - hs2007153; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j9 k2 p1 p2 p3 p0 g3 g9 w2007152 l2007169 w2007184 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2007183 w2007184 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2007183 w2007184 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2007171 l2007174 w2007183 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2007183 w2007184 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2007184 hR; omega)
        clear A2007182
        rcases hs2007185 with hs2007185 | hs2007185 | hs2007185 | hs2007185 | hs2007185
        ·
          have l2007186 := L4 (-1) (s 1 - q) (by clear * - hs2007185; omega) (by clear * - hs2007185; omega)
          have l2007187 := L4 (-1) (s 1 - q - 1) (by clear * - hs2007185; omega) (by clear * - hs2007185; omega)
          rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j5 j6 j7 j8 j9 k5 k7 p1 p5 p6 p7 p8 p9 p0 g6 g8 g9 w2007152 l2007169 w2007183 w2007184 l2007186 l2007187; omega) with h2007188 | h2007188
          ·
            have e0 : v 0 = -1 := by clear * - j0 j9 p1 p0 g0 g9 w2007152 l2007169 w2007183 w2007184 l2007186 l2007187; omega
            have e1 : v 1 = 1 := by clear * - j1 g1 w2007183 w2007184 l2007186 l2007187; omega
            have e2 : v 2 = -1 := by clear * - j0 j9 k2 p1 p0 g2 g9 w2007152 l2007169 w2007183 w2007184 l2007186 l2007187; omega
            have e3 : v 3 = 1 := by clear * - j0 j2 j3 j9 k2 p1 p2 p3 p0 g3 g9 w2007152 l2007169 w2007171 l2007174 w2007183 w2007184 l2007186 l2007187; omega
            have e4 : v 4 = -1 := by clear * - j4 p4 g4 w2007171 l2007174 w2007183 l2007186; omega
            have e5 : v 5 = -1 := by clear * - j0 j9 k5 p1 p0 g5 g9 w2007152 l2007169 w2007183 w2007184 l2007186 l2007187; omega
            have e6 : v 6 = 1 := by clear * - h2007188; omega
            have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p0 g7 g9 w2007152 l2007169 w2007183 w2007184 l2007186 l2007187; omega
            have e8 : v 8 = 2 := by clear * - j0 j5 j6 j7 j8 j9 k5 k7 p1 p5 p6 p7 p8 p9 p0 g5 g7 g9 w2007152 l2007169 w2007183 w2007184 l2007186 l2007187 h2007188; omega
            have e9 : v 9 = -1 := by clear * - j9 p0 g9 w2007135 l2007143 w2007152 l2007169; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
          ·
            have e0 : v 0 = -1 := by clear * - j0 j9 p1 p0 g0 g9 w2007152 l2007169 w2007183 w2007184 l2007186 l2007187; omega
            have e1 : v 1 = 1 := by clear * - j1 g1 w2007183 w2007184 l2007186 l2007187; omega
            have e2 : v 2 = -1 := by clear * - j0 j9 k2 p1 p0 g2 g9 w2007152 l2007169 w2007183 w2007184 l2007186 l2007187; omega
            have e3 : v 3 = 1 := by clear * - j0 j2 j3 j9 k2 p1 p2 p3 p0 g3 g9 w2007152 l2007169 w2007171 l2007174 w2007183 w2007184 l2007186 l2007187; omega
            have e4 : v 4 = -1 := by clear * - j4 p4 g4 w2007171 l2007174 w2007183 l2007186; omega
            have e5 : v 5 = -1 := by clear * - j0 j9 k5 p1 p0 g5 g9 w2007152 l2007169 w2007183 w2007184 l2007186 l2007187; omega
            have e6 : v 6 = 2 := by clear * - h2007188; omega
            have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p0 g7 g9 w2007152 l2007169 w2007183 w2007184 l2007186 l2007187; omega
            have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 j9 k5 k7 p1 p5 p6 p7 p8 p9 p0 g8 g9 w2007152 l2007169 w2007183 w2007184 l2007186 l2007187 h2007188; omega
            have e9 : v 9 = -1 := by clear * - j9 p0 g9 w2007135 l2007143 w2007152 l2007169; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
        ·
          have l2007189 := L6 (-1) (s 1 - q) (by clear * - hs2007185; omega) (by clear * - m6 hs2007185; omega)
          have l2007190 := L5 (-1) (s 1 - q - 1) (by clear * - m5 hs2007185; omega) (by clear * - hs2007185; omega)
          have A2007191 := loc2t (s 6 + q)
          have w2007192 := Wc (s 6) (s 6 + q) (by ring)
          have w2007193 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
          have hs2007194 : s 6 + q = (s 1 + 1 * K) := by clear * - hs2007185; omega
          clear A2007191
          have l2007195 := L1 (1) (s 6 + q) (by clear * - hs2007185; omega) (by clear * - m6 m7 m8 hs2007153; omega)
          have l2007196 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs2007185; omega) (by clear * - hs2007185; omega)
          have A2007197 := loc2t (s 7 + q)
          have w2007198 := Wc (s 7) (s 7 + q) (by ring)
          have w2007199 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
          have hs2007200 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m6 m7 m8 hs2007153 hs2007185; omega
          clear A2007197
          have l2007201 := L1 (1) (s 7 + q) (by clear * - hs2007200; omega) (by clear * - hs2007200; omega)
          have l2007202 := L1 (1) (s 7 + q - 1) (by clear * - hs2007200; omega) (by clear * - hs2007200; omega)
          have A2007203 := loc2t (s 3 + q)
          have w2007204 := Wc (s 3) (s 3 + q) (by ring)
          have w2007205 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
          have hs2007206 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) ∨ ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007203 (by clear * - hA m2 hs2007153 hs2007173 hs2007194; omega) (by clear * - m3 m4 m5 hs2007194; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j7 p1 p3 p7 g1 g7 w2007134 l2007142 w2007198 l2007201 w2007205 hR; omega); (next => clear * - j1 j7 p1 p3 p7 g1 g7 w2007134 l2007142 w2007198 l2007201 w2007205 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p3 p8 g1 g8 w2007134 l2007142 w2007198 l2007201 w2007205 hR; omega); (next => clear * - j1 j8 p1 p3 p8 g1 g8 w2007134 l2007142 w2007198 l2007201 w2007205 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p0 g1 g3 w2007135 l2007143 w2007204 w2007205 hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w2007184 l2007190 w2007204 hR; omega)
          clear A2007203
          rcases hs2007206 with hs2007206 | hs2007206 | hs2007206
          ·
            have l2007207 := L7 (0) (s 3 + q) (by clear * - hs2007206; omega) (by clear * - hs2007206; omega)
            have l2007208 := L7 (0) (s 3 + q - 1) (by clear * - hs2007206; omega) (by clear * - hs2007206; omega)
            have e0 : v 0 = -1 := by clear * - j0 j9 p3 p0 g0 g9 w2007134 l2007142 w2007152 l2007169 w2007198 l2007201 w2007205 l2007208; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 p3 g1 w2007134 l2007142 w2007198 l2007201 w2007205 l2007208; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w2007198 l2007201 w2007205 l2007208; omega
            have e3 : v 3 = 1 := by clear * - j3 g3 w2007171 l2007174 w2007198 l2007201 w2007205 l2007208; omega
            have e4 : v 4 = -1 := by clear * - j4 j5 p1 p3 p4 p5 g4 g5 w2007134 l2007142 w2007171 l2007174 w2007184 l2007190 w2007198 l2007201 w2007205 l2007208; omega
            have e5 : v 5 = -1 := by clear * - j4 j5 p1 p3 p4 p5 g4 g5 w2007134 l2007142 w2007171 l2007174 w2007184 l2007190 w2007198 l2007201 w2007205 l2007208; omega
            have e6 : v 6 = 2 := by clear * - j4 j5 j6 j7 p1 p3 p4 p5 p6 p7 g4 g5 g7 w2007134 l2007142 w2007171 l2007174 w2007183 w2007184 l2007189 l2007190 w2007198 l2007201 w2007205 l2007208; omega
            have e7 : v 7 = -1 := by clear * - j7 p7 g7 w2007183 l2007189 w2007198 l2007201; omega
            have e8 : v 8 = 1 := by clear * - j8 p8 p9 g8 w2007152 l2007169 w2007198 l2007201; omega
            have e9 : v 9 = -1 := by clear * - j9 p0 g9 w2007135 l2007143 w2007152 l2007169; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
          ·
            have l2007209 := L8 (0) (s 3 + q) (by clear * - hs2007206; omega) (by clear * - m8 hs2007206; omega)
            have l2007210 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs2007206; omega) (by clear * - hs2007206; omega)
            have e0 : v 0 = -1 := by clear * - j0 j9 p3 p0 g0 g9 w2007134 l2007142 w2007152 l2007169 w2007198 l2007201 w2007205 l2007210; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 p3 g1 w2007134 l2007142 w2007198 l2007201 w2007205 l2007210; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w2007198 l2007201 w2007205 l2007210; omega
            have e3 : v 3 = 1 := by clear * - j3 g3 w2007171 l2007174 w2007198 l2007201 w2007205 l2007210; omega
            have e4 : v 4 = -1 := by clear * - j4 j5 p1 p3 p4 p5 g4 g5 w2007134 l2007142 w2007171 l2007174 w2007184 l2007190 w2007198 l2007201 w2007205 l2007210; omega
            have e5 : v 5 = -1 := by clear * - j4 j5 p1 p3 p4 p5 g4 g5 w2007134 l2007142 w2007171 l2007174 w2007184 l2007190 w2007198 l2007201 w2007205 l2007210; omega
            have e6 : v 6 = 2 := by clear * - j4 j5 j6 j7 p1 p3 p4 p5 p6 p7 g4 g5 g7 w2007134 l2007142 w2007171 l2007174 w2007183 w2007184 l2007189 l2007190 w2007198 l2007201 w2007205 l2007210; omega
            have e7 : v 7 = -1 := by clear * - j7 p7 g7 w2007183 l2007189 w2007198 l2007201; omega
            have e8 : v 8 = 1 := by clear * - j8 p8 p9 g8 w2007152 l2007169 w2007198 l2007201; omega
            have e9 : v 9 = -1 := by clear * - j9 p0 g9 w2007135 l2007143 w2007152 l2007169; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
          ·
            have l2007211 := L9 (0) (s 3 + q) (by clear * - hs2007206; omega) (by clear * - hs2007206; omega)
            have l2007212 := L9 (0) (s 3 + q - 1) (by clear * - hs2007206; omega) (by clear * - hs2007206; omega)
            have e0 : v 0 = -1 := by clear * - j0 p3 p0 g0 w2007134 l2007142 w2007205 l2007212; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 p3 p0 g1 w2007134 w2007135 l2007142 l2007143 w2007205 l2007212; omega
            have e2 : v 2 = -1 := by clear * - j0 k2 p3 p0 g2 w2007134 l2007142 w2007205 l2007212; omega
            have e3 : v 3 = 1 := by clear * - j3 p0 g3 w2007135 l2007143 w2007171 l2007174 w2007205 l2007212; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 p3 p0 g4 w2007134 l2007142 w2007205 l2007212; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p3 p0 g5 w2007134 l2007142 w2007205 l2007212; omega
            have e6 : v 6 = 2 := by clear * - j4 j5 j6 j7 p1 p3 p4 p5 p6 p7 p0 g4 g5 g7 w2007134 w2007135 l2007142 l2007143 w2007171 l2007174 w2007183 w2007184 l2007189 l2007190 w2007198 l2007201 w2007205 l2007212; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p3 p0 g7 w2007134 l2007142 w2007205 l2007212; omega
            have e8 : v 8 = 1 := by clear * - j8 p8 p9 g8 w2007152 l2007169 w2007198 l2007201; omega
            have e9 : v 9 = -1 := by clear * - j0 k9 p3 p0 g9 w2007134 l2007142 w2007205 l2007212; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
        ·
          have l2007213 := L6 (-1) (s 1 - q) (by clear * - hs2007185; omega) (by clear * - hs2007185; omega)
          have l2007214 := L6 (-1) (s 1 - q - 1) (by clear * - hs2007185; omega) (by clear * - hs2007185; omega)
          have e0 : v 0 = -1 := by clear * - j0 j9 p1 p0 g0 g9 w2007152 l2007169 w2007183 w2007184 l2007213 l2007214; omega
          have e1 : v 1 = 1 := by clear * - j1 g1 w2007183 w2007184 l2007213 l2007214; omega
          have e2 : v 2 = -1 := by clear * - j0 j9 k2 p1 p0 g2 g9 w2007152 l2007169 w2007183 w2007184 l2007213 l2007214; omega
          have e3 : v 3 = 1 := by clear * - j0 j2 j3 j9 k2 p1 p2 p3 p0 g3 g9 w2007152 l2007169 w2007171 l2007174 w2007183 w2007184 l2007213 l2007214; omega
          have e4 : v 4 = -1 := by clear * - j0 j9 k4 p1 p0 g4 g9 w2007152 l2007169 w2007183 w2007184 l2007213 l2007214; omega
          have e5 : v 5 = -1 := by clear * - j0 j9 k5 p1 p0 g5 g9 w2007152 l2007169 w2007183 w2007184 l2007213 l2007214; omega
          have e6 : v 6 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j9 k2 k4 k5 p1 p2 p3 p4 p5 p6 p0 g3 g6 g9 w2007152 l2007169 w2007183 w2007184 l2007213 l2007214; omega
          have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p0 g7 g9 w2007152 l2007169 w2007183 w2007184 l2007213 l2007214; omega
          have e8 : v 8 = 2 := by clear * - j0 j7 j8 j9 k7 p1 p7 p8 p9 p0 g7 g9 w2007152 l2007169 w2007183 w2007184 l2007213 l2007214; omega
          have e9 : v 9 = -1 := by clear * - j9 p0 g9 w2007135 l2007143 w2007152 l2007169; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
        ·
          have l2007215 := L7 (-1) (s 1 - q) (by clear * - hs2007185; omega) (by clear * - hs2007185; omega)
          have l2007216 := L7 (-1) (s 1 - q - 1) (by clear * - hs2007185; omega) (by clear * - hs2007185; omega)
          have e0 : v 0 = -1 := by clear * - j0 j9 p1 p0 g0 g9 w2007152 l2007169 w2007183 w2007184 l2007215 l2007216; omega
          have e1 : v 1 = 1 := by clear * - j1 g1 w2007183 w2007184 l2007215 l2007216; omega
          have e2 : v 2 = -1 := by clear * - j0 j9 k2 p1 p0 g2 g9 w2007152 l2007169 w2007183 w2007184 l2007215 l2007216; omega
          have e3 : v 3 = 1 := by clear * - j0 j2 j3 j9 k2 p1 p2 p3 p0 g3 g9 w2007152 l2007169 w2007171 l2007174 w2007183 w2007184 l2007215 l2007216; omega
          have e4 : v 4 = -1 := by clear * - j0 j9 k4 p1 p0 g4 g9 w2007152 l2007169 w2007183 w2007184 l2007215 l2007216; omega
          have e5 : v 5 = -1 := by clear * - j0 j9 k5 p1 p0 g5 g9 w2007152 l2007169 w2007183 w2007184 l2007215 l2007216; omega
          have e6 : v 6 = 2 := by clear * - j0 j2 j3 j4 j5 j6 j7 j9 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g3 g4 g5 g7 g9 w2007152 l2007169 w2007171 l2007174 w2007183 w2007184 l2007215 l2007216; omega
          have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p0 g7 g9 w2007152 l2007169 w2007183 w2007184 l2007215 l2007216; omega
          have e8 : v 8 = 1 := by clear * - j8 p8 p9 g8 w2007152 l2007169 w2007183 l2007215; omega
          have e9 : v 9 = -1 := by clear * - j9 p0 g9 w2007135 l2007143 w2007152 l2007169; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
        ·
          have l2007217 := L8 (-1) (s 1 - q) (by clear * - hs2007185; omega) (by clear * - hs2007153; omega)
          have l2007218 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs2007185; omega) (by clear * - hs2007185; omega)
          have A2007219 := loc2t (s 3 + q)
          have w2007220 := Wc (s 3) (s 3 + q) (by ring)
          have w2007221 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
          have hs2007222 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007219 (by clear * - hA m3 m4 m5 m6 m7 hs2007173 hs2007185; omega) (by clear * - hq1 hs2007173; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j9 p3 p9 p0 g0 g9 w2007134 l2007142 w2007221 hR; omega); (next => clear * - j0 j9 p3 p9 p0 g0 g9 w2007134 l2007142 w2007221 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p0 g1 g3 w2007135 l2007143 w2007220 w2007221 hR; omega); (next => clear * - j0 j2 j3 j9 k2 p2 p3 p0 g3 g9 w2007152 l2007169 w2007220 hR; omega)
          clear A2007219
          have l2007223 := L9 (0) (s 3 + q) (by clear * - hs2007222; omega) (by clear * - hs2007222; omega)
          have l2007224 := L9 (0) (s 3 + q - 1) (by clear * - hs2007222; omega) (by clear * - hs2007222; omega)
          rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j3 j4 j5 j6 j7 k4 k5 k7 p1 p3 p4 p5 p6 p7 p0 g3 g6 w2007134 l2007142 w2007184 l2007218 w2007221 l2007224; omega) with h2007225 | h2007225
          ·
            have e0 : v 0 = -1 := by clear * - j0 p3 p0 g0 w2007134 l2007142 w2007221 l2007224; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 p3 p0 g1 w2007134 w2007135 l2007142 l2007143 w2007221 l2007224; omega
            have e2 : v 2 = -1 := by clear * - j0 k2 p3 p0 g2 w2007134 l2007142 w2007221 l2007224; omega
            have e3 : v 3 = 1 := by clear * - j3 p0 g3 w2007135 l2007143 w2007171 l2007174 w2007221 l2007224; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 p3 p0 g4 w2007134 l2007142 w2007221 l2007224; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p3 p0 g5 w2007134 l2007142 w2007221 l2007224; omega
            have e6 : v 6 = 1 := by clear * - h2007225; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p3 p0 g7 w2007134 l2007142 w2007221 l2007224; omega
            have e8 : v 8 = 2 := by clear * - j4 j5 j6 j7 j8 j9 p1 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g9 w2007134 w2007135 l2007142 l2007143 w2007152 l2007169 w2007171 l2007174 w2007184 l2007218 w2007221 l2007224 h2007225; omega
            have e9 : v 9 = -1 := by clear * - j0 k9 p3 p0 g9 w2007134 l2007142 w2007221 l2007224; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
          ·
            have e0 : v 0 = -1 := by clear * - j0 p3 p0 g0 w2007134 l2007142 w2007221 l2007224; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 p3 p0 g1 w2007134 w2007135 l2007142 l2007143 w2007221 l2007224; omega
            have e2 : v 2 = -1 := by clear * - j0 k2 p3 p0 g2 w2007134 l2007142 w2007221 l2007224; omega
            have e3 : v 3 = 1 := by clear * - j3 p0 g3 w2007135 l2007143 w2007171 l2007174 w2007221 l2007224; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 p3 p0 g4 w2007134 l2007142 w2007221 l2007224; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p3 p0 g5 w2007134 l2007142 w2007221 l2007224; omega
            have e6 : v 6 = 2 := by clear * - h2007225; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p3 p0 g7 w2007134 l2007142 w2007221 l2007224; omega
            have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g8 w2007134 w2007135 l2007142 l2007143 w2007152 l2007169 w2007221 l2007224 h2007225; omega
            have e9 : v 9 = -1 := by clear * - j0 k9 p3 p0 g9 w2007134 l2007142 w2007221 l2007224; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
      ·
        have l2007226 := L1 (0) (s 3 - q) (by clear * - hs2007173; omega) (by clear * - hs2007173; omega)
        have l2007227 := L1 (0) (s 3 - q - 1) (by clear * - hs2007173; omega) (by clear * - hs2007173; omega)
        rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 g9 w2007134 l2007142 w2007152 l2007169 w2007172 l2007227; omega) with h2007228 | h2007228
        ·
          have e0 : v 0 = -1 := by clear * - j0 j9 p3 p0 g0 g9 w2007134 l2007142 w2007152 l2007169 w2007172 l2007227; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p3 g1 w2007134 l2007142 w2007172 l2007227; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w2007172 l2007227; omega
          have e3 : v 3 = 1 := by clear * - j3 g3 w2007171 w2007172 l2007226 l2007227; omega
          have e4 : v 4 = -1 := by clear * - j0 j9 k4 p3 p0 g4 g9 w2007134 l2007142 w2007152 l2007169 w2007172 l2007227; omega
          have e5 : v 5 = -1 := by clear * - j0 j9 k5 p3 p0 g5 g9 w2007134 l2007142 w2007152 l2007169 w2007172 l2007227; omega
          have e6 : v 6 = 1 := by clear * - h2007228; omega
          have e7 : v 7 = -1 := by clear * - j0 j9 k7 p3 p0 g7 g9 w2007134 l2007142 w2007152 l2007169 w2007172 l2007227; omega
          have e8 : v 8 = 2 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g4 g5 g7 g9 w2007134 l2007142 w2007152 l2007169 w2007171 w2007172 l2007226 l2007227 h2007228; omega
          have e9 : v 9 = -1 := by clear * - j0 j9 k9 p3 p0 g9 w2007134 l2007142 w2007152 l2007169 w2007172 l2007227; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
        ·
          have e0 : v 0 = -1 := by clear * - j0 j9 p3 p0 g0 g9 w2007134 l2007142 w2007152 l2007169 w2007172 l2007227; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p3 g1 w2007134 l2007142 w2007172 l2007227; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w2007172 l2007227; omega
          have e3 : v 3 = 1 := by clear * - j3 g3 w2007171 w2007172 l2007226 l2007227; omega
          have e4 : v 4 = -1 := by clear * - j0 j9 k4 p3 p0 g4 g9 w2007134 l2007142 w2007152 l2007169 w2007172 l2007227; omega
          have e5 : v 5 = -1 := by clear * - j0 j9 k5 p3 p0 g5 g9 w2007134 l2007142 w2007152 l2007169 w2007172 l2007227; omega
          have e6 : v 6 = 2 := by clear * - h2007228; omega
          have e7 : v 7 = -1 := by clear * - j0 j9 k7 p3 p0 g7 g9 w2007134 l2007142 w2007152 l2007169 w2007172 l2007227; omega
          have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g8 g9 w2007134 l2007142 w2007152 l2007169 w2007172 l2007227 h2007228; omega
          have e9 : v 9 = -1 := by clear * - j0 j9 k9 p3 p0 g9 w2007134 l2007142 w2007152 l2007169 w2007172 l2007227; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
  ·
    have l2007229 := L2 (0) (s 0 + q) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    have l2007230 := L2 (0) (s 0 + q - 1) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k7 k9 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 w2007134 w2007135 l2007229 l2007230; omega) with h2007231 | h2007231
    ·
      rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k7 k9 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 w2007134 w2007135 l2007229 l2007230; omega) with h2007232 | h2007232
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 w2007135 l2007229 l2007230; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w2007134 w2007135 l2007229 l2007230; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 w2007135 l2007229 l2007230; omega
        have e3 : v 3 = 1 := by clear * - h2007231; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 w2007135 l2007229 l2007230; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 w2007135 l2007229 l2007230; omega
        have e6 : v 6 = 1 := by clear * - h2007232; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 w2007135 l2007229 l2007230; omega
        have e8 : v 8 = 2 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k7 k9 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g9 w2007134 w2007135 l2007229 l2007230 h2007231 h2007232; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 w2007135 l2007229 l2007230; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 w2007135 l2007229 l2007230; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w2007134 w2007135 l2007229 l2007230; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 w2007135 l2007229 l2007230; omega
        have e3 : v 3 = 1 := by clear * - h2007231; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 w2007135 l2007229 l2007230; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 w2007135 l2007229 l2007230; omega
        have e6 : v 6 = 2 := by clear * - h2007232; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 w2007135 l2007229 l2007230; omega
        have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k7 k9 p3 p4 p5 p6 p7 p8 p9 p0 g3 g8 w2007134 w2007135 l2007229 l2007230 h2007232; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 w2007135 l2007229 l2007230; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 w2007135 l2007229 l2007230; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w2007134 w2007135 l2007229 l2007230; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 w2007135 l2007229 l2007230; omega
      have e3 : v 3 = 2 := by clear * - h2007231; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 w2007135 l2007229 l2007230; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 w2007135 l2007229 l2007230; omega
      have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k7 k9 p3 p4 p5 p6 p7 p8 p9 p0 g6 g8 w2007134 w2007135 l2007229 l2007230 h2007231; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 w2007135 l2007229 l2007230; omega
      have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k7 k9 p3 p4 p5 p6 p7 p8 p9 p0 g6 g8 w2007134 w2007135 l2007229 l2007230 h2007231; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 w2007135 l2007229 l2007230; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
  ·
    have l2007233 := L4 (0) (s 0 + q) (by clear * - hs2007136; omega) (by clear * - m4 hs2007136; omega)
    have l2007234 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2007136; omega) (by clear * - hs2007136; omega)
    have A2007235 := loc2u (s 0 - q)
    have w2007236 := Wc (s 0 - q) (s 0) (by ring)
    have w2007237 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2007238 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 7 - 1 * K) < s 0 - q ∧ s 0 - q < (s 8 - 1 * K)) ∨ s 0 - q = (s 9 - 1 * K) ∨ ((s 9 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by have hR := rU_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007235 (by clear * - hq1 hs2007136; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2007134 l2007233 w2007237 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2007134 l2007233 w2007237 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p8 g0 g8 w2007236 w2007237 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2007236 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A2007235
    rcases hs2007238 with hs2007238 | hs2007238 | hs2007238 | hs2007238 | hs2007238 | hs2007238 | hs2007238
    ·
      have l2007239 := L4 (-1) (s 0 - q) (by clear * - hs2007238; omega) (by clear * - hs2007238; omega)
      have l2007240 := L4 (-1) (s 0 - q - 1) (by clear * - hs2007238; omega) (by clear * - hs2007238; omega)
      rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j5 j6 j7 j8 j9 k5 k7 k9 p5 p6 p7 p8 p9 p0 g6 g8 w2007134 l2007233 w2007237 l2007240; omega) with h2007241 | h2007241
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 l2007233 w2007237 l2007240; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007237 l2007240; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 l2007233 w2007237 l2007240; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007237 l2007240; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 l2007233 w2007237 l2007240; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 l2007233 w2007237 l2007240; omega
        have e6 : v 6 = 1 := by clear * - h2007241; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 l2007233 w2007237 l2007240; omega
        have e8 : v 8 = 2 := by clear * - j0 j5 j6 j7 j8 j9 k5 k7 k9 p5 p6 p7 p8 p9 p0 g5 g7 g9 w2007134 l2007233 w2007237 l2007240 h2007241; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 l2007233 w2007237 l2007240; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 l2007233 w2007237 l2007240; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007237 l2007240; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 l2007233 w2007237 l2007240; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007237 l2007240; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 l2007233 w2007237 l2007240; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 l2007233 w2007237 l2007240; omega
        have e6 : v 6 = 2 := by clear * - h2007241; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 l2007233 w2007237 l2007240; omega
        have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 j9 k5 k7 k9 p5 p6 p7 p8 p9 p0 g8 w2007134 l2007233 w2007237 l2007240 h2007241; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 l2007233 w2007237 l2007240; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
    ·
      have l2007242 := L5 (-1) (s 0 - q) (by clear * - hs2007238; omega) (by clear * - m5 hs2007238; omega)
      have l2007243 := L4 (-1) (s 0 - q - 1) (by clear * - hq1 hs2007136; omega) (by clear * - hs2007238; omega)
      rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j6 j7 j8 j9 k7 k9 p6 p7 p8 p9 p0 g6 g8 w2007134 l2007233 w2007236 w2007237 l2007242 l2007243; omega) with h2007244 | h2007244
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 l2007233 w2007237 l2007243; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007237 l2007243; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 l2007233 w2007237 l2007243; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007237 l2007243; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 l2007233 w2007237 l2007243; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 l2007233 w2007237 l2007243; omega
        have e6 : v 6 = 1 := by clear * - h2007244; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 l2007233 w2007237 l2007243; omega
        have e8 : v 8 = 2 := by clear * - j0 j5 j6 j7 j8 j9 k7 k9 p5 p6 p7 p8 p9 p0 g5 g7 g9 w2007134 l2007233 w2007236 w2007237 l2007242 l2007243 h2007244; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 l2007233 w2007237 l2007243; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 l2007233 w2007237 l2007243; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007237 l2007243; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 l2007233 w2007237 l2007243; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007237 l2007243; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 l2007233 w2007237 l2007243; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 l2007233 w2007237 l2007243; omega
        have e6 : v 6 = 2 := by clear * - h2007244; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 l2007233 w2007237 l2007243; omega
        have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k9 p6 p7 p8 p9 p0 g8 w2007134 l2007233 w2007236 w2007237 l2007242 l2007243 h2007244; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 l2007233 w2007237 l2007243; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
    ·
      have l2007245 := L6 (-1) (s 0 - q) (by clear * - hs2007238; omega) (by clear * - hs2007238; omega)
      have l2007246 := L6 (-1) (s 0 - q - 1) (by clear * - hs2007238; omega) (by clear * - hs2007238; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w2007236 w2007237 l2007245 l2007246; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007135 l2007234 w2007236 w2007237 l2007245 l2007246; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007236 w2007237 l2007245 l2007246; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007135 l2007234 w2007236 w2007237 l2007245 l2007246; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007236 w2007237 l2007245 l2007246; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007236 w2007237 l2007245 l2007246; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w2007236 w2007237 l2007245 l2007246; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007236 w2007237 l2007245 l2007246; omega
      have e8 : v 8 = 2 := by clear * - j0 j7 j8 j9 k7 k9 p7 p8 p9 p0 g7 g9 w2007236 w2007237 l2007245 l2007246; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007236 w2007237 l2007245 l2007246; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
    ·
      have l2007247 := L7 (-1) (s 0 - q) (by clear * - hs2007238; omega) (by clear * - m7 hs2007238; omega)
      have l2007248 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs2007238; omega) (by clear * - hs2007238; omega)
      have A2007249 := loc2t (s 4 + q)
      have w2007250 := Wc (s 4) (s 4 + q) (by ring)
      have w2007251 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2007252 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ s 4 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007249 (by clear * - hA m0 m1 m2 m3 hs2007136 hs2007238; omega) (by clear * - m4 m5 m6 hs2007238; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p4 p8 g1 g3 g8 w2007134 w2007135 l2007233 l2007234 w2007250 w2007251 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2007134 l2007233 w2007250 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A2007249
      rcases hs2007252 with hs2007252 | hs2007252 | hs2007252
      ·
        have l2007253 := L7 (0) (s 4 + q) (by clear * - hs2007252; omega) (by clear * - hs2007252; omega)
        have l2007254 := L7 (0) (s 4 + q - 1) (by clear * - hs2007252; omega) (by clear * - hs2007252; omega)
        have A2007255 := loc2t (s 5 + q)
        have w2007256 := Wc (s 5) (s 5 + q) (by ring)
        have w2007257 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007255 (by clear * - m4 hs2007252; omega) (by clear * - m5 m6 hs2007238; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 w2007134 w2007135 l2007233 l2007234 w2007251 l2007254 w2007256 hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2007134 l2007233 w2007236 l2007247 w2007256 hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2007134 l2007233 w2007236 l2007247 w2007256 hR; omega); (next => clear * - j0 j5 p5 p0 g0 g5 w2007134 l2007233 w2007256 hR; omega); (next => clear * - j0 j5 p5 p0 g0 g5 w2007134 l2007233 w2007256 hR; omega))
      ·
        have l2007258 := L9 (0) (s 4 + q) (by clear * - hs2007252; omega) (by clear * - hq1 hs2007136; omega)
        have l2007259 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs2007252; omega) (by clear * - hs2007252; omega)
        rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j5 j6 k5 p5 p6 p0 g6 w2007134 l2007233 w2007237 l2007248 w2007250 l2007258; omega) with h2007260 | h2007260
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007233 w2007250 l2007258; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007250 l2007258; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007233 w2007250 l2007258; omega
          have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007250 l2007258; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007233 w2007250 l2007258; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007233 w2007250 l2007258; omega
          have e6 : v 6 = 1 := by clear * - h2007260; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007233 w2007250 l2007258; omega
          have e8 : v 8 = 2 := by clear * - j0 j5 j6 j7 j8 j9 k9 p5 p6 p7 p8 p9 p0 g5 g7 g9 w2007134 l2007233 w2007236 l2007247 w2007250 l2007258 h2007260; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007233 w2007250 l2007258; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007233 w2007250 l2007258; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007250 l2007258; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007233 w2007250 l2007258; omega
          have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007250 l2007258; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007233 w2007250 l2007258; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007233 w2007250 l2007258; omega
          have e6 : v 6 = 2 := by clear * - h2007260; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007233 w2007250 l2007258; omega
          have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p4 p5 p6 p7 p8 p0 g8 w2007134 w2007135 l2007233 l2007234 w2007250 w2007251 l2007258 l2007259 h2007260; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007233 w2007250 l2007258; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
      ·
        have l2007261 := L9 (0) (s 4 + q) (by clear * - hs2007252; omega) (by clear * - hs2007252; omega)
        have l2007262 := L9 (0) (s 4 + q - 1) (by clear * - hs2007252; omega) (by clear * - hs2007252; omega)
        rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j5 j6 k5 p5 p6 p0 g6 w2007134 l2007233 w2007237 l2007248 w2007250 l2007261; omega) with h2007263 | h2007263
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007233 w2007250 l2007261; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007250 l2007261; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007233 w2007250 l2007261; omega
          have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007250 l2007261; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007233 w2007250 l2007261; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007233 w2007250 l2007261; omega
          have e6 : v 6 = 1 := by clear * - h2007263; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007233 w2007250 l2007261; omega
          have e8 : v 8 = 2 := by clear * - j0 j5 j6 j7 j8 j9 k9 p5 p6 p7 p8 p9 p0 g5 g7 g9 w2007134 l2007233 w2007236 l2007247 w2007250 l2007261 h2007263; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007233 w2007250 l2007261; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007233 w2007250 l2007261; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007250 l2007261; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007233 w2007250 l2007261; omega
          have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007134 w2007135 l2007233 l2007234 w2007250 l2007261; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007233 w2007250 l2007261; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007233 w2007250 l2007261; omega
          have e6 : v 6 = 2 := by clear * - h2007263; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007233 w2007250 l2007261; omega
          have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 j9 k5 k7 k9 p5 p6 p7 p8 p9 p0 g8 w2007134 l2007233 w2007250 l2007261 h2007263; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007233 w2007250 l2007261; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
    ·
      have l2007264 := L7 (-1) (s 0 - q) (by clear * - hs2007238; omega) (by clear * - hs2007238; omega)
      have l2007265 := L7 (-1) (s 0 - q - 1) (by clear * - hs2007238; omega) (by clear * - hs2007238; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w2007236 w2007237 l2007264 l2007265; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007135 l2007234 w2007236 w2007237 l2007264 l2007265; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007236 w2007237 l2007264 l2007265; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007135 l2007234 w2007236 w2007237 l2007264 l2007265; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007236 w2007237 l2007264 l2007265; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007236 w2007237 l2007264 l2007265; omega
      have e6 : v 6 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g7 w2007134 l2007233 w2007236 w2007237 l2007264 l2007265; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007236 w2007237 l2007264 l2007265; omega
      have e8 : v 8 = 1 := by clear * - j0 j8 j9 k9 p8 p9 p0 g8 w2007236 w2007237 l2007264 l2007265; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007236 w2007237 l2007264 l2007265; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
    ·
      have l2007266 := L9 (-1) (s 0 - q) (by clear * - hs2007238; omega) (by clear * - hq1 hq2; omega)
      have l2007267 := L8 (-1) (s 0 - q - 1) (by clear * - m8 hs2007238; omega) (by clear * - hs2007238; omega)
      rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w2007236 w2007237 l2007266 l2007267; omega) with h2007268 | h2007268
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007236 l2007266; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007135 l2007234 w2007236 l2007266; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007236 l2007266; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007135 l2007234 w2007236 l2007266; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007236 l2007266; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007236 l2007266; omega
        have e6 : v 6 = 1 := by clear * - h2007268; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007236 l2007266; omega
        have e8 : v 8 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g9 w2007134 l2007233 w2007236 w2007237 l2007266 l2007267 h2007268; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007236 l2007266; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007236 l2007266; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007135 l2007234 w2007236 l2007266; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007236 l2007266; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007135 l2007234 w2007236 l2007266; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007236 l2007266; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007236 l2007266; omega
        have e6 : v 6 = 2 := by clear * - h2007268; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007236 l2007266; omega
        have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g8 w2007236 w2007237 l2007266 l2007267 h2007268; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007236 l2007266; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
    ·
      have l2007269 := L9 (-1) (s 0 - q) (by clear * - hs2007238; omega) (by clear * - hs2007238; omega)
      have l2007270 := L9 (-1) (s 0 - q - 1) (by clear * - hs2007238; omega) (by clear * - hs2007238; omega)
      rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g8 w2007236 l2007269; omega) with h2007271 | h2007271
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007236 l2007269; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007135 l2007234 w2007236 l2007269; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007236 l2007269; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007135 l2007234 w2007236 l2007269; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007236 l2007269; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007236 l2007269; omega
        have e6 : v 6 = 1 := by clear * - h2007271; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007236 l2007269; omega
        have e8 : v 8 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g9 w2007134 l2007233 w2007236 l2007269 h2007271; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007236 l2007269; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007236 l2007269; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007135 l2007234 w2007236 l2007269; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007236 l2007269; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2007135 l2007234 w2007236 l2007269; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007236 l2007269; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007236 l2007269; omega
        have e6 : v 6 = 2 := by clear * - h2007271; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007236 l2007269; omega
        have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g8 w2007236 l2007269 h2007271; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007236 l2007269; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
  ·
    have l2007272 := L4 (0) (s 0 + q) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    have l2007273 := L4 (0) (s 0 + q - 1) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j5 j6 j7 j8 j9 k5 k7 k9 p5 p6 p7 p8 p9 p0 g6 g8 w2007134 w2007135 l2007272 l2007273; omega) with h2007274 | h2007274
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 w2007135 l2007272 l2007273; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w2007134 w2007135 l2007272 l2007273; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 w2007135 l2007272 l2007273; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w2007134 w2007135 l2007272 l2007273; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 w2007135 l2007272 l2007273; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 w2007135 l2007272 l2007273; omega
      have e6 : v 6 = 1 := by clear * - h2007274; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 w2007135 l2007272 l2007273; omega
      have e8 : v 8 = 2 := by clear * - j0 j5 j6 j7 j8 j9 k5 k7 k9 p5 p6 p7 p8 p9 p0 g5 g7 g9 w2007134 w2007135 l2007272 l2007273 h2007274; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 w2007135 l2007272 l2007273; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 w2007135 l2007272 l2007273; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w2007134 w2007135 l2007272 l2007273; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 w2007135 l2007272 l2007273; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w2007134 w2007135 l2007272 l2007273; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 w2007135 l2007272 l2007273; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 w2007135 l2007272 l2007273; omega
      have e6 : v 6 = 2 := by clear * - h2007274; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 w2007135 l2007272 l2007273; omega
      have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 j9 k5 k7 k9 p5 p6 p7 p8 p9 p0 g8 w2007134 w2007135 l2007272 l2007273 h2007274; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 w2007135 l2007272 l2007273; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
  ·
    have l2007275 := L5 (0) (s 0 + q) (by clear * - hs2007136; omega) (by clear * - m5 hs2007136; omega)
    have l2007276 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs2007136; omega) (by clear * - hs2007136; omega)
    have A2007277 := loc2u (s 0 - q)
    have w2007278 := Wc (s 0 - q) (s 0) (by ring)
    have w2007279 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2007280 : ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 7 - 1 * K) < s 0 - q ∧ s 0 - q < (s 8 - 1 * K)) ∨ s 0 - q = (s 9 - 1 * K) ∨ ((s 9 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007277 (by clear * - hq1 hs2007136; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j6 p6 g0 g6 w2007278 w2007279 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p8 g0 g8 w2007278 w2007279 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2007278 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A2007277
    rcases hs2007280 with hs2007280 | hs2007280 | hs2007280 | hs2007280 | hs2007280 | hs2007280
    ·
      have l2007281 := L5 (-1) (s 0 - q) (by clear * - hs2007280; omega) (by clear * - hs2007280; omega)
      have l2007282 := L5 (-1) (s 0 - q - 1) (by clear * - hs2007280; omega) (by clear * - hs2007280; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w2007134 w2007135 l2007275 l2007276 w2007279 l2007282; omega) with h2007283 | h2007283
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 l2007275 w2007279 l2007282; omega
        have e1 : v 1 = 1 := by clear * - h2007283; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 l2007275 w2007279 l2007282; omega
        have e3 : v 3 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 k5 p1 p2 p3 p4 p5 g2 g4 g5 w2007134 l2007275 w2007279 l2007282 h2007283; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 l2007275 w2007279 l2007282; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 l2007275 w2007279 l2007282; omega
        have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k9 p6 p7 p8 p9 p0 g6 g8 w2007134 l2007275 w2007279 l2007282; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 l2007275 w2007279 l2007282; omega
        have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k9 p6 p7 p8 p9 p0 g6 g8 w2007134 l2007275 w2007279 l2007282; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 l2007275 w2007279 l2007282; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 l2007275 w2007279 l2007282; omega
        have e1 : v 1 = 2 := by clear * - h2007283; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 l2007275 w2007279 l2007282; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g3 w2007134 w2007135 l2007275 l2007276 w2007279 l2007282 h2007283; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 l2007275 w2007279 l2007282; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 l2007275 w2007279 l2007282; omega
        have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k9 p6 p7 p8 p9 p0 g6 g8 w2007134 l2007275 w2007279 l2007282; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 l2007275 w2007279 l2007282; omega
        have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k9 p6 p7 p8 p9 p0 g6 g8 w2007134 l2007275 w2007279 l2007282; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 l2007275 w2007279 l2007282; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
    ·
      have l2007284 := L6 (-1) (s 0 - q) (by clear * - hs2007280; omega) (by clear * - hs2007280; omega)
      have l2007285 := L6 (-1) (s 0 - q - 1) (by clear * - hs2007280; omega) (by clear * - hs2007280; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w2007278 w2007279 l2007284 l2007285; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w2007278 w2007279 l2007284 l2007285; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007278 w2007279 l2007284 l2007285; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w2007278 w2007279 l2007284 l2007285; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007278 w2007279 l2007284 l2007285; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007278 w2007279 l2007284 l2007285; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 g6 w2007134 l2007275 w2007278 l2007284; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007278 w2007279 l2007284 l2007285; omega
      have e8 : v 8 = 2 := by clear * - j0 j7 j8 j9 k7 k9 p7 p8 p9 p0 g7 g9 w2007278 w2007279 l2007284 l2007285; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007278 w2007279 l2007284 l2007285; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
    ·
      have l2007286 := L7 (-1) (s 0 - q) (by clear * - hs2007280; omega) (by clear * - m7 hs2007280; omega)
      have l2007287 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs2007280; omega) (by clear * - hs2007280; omega)
      have A2007288 := loc2t (s 5 + q)
      have w2007289 := Wc (s 5) (s 5 + q) (by ring)
      have w2007290 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs2007291 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007288 (by clear * - hA m0 m1 m2 m3 m4 hs2007136 hs2007280; omega) (by clear * - hq1 hs2007136; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 j8 p8 g5 g8 w2007289 w2007290 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k7 p6 p7 p8 p9 p0 g6 g8 g9 w2007134 l2007275 w2007289 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A2007288
      rcases hs2007291 with hs2007291 | hs2007291 | hs2007291
      ·
        have l2007292 := L7 (0) (s 5 + q) (by clear * - hs2007291; omega) (by clear * - hs2007291; omega)
        have l2007293 := L7 (0) (s 5 + q - 1) (by clear * - hs2007291; omega) (by clear * - hs2007291; omega)
        have A2007294 := loc2t (s 7 + q)
        have w2007295 := Wc (s 7) (s 7 + q) (by ring)
        have w2007296 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs2007297 : s 7 + q = (s 0 + 1 * K) := by clear * - hs2007280; omega
        clear A2007294
        have l2007298 := L0 (1) (s 7 + q) (by clear * - hs2007280; omega) (by clear * - m0 hs2007280; omega)
        have l2007299 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs2007280; omega) (by clear * - hs2007280; omega)
        have A2007300 := loc2u (s 5 - q)
        have w2007301 := Wc (s 5 - q) (s 5) (by ring)
        have w2007302 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
        have hs2007303 : s 5 - q = (s 0 + 0 * K) := by clear * - hs2007136; omega
        clear A2007300
        have l2007304 := L0 (0) (s 5 - q) (by clear * - hs2007136; omega) (by clear * - m0 hs2007136; omega)
        have l2007305 := L9 (-1) (s 5 - q - 1) (by clear * - m9 hlast hs2007136; omega) (by clear * - hs2007136; omega)
        have A2007306 := loc2u (s 8 - q)
        have w2007307 := Wc (s 8 - q) (s 8) (by ring)
        have w2007308 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
        have hs2007309 : s 8 - q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 8 - q ∧ s 8 - q < (s 7 + 0 * K)) := by have hR := rU_32_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007306 (by clear * - hs2007291; omega) (by clear * - m8 m9 hlast hs2007297; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j8 p8 g5 g8 w2007290 l2007293 w2007307 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
        clear A2007306
        rcases hs2007309 with hs2007309 | hs2007309
        ·
          have l2007310 := L6 (0) (s 8 - q) (by clear * - hs2007309; omega) (by clear * - m8 m9 hlast hs2007280; omega)
          have l2007311 := L5 (0) (s 8 - q - 1) (by clear * - hs2007291; omega) (by clear * - hs2007309; omega)
          have A2007312 := loc2t (s 4 + q)
          have w2007313 := Wc (s 4) (s 4 + q) (by ring)
          have w2007314 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
          have hs2007315 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ s 4 + q = (s 7 + 0 * K) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007312 (by clear * - m0 m1 m2 m3 hs2007136; omega) (by clear * - m4 hs2007291; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j4 j5 p5 g4 g5 w2007314 hR; omega); (next => clear * - j4 j5 p5 g4 g5 w2007314 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p5 g4 g5 w2007289 l2007292 w2007314 hR; omega)
          clear A2007312
          rcases hs2007315 with hs2007315 | hs2007315
          ·
            have l2007316 := L6 (0) (s 4 + q) (by clear * - hs2007315; omega) (by clear * - hs2007315; omega)
            have l2007317 := L6 (0) (s 4 + q - 1) (by clear * - hs2007315; omega) (by clear * - hs2007315; omega)
            rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p5 p9 p0 g1 g3 g9 w2007278 l2007286 w2007290 l2007293 w2007307 l2007310 w2007313 w2007314 l2007316 l2007317; omega) with h2007318 | h2007318
            ·
              have e0 : v 0 = -1 := by clear * - j0 j9 p5 p9 p0 g0 g9 w2007278 l2007286 w2007290 l2007293 w2007307 l2007310 w2007313 l2007316; omega
              have e1 : v 1 = 1 := by clear * - h2007318; omega
              have e2 : v 2 = -1 := by clear * - j0 j9 k2 p5 p9 p0 g2 g9 w2007278 l2007286 w2007290 l2007293 w2007307 l2007310 w2007313 l2007316; omega
              have e3 : v 3 = 2 := by clear * - j0 j1 j2 j3 j4 j9 k2 k4 p1 p2 p3 p4 p5 p9 p0 g2 g4 g9 w2007134 l2007275 w2007289 w2007290 l2007292 l2007293 w2007307 l2007310 w2007313 l2007316 h2007318; omega
              have e4 : v 4 = -1 := by clear * - j4 g4 w2007313 w2007314 l2007316 l2007317; omega
              have e5 : v 5 = -1 := by clear * - j5 g5 w2007289 w2007290 l2007292 l2007293; omega
              have e6 : v 6 = 1 := by clear * - j6 p5 p6 g6 w2007289 w2007290 l2007292 l2007293 w2007313 l2007316; omega
              have e7 : v 7 = -1 := by clear * - j7 p5 p7 g7 w2007290 l2007293 w2007313 l2007316; omega
              have e8 : v 8 = 1 := by clear * - j8 p5 p8 g8 w2007290 l2007293 w2007307 l2007310 w2007313 l2007316; omega
              have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2007279 l2007287 w2007307 l2007310; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
            ·
              have e0 : v 0 = -1 := by clear * - j0 j9 p5 p9 p0 g0 g9 w2007278 l2007286 w2007290 l2007293 w2007307 l2007310 w2007313 l2007316; omega
              have e1 : v 1 = 2 := by clear * - h2007318; omega
              have e2 : v 2 = -1 := by clear * - j0 j9 k2 p5 p9 p0 g2 g9 w2007278 l2007286 w2007290 l2007293 w2007307 l2007310 w2007313 l2007316; omega
              have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p5 p9 p0 g3 g9 w2007278 l2007286 w2007290 l2007293 w2007307 l2007310 w2007313 w2007314 l2007316 l2007317 h2007318; omega
              have e4 : v 4 = -1 := by clear * - j4 g4 w2007313 w2007314 l2007316 l2007317; omega
              have e5 : v 5 = -1 := by clear * - j5 g5 w2007289 w2007290 l2007292 l2007293; omega
              have e6 : v 6 = 1 := by clear * - j6 p5 p6 g6 w2007289 w2007290 l2007292 l2007293 w2007313 l2007316; omega
              have e7 : v 7 = -1 := by clear * - j7 p5 p7 g7 w2007290 l2007293 w2007313 l2007316; omega
              have e8 : v 8 = 1 := by clear * - j8 p5 p8 g8 w2007290 l2007293 w2007307 l2007310 w2007313 l2007316; omega
              have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2007279 l2007287 w2007307 l2007310; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
          ·
            have l2007319 := L7 (0) (s 4 + q) (by clear * - hs2007315; omega) (by clear * - m4 hs2007291; omega)
            have l2007320 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs2007315; omega) (by clear * - hs2007315; omega)
            have A2007321 := loc2t (s 6 + q)
            have w2007322 := Wc (s 6) (s 6 + q) (by ring)
            have w2007323 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
            have hs2007324 : s 6 + q = (s 8 + 0 * K) := by clear * - hs2007309; omega
            clear A2007321
            have l2007325 := L8 (0) (s 6 + q) (by clear * - hs2007309; omega) (by clear * - m8 hs2007309; omega)
            have l2007326 := L7 (0) (s 6 + q - 1) (by clear * - m5 hs2007291; omega) (by clear * - hs2007309; omega)
            have A2007327 := loc2t (s 8 + q)
            have w2007328 := Wc (s 8) (s 8 + q) (by ring)
            have w2007329 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
            have hs2007330 : ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) := by have hR := rT_29_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007327 (by clear * - hA m5 hs2007136 hs2007280 hs2007309 hs2007315; omega) (by clear * - m8 m9 hlast hs2007136; omega); rcases hR with hR | hR; (next => clear * - j4 j5 p4 p5 p8 g4 g5 w2007289 l2007292 w2007329 hR; omega); (next => clear * - hR; omega)
            clear A2007327
            have l2007331 := L4 (1) (s 8 + q) (by clear * - hs2007330; omega) (by clear * - hs2007330; omega)
            have l2007332 := L4 (1) (s 8 + q - 1) (by clear * - hs2007330; omega) (by clear * - hs2007330; omega)
            rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p5 p9 p0 g1 g3 g9 w2007278 w2007279 l2007286 l2007287 w2007290 l2007293 w2007314 l2007320 w2007328 l2007331; omega) with h2007333 | h2007333
            ·
              have e0 : v 0 = -1 := by clear * - j0 j9 p5 p9 p0 g0 g9 w2007278 l2007286 w2007290 l2007293 w2007328 l2007331; omega
              have e1 : v 1 = 1 := by clear * - h2007333; omega
              have e2 : v 2 = -1 := by clear * - j0 j9 k2 p5 p9 p0 g2 g9 w2007278 l2007286 w2007290 l2007293 w2007328 l2007331; omega
              have e3 : v 3 = 2 := by clear * - j0 j1 j2 j3 j4 j9 k2 k4 p1 p2 p3 p4 p5 p9 p0 g2 g4 g9 w2007134 l2007275 w2007289 w2007290 l2007292 l2007293 w2007328 l2007331 h2007333; omega
              have e4 : v 4 = -1 := by clear * - j0 j9 k4 p5 p9 p0 g4 g9 w2007278 l2007286 w2007290 l2007293 w2007328 l2007331; omega
              have e5 : v 5 = -1 := by clear * - j5 g5 w2007289 w2007290 l2007292 l2007293; omega
              have e6 : v 6 = 1 := by clear * - j6 j9 p5 p6 p9 p0 g6 g9 w2007279 l2007287 w2007289 w2007290 l2007292 l2007293 w2007328 l2007331; omega
              have e7 : v 7 = -1 := by clear * - j0 j9 k7 p5 p9 p0 g7 g9 w2007278 l2007286 w2007290 l2007293 w2007328 l2007331; omega
              have e8 : v 8 = 1 := by clear * - j8 p5 p8 g8 w2007290 l2007293 w2007328 l2007331; omega
              have e9 : v 9 = -1 := by clear * - j0 j9 k9 p5 p9 p0 g9 w2007278 l2007286 w2007290 l2007293 w2007328 l2007331; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
            ·
              have e0 : v 0 = -1 := by clear * - j0 j9 p5 p9 p0 g0 g9 w2007278 l2007286 w2007290 l2007293 w2007328 l2007331; omega
              have e1 : v 1 = 2 := by clear * - h2007333; omega
              have e2 : v 2 = -1 := by clear * - j0 j9 k2 p5 p9 p0 g2 g9 w2007278 l2007286 w2007290 l2007293 w2007328 l2007331; omega
              have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p5 p9 p0 g3 g9 w2007278 w2007279 l2007286 l2007287 w2007290 l2007293 w2007314 l2007320 w2007328 l2007331 h2007333; omega
              have e4 : v 4 = -1 := by clear * - j0 j9 k4 p5 p9 p0 g4 g9 w2007278 l2007286 w2007290 l2007293 w2007328 l2007331; omega
              have e5 : v 5 = -1 := by clear * - j5 g5 w2007289 w2007290 l2007292 l2007293; omega
              have e6 : v 6 = 1 := by clear * - j6 j9 p5 p6 p9 p0 g6 g9 w2007279 l2007287 w2007289 w2007290 l2007292 l2007293 w2007328 l2007331; omega
              have e7 : v 7 = -1 := by clear * - j0 j9 k7 p5 p9 p0 g7 g9 w2007278 l2007286 w2007290 l2007293 w2007328 l2007331; omega
              have e8 : v 8 = 1 := by clear * - j8 p5 p8 g8 w2007290 l2007293 w2007328 l2007331; omega
              have e9 : v 9 = -1 := by clear * - j0 j9 k9 p5 p9 p0 g9 w2007278 l2007286 w2007290 l2007293 w2007328 l2007331; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
        ·
          have l2007334 := L6 (0) (s 8 - q) (by clear * - hs2007309; omega) (by clear * - hs2007309; omega)
          have l2007335 := L6 (0) (s 8 - q - 1) (by clear * - hs2007309; omega) (by clear * - hs2007309; omega)
          rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j9 k2 k4 p1 p2 p3 p4 p5 p8 p9 p0 g1 g3 g9 w2007278 l2007286 w2007290 l2007293 w2007307 w2007308 l2007334 l2007335; omega) with h2007336 | h2007336
          ·
            have e0 : v 0 = -1 := by clear * - j0 j9 p8 p9 p0 g0 g9 w2007278 l2007286 w2007307 w2007308 l2007334 l2007335; omega
            have e1 : v 1 = 1 := by clear * - h2007336; omega
            have e2 : v 2 = -1 := by clear * - j0 j9 k2 p8 p9 p0 g2 g9 w2007278 l2007286 w2007307 w2007308 l2007334 l2007335; omega
            have e3 : v 3 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j9 k2 k4 p1 p2 p3 p4 p5 p8 p9 p0 g2 g4 g5 g9 w2007134 l2007275 w2007289 w2007290 l2007292 l2007293 w2007307 w2007308 l2007334 l2007335 h2007336; omega
            have e4 : v 4 = -1 := by clear * - j0 j9 k4 p8 p9 p0 g4 g9 w2007278 l2007286 w2007307 w2007308 l2007334 l2007335; omega
            have e5 : v 5 = -1 := by clear * - j5 g5 w2007289 w2007290 l2007292 l2007293; omega
            have e6 : v 6 = 1 := by clear * - j6 p6 p8 g6 w2007289 l2007292 w2007308 l2007335; omega
            have e7 : v 7 = -1 := by clear * - j7 p7 p8 g7 w2007308 l2007335; omega
            have e8 : v 8 = 1 := by clear * - j8 g8 w2007307 w2007308 l2007334 l2007335; omega
            have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2007279 l2007287 w2007307 l2007334; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
          ·
            have e0 : v 0 = -1 := by clear * - j0 j9 p8 p9 p0 g0 g9 w2007278 l2007286 w2007307 w2007308 l2007334 l2007335; omega
            have e1 : v 1 = 2 := by clear * - h2007336; omega
            have e2 : v 2 = -1 := by clear * - j0 j9 k2 p8 p9 p0 g2 g9 w2007278 l2007286 w2007307 w2007308 l2007334 l2007335; omega
            have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j9 k2 k4 p1 p2 p3 p4 p5 p8 p9 p0 g3 g9 w2007278 l2007286 w2007290 l2007293 w2007307 w2007308 l2007334 l2007335 h2007336; omega
            have e4 : v 4 = -1 := by clear * - j0 j9 k4 p8 p9 p0 g4 g9 w2007278 l2007286 w2007307 w2007308 l2007334 l2007335; omega
            have e5 : v 5 = -1 := by clear * - j5 g5 w2007289 w2007290 l2007292 l2007293; omega
            have e6 : v 6 = 1 := by clear * - j6 p6 p8 g6 w2007289 l2007292 w2007308 l2007335; omega
            have e7 : v 7 = -1 := by clear * - j7 p7 p8 g7 w2007308 l2007335; omega
            have e8 : v 8 = 1 := by clear * - j8 g8 w2007307 w2007308 l2007334 l2007335; omega
            have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2007279 l2007287 w2007307 l2007334; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
      ·
        have l2007337 := L9 (0) (s 5 + q) (by clear * - hs2007291; omega) (by clear * - m5 m6 hs2007280; omega)
        have l2007338 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs2007291; omega) (by clear * - hs2007291; omega)
        rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p0 g1 g3 w2007134 w2007135 l2007275 l2007276 w2007289 l2007337; omega) with h2007339 | h2007339
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007275 w2007289 l2007337; omega
          have e1 : v 1 = 1 := by clear * - h2007339; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007275 w2007289 l2007337; omega
          have e3 : v 3 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 k5 p1 p2 p3 p4 p5 p0 g2 g4 g5 w2007134 l2007275 w2007289 l2007337 h2007339; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007275 w2007289 l2007337; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007275 w2007289 l2007337; omega
          have e6 : v 6 = 1 := by clear * - j6 p6 p0 g6 w2007279 l2007287 w2007289 l2007337; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007275 w2007289 l2007337; omega
          have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k7 p5 p6 p7 p8 p0 g6 g8 w2007134 w2007135 l2007275 l2007276 w2007289 w2007290 l2007337 l2007338; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007275 w2007289 l2007337; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007275 w2007289 l2007337; omega
          have e1 : v 1 = 2 := by clear * - h2007339; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007275 w2007289 l2007337; omega
          have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p0 g3 w2007134 w2007135 l2007275 l2007276 w2007289 l2007337 h2007339; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007275 w2007289 l2007337; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007275 w2007289 l2007337; omega
          have e6 : v 6 = 1 := by clear * - j6 p6 p0 g6 w2007279 l2007287 w2007289 l2007337; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007275 w2007289 l2007337; omega
          have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k7 p5 p6 p7 p8 p0 g6 g8 w2007134 w2007135 l2007275 l2007276 w2007289 w2007290 l2007337 l2007338; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007275 w2007289 l2007337; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
      ·
        have l2007340 := L9 (0) (s 5 + q) (by clear * - hs2007291; omega) (by clear * - hs2007291; omega)
        have l2007341 := L9 (0) (s 5 + q - 1) (by clear * - hs2007291; omega) (by clear * - hs2007291; omega)
        rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p0 g1 g3 w2007134 w2007135 l2007275 l2007276 w2007289 l2007340; omega) with h2007342 | h2007342
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007275 w2007289 l2007340; omega
          have e1 : v 1 = 1 := by clear * - h2007342; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007275 w2007289 l2007340; omega
          have e3 : v 3 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 k5 p1 p2 p3 p4 p5 p0 g2 g4 g5 w2007134 l2007275 w2007289 l2007340 h2007342; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007275 w2007289 l2007340; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007275 w2007289 l2007340; omega
          have e6 : v 6 = 1 := by clear * - j6 p6 p0 g6 w2007279 l2007287 w2007289 l2007340; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007275 w2007289 l2007340; omega
          have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k9 p6 p7 p8 p9 p0 g6 g8 w2007134 l2007275 w2007289 l2007340; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007275 w2007289 l2007340; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007275 w2007289 l2007340; omega
          have e1 : v 1 = 2 := by clear * - h2007342; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007275 w2007289 l2007340; omega
          have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p0 g3 w2007134 w2007135 l2007275 l2007276 w2007289 l2007340 h2007342; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007275 w2007289 l2007340; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007275 w2007289 l2007340; omega
          have e6 : v 6 = 1 := by clear * - j6 p6 p0 g6 w2007279 l2007287 w2007289 l2007340; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007275 w2007289 l2007340; omega
          have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k9 p6 p7 p8 p9 p0 g6 g8 w2007134 l2007275 w2007289 l2007340; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007275 w2007289 l2007340; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
    ·
      have l2007343 := L7 (-1) (s 0 - q) (by clear * - hs2007280; omega) (by clear * - hs2007280; omega)
      have l2007344 := L7 (-1) (s 0 - q - 1) (by clear * - hs2007280; omega) (by clear * - hs2007280; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w2007135 l2007276 w2007278 w2007279 l2007343 l2007344; omega) with h2007345 | h2007345
      ·
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w2007135 l2007276 w2007278 w2007279 l2007343 l2007344; omega) with h2007346 | h2007346
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w2007278 w2007279 l2007343 l2007344; omega
          have e1 : v 1 = 1 := by clear * - h2007345; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007278 w2007279 l2007343 l2007344; omega
          have e3 : v 3 = 1 := by clear * - h2007346; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007278 w2007279 l2007343 l2007344; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007278 w2007279 l2007343 l2007344; omega
          have e6 : v 6 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k7 p1 p2 p3 p4 p5 p6 p7 g2 g4 g5 g7 w2007134 l2007275 w2007278 w2007279 l2007343 l2007344 h2007345 h2007346; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007278 w2007279 l2007343 l2007344; omega
          have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j8 j9 k9 p1 p2 p3 p4 p8 p9 p0 g2 g4 g8 w2007135 l2007276 w2007279 l2007344 h2007345 h2007346; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007278 w2007279 l2007343 l2007344; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w2007278 w2007279 l2007343 l2007344; omega
          have e1 : v 1 = 1 := by clear * - h2007345; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007278 w2007279 l2007343 l2007344; omega
          have e3 : v 3 = 2 := by clear * - h2007346; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007278 w2007279 l2007343 l2007344; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007278 w2007279 l2007343 l2007344; omega
          have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 g1 g6 w2007278 w2007279 l2007343 l2007344 h2007346; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007278 w2007279 l2007343 l2007344; omega
          have e8 : v 8 = 1 := by clear * - j0 j8 j9 k9 p8 p9 p0 g8 w2007278 w2007279 l2007343 l2007344; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007278 w2007279 l2007343 l2007344; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w2007278 w2007279 l2007343 l2007344; omega
        have e1 : v 1 = 2 := by clear * - h2007345; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007278 w2007279 l2007343 l2007344; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g3 w2007135 l2007276 w2007278 w2007279 l2007343 l2007344 h2007345; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007278 w2007279 l2007343 l2007344; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007278 w2007279 l2007343 l2007344; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 g3 g6 w2007278 w2007279 l2007343 l2007344 h2007345; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007278 w2007279 l2007343 l2007344; omega
        have e8 : v 8 = 1 := by clear * - j0 j8 j9 k9 p8 p9 p0 g8 w2007278 w2007279 l2007343 l2007344; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007278 w2007279 l2007343 l2007344; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
    ·
      have l2007347 := L9 (-1) (s 0 - q) (by clear * - hs2007280; omega) (by clear * - hq1 hq2; omega)
      have l2007348 := L8 (-1) (s 0 - q - 1) (by clear * - m8 hs2007280; omega) (by clear * - hs2007280; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p0 g1 g3 w2007135 l2007276 w2007278 l2007347; omega) with h2007349 | h2007349
      ·
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p0 g1 g3 w2007135 l2007276 w2007278 l2007347; omega) with h2007350 | h2007350
        ·
          rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j1 j2 j3 j4 j6 j7 j8 k7 p1 p2 p3 p4 p6 p7 p8 g2 g4 g6 g8 w2007134 w2007135 l2007275 l2007276 w2007279 l2007348 h2007349 h2007350; omega) with h2007351 | h2007351
          ·
            have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007278 l2007347; omega
            have e1 : v 1 = 1 := by clear * - h2007349; omega
            have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007278 l2007347; omega
            have e3 : v 3 = 1 := by clear * - h2007350; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007278 l2007347; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007278 l2007347; omega
            have e6 : v 6 = 1 := by clear * - h2007351; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007278 l2007347; omega
            have e8 : v 8 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g5 g7 g9 w2007134 w2007135 l2007275 l2007276 h2007349 h2007350 h2007351; omega
            have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007278 l2007347; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
          ·
            have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007278 l2007347; omega
            have e1 : v 1 = 1 := by clear * - h2007349; omega
            have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007278 l2007347; omega
            have e3 : v 3 = 1 := by clear * - h2007350; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007278 l2007347; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007278 l2007347; omega
            have e6 : v 6 = 2 := by clear * - h2007351; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007278 l2007347; omega
            have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j6 j7 j8 k7 p1 p2 p3 p4 p6 p7 p8 g2 g4 g8 w2007134 w2007135 l2007275 l2007276 w2007279 l2007348 h2007349 h2007350 h2007351; omega
            have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007278 l2007347; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007278 l2007347; omega
          have e1 : v 1 = 1 := by clear * - h2007349; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007278 l2007347; omega
          have e3 : v 3 = 2 := by clear * - h2007350; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007278 l2007347; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007278 l2007347; omega
          have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g6 g8 w2007278 w2007279 l2007347 l2007348 h2007350; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007278 l2007347; omega
          have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g6 g8 w2007278 w2007279 l2007347 l2007348 h2007350; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007278 l2007347; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007278 l2007347; omega
        have e1 : v 1 = 2 := by clear * - h2007349; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007278 l2007347; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p0 g3 w2007135 l2007276 w2007278 l2007347 h2007349; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007278 l2007347; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007278 l2007347; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g6 g8 w2007278 w2007279 l2007347 l2007348 h2007349; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007278 l2007347; omega
        have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g6 g8 w2007278 w2007279 l2007347 l2007348 h2007349; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007278 l2007347; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
    ·
      have l2007352 := L9 (-1) (s 0 - q) (by clear * - hs2007280; omega) (by clear * - hs2007280; omega)
      have l2007353 := L9 (-1) (s 0 - q - 1) (by clear * - hs2007280; omega) (by clear * - hs2007280; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p0 g1 g3 w2007135 l2007276 w2007278 l2007352; omega) with h2007354 | h2007354
      ·
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p0 g1 g3 w2007135 l2007276 w2007278 l2007352; omega) with h2007355 | h2007355
        ·
          rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j1 j2 j3 j4 j6 j7 j8 j9 k7 k9 p1 p2 p3 p4 p6 p7 p8 p9 p0 g2 g4 g6 g8 w2007134 w2007135 l2007275 l2007276 h2007354 h2007355; omega) with h2007356 | h2007356
          ·
            have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007278 l2007352; omega
            have e1 : v 1 = 1 := by clear * - h2007354; omega
            have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007278 l2007352; omega
            have e3 : v 3 = 1 := by clear * - h2007355; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007278 l2007352; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007278 l2007352; omega
            have e6 : v 6 = 1 := by clear * - h2007356; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007278 l2007352; omega
            have e8 : v 8 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g5 g7 g9 w2007135 l2007276 h2007354 h2007355 h2007356; omega
            have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007278 l2007352; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
          ·
            have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007278 l2007352; omega
            have e1 : v 1 = 1 := by clear * - h2007354; omega
            have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007278 l2007352; omega
            have e3 : v 3 = 1 := by clear * - h2007355; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007278 l2007352; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007278 l2007352; omega
            have e6 : v 6 = 2 := by clear * - h2007356; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007278 l2007352; omega
            have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g8 w2007135 l2007276 h2007354 h2007355 h2007356; omega
            have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007278 l2007352; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007278 l2007352; omega
          have e1 : v 1 = 1 := by clear * - h2007354; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007278 l2007352; omega
          have e3 : v 3 = 2 := by clear * - h2007355; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007278 l2007352; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007278 l2007352; omega
          have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g8 w2007278 l2007352 h2007355; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007278 l2007352; omega
          have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g8 w2007278 l2007352 h2007355; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007278 l2007352; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007278 l2007352; omega
        have e1 : v 1 = 2 := by clear * - h2007354; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007278 l2007352; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p0 g3 w2007135 l2007276 w2007278 l2007352 h2007354; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007278 l2007352; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007278 l2007352; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 w2007278 l2007352 h2007354; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007278 l2007352; omega
        have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 w2007278 l2007352 h2007354; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007278 l2007352; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
  ·
    have l2007357 := L5 (0) (s 0 + q) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    have l2007358 := L5 (0) (s 0 + q - 1) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 k2 k4 k5 p1 p2 p3 p4 p5 g1 g3 w2007134 w2007135 l2007357 l2007358; omega) with h2007359 | h2007359
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 w2007135 l2007357 l2007358; omega
      have e1 : v 1 = 1 := by clear * - h2007359; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 w2007135 l2007357 l2007358; omega
      have e3 : v 3 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 k5 p1 p2 p3 p4 p5 g2 g4 g5 w2007134 w2007135 l2007357 l2007358 h2007359; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 w2007135 l2007357 l2007358; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 w2007135 l2007357 l2007358; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k9 p6 p7 p8 p9 p0 g6 g8 w2007134 w2007135 l2007357 l2007358; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 w2007135 l2007357 l2007358; omega
      have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k9 p6 p7 p8 p9 p0 g6 g8 w2007134 w2007135 l2007357 l2007358; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 w2007135 l2007357 l2007358; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 w2007135 l2007357 l2007358; omega
      have e1 : v 1 = 2 := by clear * - h2007359; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 w2007135 l2007357 l2007358; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 k5 p1 p2 p3 p4 p5 g3 w2007134 w2007135 l2007357 l2007358 h2007359; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 w2007135 l2007357 l2007358; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 w2007135 l2007357 l2007358; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k9 p6 p7 p8 p9 p0 g6 g8 w2007134 w2007135 l2007357 l2007358; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 w2007135 l2007357 l2007358; omega
      have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k9 p6 p7 p8 p9 p0 g6 g8 w2007134 w2007135 l2007357 l2007358; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 w2007135 l2007357 l2007358; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
  ·
    have l2007360 := L6 (0) (s 0 + q) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    have l2007361 := L6 (0) (s 0 + q - 1) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 w2007135 l2007360 l2007361; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w2007134 w2007135 l2007360 l2007361; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 w2007135 l2007360 l2007361; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w2007134 w2007135 l2007360 l2007361; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 w2007135 l2007360 l2007361; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 w2007135 l2007360 l2007361; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w2007134 w2007135 l2007360 l2007361; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 w2007135 l2007360 l2007361; omega
    have e8 : v 8 = 2 := by clear * - j0 j7 j8 j9 k7 k9 p7 p8 p9 p0 g7 g9 w2007134 w2007135 l2007360 l2007361; omega
    have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 w2007135 l2007360 l2007361; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
  ·
    have l2007362 := L7 (0) (s 0 + q) (by clear * - hs2007136; omega) (by clear * - m7 hs2007136; omega)
    have l2007363 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs2007136; omega) (by clear * - hs2007136; omega)
    have A2007364 := loc2t (s 7 + q)
    have w2007365 := Wc (s 7) (s 7 + q) (by ring)
    have w2007366 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2007367 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) ∨ s 7 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007364 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2007136; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w2007365 hR; omega); (next => clear * - j8 p8 g8 w2007365 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A2007364
    rcases hs2007367 with hs2007367 | hs2007367 | hs2007367
    ·
      have l2007368 := L7 (0) (s 7 + q) (by clear * - hs2007367; omega) (by clear * - hs2007367; omega)
      have l2007369 := L7 (0) (s 7 + q - 1) (by clear * - hs2007367; omega) (by clear * - hs2007367; omega)
      have A2007370 := loc2t (s 1 + q)
      have w2007371 := Wc (s 1) (s 1 + q) (by ring)
      have w2007372 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2007373 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 hs2007136 hs2007367; omega
      clear A2007370
      have l2007374 := L7 (0) (s 1 + q) (by clear * - hs2007373; omega) (by clear * - hs2007373; omega)
      have l2007375 := L7 (0) (s 1 + q - 1) (by clear * - hs2007373; omega) (by clear * - hs2007373; omega)
      have A2007376 := loc2t (s 2 + q)
      have w2007377 := Wc (s 2) (s 2 + q) (by ring)
      have w2007378 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2007379 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 hs2007367 hs2007373; omega
      clear A2007376
      have l2007380 := L7 (0) (s 2 + q) (by clear * - hs2007379; omega) (by clear * - hs2007379; omega)
      have l2007381 := L7 (0) (s 2 + q - 1) (by clear * - hs2007379; omega) (by clear * - hs2007379; omega)
      have A2007382 := loc2t (s 3 + q)
      have w2007383 := Wc (s 3) (s 3 + q) (by ring)
      have w2007384 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2007385 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 hs2007367 hs2007373; omega
      clear A2007382
      have l2007386 := L7 (0) (s 3 + q) (by clear * - hs2007385; omega) (by clear * - hs2007385; omega)
      have l2007387 := L7 (0) (s 3 + q - 1) (by clear * - hs2007385; omega) (by clear * - hs2007385; omega)
      have A2007388 := loc2t (s 4 + q)
      have w2007389 := Wc (s 4) (s 4 + q) (by ring)
      have w2007390 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2007391 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 hs2007367 hs2007373; omega
      clear A2007388
      have l2007392 := L7 (0) (s 4 + q) (by clear * - hs2007391; omega) (by clear * - hs2007391; omega)
      have l2007393 := L7 (0) (s 4 + q - 1) (by clear * - hs2007391; omega) (by clear * - hs2007391; omega)
      have A2007394 := loc2t (s 5 + q)
      have w2007395 := Wc (s 5) (s 5 + q) (by ring)
      have w2007396 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007394 (by clear * - m1 m2 m3 m4 hs2007373; omega) (by clear * - m5 m6 hs2007367; omega); clear * - j4 j5 p4 p5 g4 g5 w2007383 l2007386 w2007395 hR; omega)
    ·
      have l2007397 := L9 (0) (s 7 + q) (by clear * - hs2007367; omega) (by clear * - hq1 hs2007136; omega)
      have l2007398 := L8 (0) (s 7 + q - 1) (by clear * - m8 hs2007367; omega) (by clear * - hs2007367; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 p0 g1 g3 g6 w2007134 w2007135 l2007362 l2007363 w2007365 l2007397; omega) with h2007399 | h2007399
      ·
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 p0 g1 g3 g6 w2007134 w2007135 l2007362 l2007363 w2007365 l2007397; omega) with h2007400 | h2007400
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007362 w2007365 l2007397; omega
          have e1 : v 1 = 1 := by clear * - h2007399; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007362 w2007365 l2007397; omega
          have e3 : v 3 = 1 := by clear * - h2007400; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007362 w2007365 l2007397; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007362 w2007365 l2007397; omega
          have e6 : v 6 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g4 g5 g7 w2007134 l2007362 w2007365 l2007397 h2007399 h2007400; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007362 w2007365 l2007397; omega
          have e8 : v 8 = 1 := by clear * - j8 p7 p8 p0 g8 w2007135 l2007363 w2007365 w2007366 l2007397 l2007398; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007362 w2007365 l2007397; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007362 w2007365 l2007397; omega
          have e1 : v 1 = 1 := by clear * - h2007399; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007362 w2007365 l2007397; omega
          have e3 : v 3 = 2 := by clear * - h2007400; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007362 w2007365 l2007397; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007362 w2007365 l2007397; omega
          have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 p0 g1 g6 w2007134 w2007135 l2007362 l2007363 w2007365 l2007397 h2007400; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007362 w2007365 l2007397; omega
          have e8 : v 8 = 1 := by clear * - j8 p7 p8 p0 g8 w2007135 l2007363 w2007365 w2007366 l2007397 l2007398; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007362 w2007365 l2007397; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007362 w2007365 l2007397; omega
        have e1 : v 1 = 2 := by clear * - h2007399; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007362 w2007365 l2007397; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 p0 g3 g6 w2007134 w2007135 l2007362 l2007363 w2007365 l2007397 h2007399; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007362 w2007365 l2007397; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007362 w2007365 l2007397; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 p0 g3 g6 w2007134 w2007135 l2007362 l2007363 w2007365 l2007397 h2007399; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007362 w2007365 l2007397; omega
        have e8 : v 8 = 1 := by clear * - j8 p7 p8 p0 g8 w2007135 l2007363 w2007365 w2007366 l2007397 l2007398; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007362 w2007365 l2007397; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
    ·
      have l2007401 := L9 (0) (s 7 + q) (by clear * - hs2007367; omega) (by clear * - hs2007367; omega)
      have l2007402 := L9 (0) (s 7 + q - 1) (by clear * - hs2007367; omega) (by clear * - hs2007367; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 p0 g1 g3 g6 w2007134 w2007135 l2007362 l2007363 w2007365 l2007401; omega) with h2007403 | h2007403
      ·
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 p0 g1 g3 g6 w2007134 w2007135 l2007362 l2007363 w2007365 l2007401; omega) with h2007404 | h2007404
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007362 w2007365 l2007401; omega
          have e1 : v 1 = 1 := by clear * - h2007403; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007362 w2007365 l2007401; omega
          have e3 : v 3 = 1 := by clear * - h2007404; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007362 w2007365 l2007401; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007362 w2007365 l2007401; omega
          have e6 : v 6 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g4 g5 g7 w2007134 l2007362 w2007365 l2007401 h2007403 h2007404; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007362 w2007365 l2007401; omega
          have e8 : v 8 = 1 := by clear * - j0 j8 j9 k9 p8 p9 p0 g8 w2007134 l2007362 w2007365 l2007401; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007362 w2007365 l2007401; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007362 w2007365 l2007401; omega
          have e1 : v 1 = 1 := by clear * - h2007403; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007362 w2007365 l2007401; omega
          have e3 : v 3 = 2 := by clear * - h2007404; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007362 w2007365 l2007401; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007362 w2007365 l2007401; omega
          have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 p0 g1 g6 w2007134 w2007135 l2007362 l2007363 w2007365 l2007401 h2007404; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007362 w2007365 l2007401; omega
          have e8 : v 8 = 1 := by clear * - j0 j8 j9 k9 p8 p9 p0 g8 w2007134 l2007362 w2007365 l2007401; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007362 w2007365 l2007401; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007362 w2007365 l2007401; omega
        have e1 : v 1 = 2 := by clear * - h2007403; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007362 w2007365 l2007401; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 p0 g3 g6 w2007134 w2007135 l2007362 l2007363 w2007365 l2007401 h2007403; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007362 w2007365 l2007401; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007362 w2007365 l2007401; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 p0 g3 g6 w2007134 w2007135 l2007362 l2007363 w2007365 l2007401 h2007403; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007362 w2007365 l2007401; omega
        have e8 : v 8 = 1 := by clear * - j0 j8 j9 k9 p8 p9 p0 g8 w2007134 l2007362 w2007365 l2007401; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007362 w2007365 l2007401; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
  ·
    have l2007405 := L7 (0) (s 0 + q) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    have l2007406 := L7 (0) (s 0 + q - 1) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g6 w2007134 w2007135 l2007405 l2007406; omega) with h2007407 | h2007407
    ·
      rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g6 w2007134 w2007135 l2007405 l2007406; omega) with h2007408 | h2007408
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 w2007135 l2007405 l2007406; omega
        have e1 : v 1 = 1 := by clear * - h2007407; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 w2007135 l2007405 l2007406; omega
        have e3 : v 3 = 1 := by clear * - h2007408; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 w2007135 l2007405 l2007406; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 w2007135 l2007405 l2007406; omega
        have e6 : v 6 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 g2 g4 g5 g7 w2007134 w2007135 l2007405 l2007406 h2007407 h2007408; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 w2007135 l2007405 l2007406; omega
        have e8 : v 8 = 1 := by clear * - j0 j8 j9 k9 p8 p9 p0 g8 w2007134 w2007135 l2007405 l2007406; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 w2007135 l2007405 l2007406; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 w2007135 l2007405 l2007406; omega
        have e1 : v 1 = 1 := by clear * - h2007407; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 w2007135 l2007405 l2007406; omega
        have e3 : v 3 = 2 := by clear * - h2007408; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 w2007135 l2007405 l2007406; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 w2007135 l2007405 l2007406; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 g1 g6 w2007134 w2007135 l2007405 l2007406 h2007408; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 w2007135 l2007405 l2007406; omega
        have e8 : v 8 = 1 := by clear * - j0 j8 j9 k9 p8 p9 p0 g8 w2007134 w2007135 l2007405 l2007406; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 w2007135 l2007405 l2007406; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w2007134 w2007135 l2007405 l2007406; omega
      have e1 : v 1 = 2 := by clear * - h2007407; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007134 w2007135 l2007405 l2007406; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 g3 g6 w2007134 w2007135 l2007405 l2007406 h2007407; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007134 w2007135 l2007405 l2007406; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2007134 w2007135 l2007405 l2007406; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 g3 g6 w2007134 w2007135 l2007405 l2007406 h2007407; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007134 w2007135 l2007405 l2007406; omega
      have e8 : v 8 = 1 := by clear * - j0 j8 j9 k9 p8 p9 p0 g8 w2007134 w2007135 l2007405 l2007406; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007134 w2007135 l2007405 l2007406; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
  ·
    have l2007409 := L9 (0) (s 0 + q) (by clear * - hs2007136; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega)
    have l2007410 := L8 (0) (s 0 + q - 1) (by clear * - m8 hs2007136; omega) (by clear * - hs2007136; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w2007134 w2007135 l2007409 l2007410; omega) with h2007411 | h2007411
    ·
      rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w2007134 w2007135 l2007409 l2007410; omega) with h2007412 | h2007412
      ·
        rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w2007134 w2007135 l2007409 l2007410; omega) with h2007413 | h2007413
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007409; omega
          have e1 : v 1 = 1 := by clear * - h2007411; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007409; omega
          have e3 : v 3 = 1 := by clear * - h2007412; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007409; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007409; omega
          have e6 : v 6 = 1 := by clear * - h2007413; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007409; omega
          have e8 : v 8 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g5 g7 g9 w2007134 w2007135 l2007409 l2007410 h2007411 h2007412 h2007413; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007409; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007409; omega
          have e1 : v 1 = 1 := by clear * - h2007411; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007409; omega
          have e3 : v 3 = 1 := by clear * - h2007412; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007409; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007409; omega
          have e6 : v 6 = 2 := by clear * - h2007413; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007409; omega
          have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g8 w2007134 w2007135 l2007409 l2007410 h2007413; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007409; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007409; omega
        have e1 : v 1 = 1 := by clear * - h2007411; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007409; omega
        have e3 : v 3 = 2 := by clear * - h2007412; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007409; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007409; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g6 g8 w2007134 w2007135 l2007409 l2007410 h2007412; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007409; omega
        have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g6 g8 w2007134 w2007135 l2007409 l2007410 h2007412; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007409; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
    ·
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007409; omega
      have e1 : v 1 = 2 := by clear * - h2007411; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007409; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g6 g8 w2007134 w2007135 l2007409 l2007410 h2007411; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007409; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007409; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g6 g8 w2007134 w2007135 l2007409 l2007410 h2007411; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007409; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g6 g8 w2007134 w2007135 l2007409 l2007410 h2007411; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007409; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89
  ·
    have l2007414 := L9 (0) (s 0 + q) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    have l2007415 := L9 (0) (s 0 + q - 1) (by clear * - hs2007136; omega) (by clear * - hs2007136; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g8 w2007134 l2007414; omega) with h2007416 | h2007416
    ·
      rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g8 w2007134 l2007414; omega) with h2007417 | h2007417
      ·
        rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g8 w2007134 l2007414; omega) with h2007418 | h2007418
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007414; omega
          have e1 : v 1 = 1 := by clear * - h2007416; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007414; omega
          have e3 : v 3 = 1 := by clear * - h2007417; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007414; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007414; omega
          have e6 : v 6 = 1 := by clear * - h2007418; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007414; omega
          have e8 : v 8 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g5 g7 g9 w2007134 l2007414 h2007416 h2007417 h2007418; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007414; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T67
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007414; omega
          have e1 : v 1 = 1 := by clear * - h2007416; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007414; omega
          have e3 : v 3 = 1 := by clear * - h2007417; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007414; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007414; omega
          have e6 : v 6 = 2 := by clear * - h2007418; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007414; omega
          have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g8 w2007134 l2007414 h2007418; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007414; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T70
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007414; omega
        have e1 : v 1 = 1 := by clear * - h2007416; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007414; omega
        have e3 : v 3 = 2 := by clear * - h2007417; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007414; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007414; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g8 w2007134 l2007414 h2007417; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007414; omega
        have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g8 w2007134 l2007414 h2007417; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007414; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T76
    ·
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2007134 l2007414; omega
      have e1 : v 1 = 2 := by clear * - h2007416; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2007134 l2007414; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 w2007134 l2007414 h2007416; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2007134 l2007414; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2007134 l2007414; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 w2007134 l2007414 h2007416; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2007134 l2007414; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 w2007134 l2007414 h2007416; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p0 g9 w2007134 l2007414; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T89

end J10CycleWords
