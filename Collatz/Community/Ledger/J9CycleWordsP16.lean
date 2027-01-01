import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 16

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-+-++-+, -+-+-+++-, -+-+-++++, -+-++----, -+-++---+, -+-++--+- of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub9821 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs9740 : s 0 + q = (s 2 + 0 * K))
    (hs9747 : s 2 - q = (s 0 + 0 * K))
    (hs9754 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w9738 := Wc (s 0) (s 0 + q) (by ring)
  have w9739 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l9741 := L2 (0) (s 0 + q) (by clear * - hs9740; omega) (by clear * - m2 hs9740; omega)
  have l9742 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs9740; omega) (by clear * - hs9740; omega)
  have w9745 := Wc (s 2 - q) (s 2) (by ring)
  have w9746 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l9748 := L0 (0) (s 2 - q) (by clear * - hs9740; omega) (by clear * - m0 hs9740; omega)
  have l9749 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs9740; omega) (by clear * - hs9740; omega)
  have w9752 := Wc (s 8) (s 8 + q) (by ring)
  have w9753 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l9819 := L1 (1) (s 8 + q) (by clear * - hs9754; omega) (by clear * - hs9754; omega)
  have l9820 := L1 (1) (s 8 + q - 1) (by clear * - hs9754; omega) (by clear * - hs9754; omega)
  have A9822 := loc2u (s 0 - q)
  have w9823 := Wc (s 0 - q) (s 0) (by ring)
  have w9824 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs9825 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 7 - 1 * K) := by clear * - hq1 hA m2 m3 m4 m5 m6 j1 j5 j7 j8 p1 p5 p7 p8 p0 g1 g5 g7 g8 w9738 hs9740 l9741 w9753 l9820 w9823 w9824 A9822; rcases A9822 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A9822
  rcases hs9825 with hs9825 | hs9825
  ·
    have l9826 := L4 (-1) (s 0 - q) (by clear * - hs9825; omega) (by clear * - m4 hs9825; omega)
    have l9827 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs9825; omega) (by clear * - hs9825; omega)
    have A9828 := loc2t (s 4 + q)
    have w9829 := Wc (s 4) (s 4 + q) (by ring)
    have w9830 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs9831 : s 4 + q = (s 0 + 1 * K) := by clear * - hs9825; omega
    clear A9828
    have l9832 := L0 (1) (s 4 + q) (by clear * - hs9831; omega) (by clear * - m0 hs9831; omega)
    have l9833 := L8 (0) (s 4 + q - 1) (by clear * - m8 hlast hs9825; omega) (by clear * - hs9825; omega)
    have A9834 := loc2t (s 7 + q)
    have w9835 := Wc (s 7) (s 7 + q) (by ring)
    have w9836 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs9837 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m2 m3 m4 m5 m6 m7 m8 hlast j0 j4 j5 j6 k4 p4 p5 p6 p7 g5 g6 hs9754 w9824 l9827 hs9831 w9836 A9834; rcases A9834 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9834
    have l9838 := L1 (1) (s 7 + q) (by clear * - hs9837; omega) (by clear * - hs9837; omega)
    have l9839 := L1 (1) (s 7 + q - 1) (by clear * - hs9837; omega) (by clear * - hs9837; omega)
    have A9840 := loc2u (s 4 - q)
    have w9841 := Wc (s 4 - q) (s 4) (by ring)
    have w9842 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (clear * - hq1 hA m4 m5 m6 j5 j6 j8 p4 p5 p6 p7 p0 g5 g6 g8 hs9740 w9753 l9820 w9824 hs9825 l9827 w9836 hs9837 l9839 w9841 w9842 A9840; rcases A9840 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l9843 := L7 (-1) (s 0 - q) (by clear * - hs9825; omega) (by clear * - m0 hs9754; omega)
    have l9844 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs9825; omega) (by clear * - hs9825; omega)
    have A9845 := loc2t (s 2 + q)
    have w9846 := Wc (s 2) (s 2 + q) (by ring)
    have w9847 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs9848 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m0 m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 j8 k4 k7 p3 p4 p5 p6 p7 p8 p0 g3 g5 g6 g8 w9738 hs9740 l9741 hs9754 hs9825 w9846 A9845; rcases A9845 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9845
    have l9849 := L7 (0) (s 2 + q) (by clear * - hs9848; omega) (by clear * - hs9848; omega)
    have l9850 := L7 (0) (s 2 + q - 1) (by clear * - hs9848; omega) (by clear * - hs9848; omega)
    have A9851 := loc2t (s 4 + q)
    have w9852 := Wc (s 4) (s 4 + q) (by ring)
    have w9853 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs9854 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m0 m2 m3 m4 m5 m6 j5 j6 p5 p6 p0 g5 g6 hs9754 w9824 hs9825 l9844 hs9848 w9852 A9851; rcases A9851 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9851
    have l9855 := L7 (0) (s 4 + q) (by clear * - hs9854; omega) (by clear * - hs9854; omega)
    have l9856 := L7 (0) (s 4 + q - 1) (by clear * - hs9854; omega) (by clear * - hs9854; omega)
    have A9857 := loc2t (s 3 + q)
    have w9858 := Wc (s 3) (s 3 + q) (by ring)
    have w9859 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs9860 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m2 m3 hs9848 hs9854; omega
    clear A9857
    have l9861 := L7 (0) (s 3 + q) (by clear * - hs9860; omega) (by clear * - hs9860; omega)
    have l9862 := L7 (0) (s 3 + q - 1) (by clear * - hs9860; omega) (by clear * - hs9860; omega)
    have A9863 := loc2t (s 7 + q)
    have w9864 := Wc (s 7) (s 7 + q) (by ring)
    have w9865 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs9866 : s 7 + q = (s 0 + 1 * K) := by clear * - hs9825; omega
    clear A9863
    have l9867 := L0 (1) (s 7 + q) (by clear * - hs9825; omega) (by clear * - m0 hs9825; omega)
    have l9868 := L8 (0) (s 7 + q - 1) (by clear * - m8 hlast hs9825; omega) (by clear * - hs9825; omega)
    have A9869 := loc2u (s 1 - q)
    have w9870 := Wc (s 1 - q) (s 1) (by ring)
    have w9871 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs9872 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by clear * - m0 hs9754 hs9825; omega
    clear A9869
    have l9873 := L7 (-1) (s 1 - q) (by clear * - hs9872; omega) (by clear * - hs9754; omega)
    have l9874 := L7 (-1) (s 1 - q - 1) (by clear * - hs9872; omega) (by clear * - hs9754; omega)
    have A9875 := loc2u (s 4 - q)
    have w9876 := Wc (s 4 - q) (s 4) (by ring)
    have w9877 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs9878 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by clear * - m2 m3 m4 m5 m6 j1 j3 p1 p3 p4 p8 g1 g3 hs9740 w9753 hs9754 l9820 w9846 hs9848 l9849 w9877 A9875; rcases A9875 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9875
    have l9879 := L1 (0) (s 4 - q) (by clear * - hs9878; omega) (by clear * - hs9878; omega)
    have l9880 := L1 (0) (s 4 - q - 1) (by clear * - hs9878; omega) (by clear * - hs9878; omega)
    have A9881 := loc2u (s 5 - q)
    have w9882 := Wc (s 5 - q) (s 5) (by ring)
    have w9883 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs9884 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - hA m0 m4 m5 m6 hs9754 hs9825 hs9854 hs9878; omega
    clear A9881
    have l9885 := L1 (0) (s 5 - q) (by clear * - hs9884; omega) (by clear * - hs9884; omega)
    have l9886 := L1 (0) (s 5 - q - 1) (by clear * - hs9884; omega) (by clear * - hs9884; omega)
    have A9887 := loc2u (s 6 - q)
    have w9888 := Wc (s 6 - q) (s 6) (by ring)
    have w9889 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    exfalso; (clear * - m0 m2 m3 m4 m5 m6 m8 hlast j1 j5 j6 p1 p4 p5 p6 p8 g1 g5 g6 w9738 l9741 w9753 l9820 w9852 w9853 hs9854 l9855 l9856 hs9878 w9888 A9887; rcases A9887 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub9750 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs9740 : s 0 + q = (s 2 + 0 * K))
    (hs9747 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w9738 := Wc (s 0) (s 0 + q) (by ring)
  have w9739 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l9741 := L2 (0) (s 0 + q) (by clear * - hs9740; omega) (by clear * - m2 hs9740; omega)
  have l9742 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs9740; omega) (by clear * - hs9740; omega)
  have w9745 := Wc (s 2 - q) (s 2) (by ring)
  have w9746 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l9748 := L0 (0) (s 2 - q) (by clear * - hs9740; omega) (by clear * - m0 hs9740; omega)
  have l9749 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs9740; omega) (by clear * - hs9740; omega)
  have A9751 := loc2t (s 8 + q)
  have w9752 := Wc (s 8) (s 8 + q) (by ring)
  have w9753 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs9754 : s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g6 g8 hs9740 w9752 w9753 A9751; rcases A9751 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A9751
  rcases hs9754 with hs9754 | hs9754
  ·
    have l9755 := L1 (1) (s 8 + q) (by clear * - hs9754; omega) (by clear * - m1 hs9754; omega)
    have l9756 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs9754; omega) (by clear * - hs9754; omega)
    have A9757 := loc2u (s 1 - q)
    have w9758 := Wc (s 1 - q) (s 1) (by ring)
    have w9759 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs9760 : s 1 - q = (s 8 - 1 * K) := by clear * - hs9754; omega
    clear A9757
    have l9761 := L8 (-1) (s 1 - q) (by clear * - hs9754; omega) (by clear * - m1 hs9740; omega)
    have l9762 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs9754; omega) (by clear * - hs9754; omega)
    have A9763 := loc2u (s 0 - q)
    have w9764 := Wc (s 0 - q) (s 0) (by ring)
    have w9765 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs9766 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 7 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j2 j3 j4 j5 j6 j7 j8 k2 k4 k7 p3 p4 p5 p6 p7 p8 g3 g5 g6 g8 hs9740 w9746 l9749 w9764 w9765 A9763; rcases A9763 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9763
    rcases hs9766 with hs9766 | hs9766
    ·
      have l9767 := L4 (-1) (s 0 - q) (by clear * - hs9766; omega) (by clear * - m4 hs9766; omega)
      have l9768 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs9766; omega) (by clear * - hs9766; omega)
      have A9769 := loc2t (s 4 + q)
      have w9770 := Wc (s 4) (s 4 + q) (by ring)
      have w9771 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs9772 : s 4 + q = (s 0 + 1 * K) := by clear * - hs9766; omega
      clear A9769
      have l9773 := L0 (1) (s 4 + q) (by clear * - hs9772; omega) (by clear * - m4 m5 m6 m7 hs9754; omega)
      have l9774 := L8 (0) (s 4 + q - 1) (by clear * - m8 hlast hs9766; omega) (by clear * - hs9766; omega)
      have A9775 := loc2t (s 5 + q)
      have w9776 := Wc (s 5) (s 5 + q) (by ring)
      have w9777 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs9778 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs9760 hs9766; omega
      clear A9775
      have l9779 := L0 (1) (s 5 + q) (by clear * - hs9778; omega) (by clear * - hs9778; omega)
      have l9780 := L0 (1) (s 5 + q - 1) (by clear * - hs9778; omega) (by clear * - hs9778; omega)
      have A9781 := loc2t (s 6 + q)
      have w9782 := Wc (s 6) (s 6 + q) (by ring)
      have w9783 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (clear * - m2 m3 m4 m5 m6 m7 m8 hlast j5 j6 p5 p6 g5 g6 hs9740 hs9754 w9764 l9767 hs9772 w9782 A9781; rcases A9781 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l9784 := L7 (-1) (s 0 - q) (by clear * - hs9766; omega) (by clear * - m0 hs9754; omega)
      have l9785 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs9766; omega) (by clear * - hs9766; omega)
      have A9786 := loc2t (s 2 + q)
      have w9787 := Wc (s 2) (s 2 + q) (by ring)
      have w9788 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs9789 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 j0 j3 j4 j5 j6 j7 j8 k4 k7 p3 p4 p5 p6 p7 p8 p0 g3 g5 g6 g8 w9738 hs9740 l9741 hs9754 hs9766 w9787 A9786; rcases A9786 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9786
      have l9790 := L7 (0) (s 2 + q) (by clear * - hs9789; omega) (by clear * - hs9789; omega)
      have l9791 := L7 (0) (s 2 + q - 1) (by clear * - hs9789; omega) (by clear * - hs9789; omega)
      have A9792 := loc2t (s 1 + q)
      have w9793 := Wc (s 1) (s 1 + q) (by ring)
      have w9794 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs9795 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j1 j8 p2 p8 p0 g1 g8 hs9740 hs9754 w9765 hs9766 l9785 w9788 hs9789 l9791 w9794 A9792; rcases A9792 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9792
      have l9796 := L7 (0) (s 1 + q) (by clear * - hs9795; omega) (by clear * - hs9795; omega)
      have l9797 := L7 (0) (s 1 + q - 1) (by clear * - hs9795; omega) (by clear * - hs9795; omega)
      have A9798 := loc2t (s 4 + q)
      have w9799 := Wc (s 4) (s 4 + q) (by ring)
      have w9800 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs9801 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m2 m3 m4 m5 m6 j5 j6 p5 p6 p0 g5 g6 hs9754 w9765 hs9766 l9785 hs9789 hs9795 w9799 A9798; rcases A9798 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9798
      have l9802 := L7 (0) (s 4 + q) (by clear * - hs9801; omega) (by clear * - hs9801; omega)
      have l9803 := L7 (0) (s 4 + q - 1) (by clear * - hs9801; omega) (by clear * - hs9801; omega)
      have A9804 := loc2t (s 3 + q)
      have w9805 := Wc (s 3) (s 3 + q) (by ring)
      have w9806 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs9807 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 hs9795 hs9801; omega
      clear A9804
      have l9808 := L7 (0) (s 3 + q) (by clear * - hs9807; omega) (by clear * - hs9807; omega)
      have l9809 := L7 (0) (s 3 + q - 1) (by clear * - hs9807; omega) (by clear * - hs9807; omega)
      have A9810 := loc2t (s 7 + q)
      have w9811 := Wc (s 7) (s 7 + q) (by ring)
      have w9812 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs9813 : s 7 + q = (s 0 + 1 * K) := by clear * - hs9766; omega
      clear A9810
      have l9814 := L0 (1) (s 7 + q) (by clear * - hs9766; omega) (by clear * - hs9754 hs9795; omega)
      have l9815 := L8 (0) (s 7 + q - 1) (by clear * - m8 hlast hs9766; omega) (by clear * - hs9766; omega)
      have A9816 := loc2u (s 3 - q)
      have w9817 := Wc (s 3 - q) (s 3) (by ring)
      have w9818 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (clear * - m1 m2 m3 m4 m5 m6 m8 hlast j1 j3 p1 p2 p3 g1 g3 hs9740 w9787 w9788 l9790 l9791 hs9795 w9817 A9816; rcases A9816 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l9819 := L1 (1) (s 8 + q) (by clear * - hs9754; omega) (by clear * - hs9754; omega)
    have l9820 := L1 (1) (s 8 + q - 1) (by clear * - hs9754; omega) (by clear * - hs9754; omega)
    exact sub9821 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs9740 hs9747 hs9754

theorem sub9743 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs9740 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w9738 := Wc (s 0) (s 0 + q) (by ring)
  have w9739 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l9741 := L2 (0) (s 0 + q) (by clear * - hs9740; omega) (by clear * - m2 hs9740; omega)
  have l9742 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs9740; omega) (by clear * - hs9740; omega)
  have A9744 := loc2u (s 2 - q)
  have w9745 := Wc (s 2 - q) (s 2) (by ring)
  have w9746 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs9747 : s 2 - q = (s 0 + 0 * K) := by clear * - hs9740; omega
  clear A9744
  have l9748 := L0 (0) (s 2 - q) (by clear * - hs9740; omega) (by clear * - m0 hs9740; omega)
  have l9749 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs9740; omega) (by clear * - hs9740; omega)
  exact sub9750 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs9740 hs9747

theorem sub9736 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A9737 := loc2t (s 0 + q)
  have w9738 := Wc (s 0) (s 0 + q) (by ring)
  have w9739 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs9740 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g6 g8 w9738 w9739 A9737; rcases A9737 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A9737
  rcases hs9740 with hs9740 | hs9740 | hs9740
  ·
    have l9741 := L2 (0) (s 0 + q) (by clear * - hs9740; omega) (by clear * - m2 hs9740; omega)
    have l9742 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs9740; omega) (by clear * - hs9740; omega)
    exact sub9743 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs9740
  ·
    have l9890 := L4 (0) (s 0 + q) (by clear * - hs9740; omega) (by clear * - m4 hs9740; omega)
    have l9891 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs9740; omega) (by clear * - hs9740; omega)
    have A9892 := loc2u (s 0 - q)
    have w9893 := Wc (s 0 - q) (s 0) (by ring)
    have w9894 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs9895 : s 0 - q = (s 7 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 p0 g5 g6 g8 w9738 hs9740 l9890 w9893 w9894 A9892; rcases A9892 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9892
    have l9896 := L7 (-1) (s 0 - q) (by clear * - hs9895; omega) (by clear * - m7 hs9895; omega)
    have l9897 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs9895; omega) (by clear * - hs9895; omega)
    have A9898 := loc2t (s 4 + q)
    have w9899 := Wc (s 4) (s 4 + q) (by ring)
    have w9900 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs9901 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j5 j6 p5 p6 p0 g5 g6 hs9740 w9894 hs9895 l9897 w9899 A9898; rcases A9898 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9898
    have l9902 := L7 (0) (s 4 + q) (by clear * - hs9901; omega) (by clear * - hs9901; omega)
    have l9903 := L7 (0) (s 4 + q - 1) (by clear * - hs9901; omega) (by clear * - hs9901; omega)
    have A9904 := loc2t (s 7 + q)
    have w9905 := Wc (s 7) (s 7 + q) (by ring)
    have w9906 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs9907 : s 7 + q = (s 0 + 1 * K) := by clear * - hs9895; omega
    clear A9904
    have l9908 := L0 (1) (s 7 + q) (by clear * - hs9907; omega) (by clear * - m0 hs9907; omega)
    have l9909 := L8 (0) (s 7 + q - 1) (by clear * - m8 hlast hs9907; omega) (by clear * - hs9907; omega)
    have A9910 := loc2u (s 2 - q)
    have w9911 := Wc (s 2 - q) (s 2) (by ring)
    have w9912 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs9913 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 8 - 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j3 j5 j6 p3 p4 p5 p6 p0 g3 g5 g6 hs9740 w9894 hs9895 l9897 w9899 w9900 hs9901 l9902 l9903 w9911 A9910; rcases A9910 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9910
    have l9914 := L7 (-1) (s 2 - q) (by clear * - hs9913; omega) (by clear * - hs9913; omega)
    have l9915 := L7 (-1) (s 2 - q - 1) (by clear * - hs9913; omega) (by clear * - hs9913; omega)
    have A9916 := loc2u (s 1 - q)
    have w9917 := Wc (s 1 - q) (s 1) (by ring)
    have w9918 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs9919 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by clear * - m0 m1 hs9907 hs9913; omega
    clear A9916
    have l9920 := L7 (-1) (s 1 - q) (by clear * - hs9919; omega) (by clear * - hs9919; omega)
    have l9921 := L7 (-1) (s 1 - q - 1) (by clear * - hs9919; omega) (by clear * - hs9919; omega)
    have A9922 := loc2u (s 4 - q)
    have w9923 := Wc (s 4 - q) (s 4) (by ring)
    have w9924 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs9925 : s 4 - q = (s 0 + 0 * K) := by clear * - hs9740; omega
    clear A9922
    have l9926 := L0 (0) (s 4 - q) (by clear * - hs9740; omega) (by clear * - m0 hs9740; omega)
    have l9927 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs9740; omega) (by clear * - hs9740; omega)
    have A9928 := loc2u (s 6 - q)
    have w9929 := Wc (s 6 - q) (s 6) (by ring)
    have w9930 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    exfalso; (clear * - m0 m2 m3 m4 m5 m6 m8 hlast j1 j3 j5 j6 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 hs9740 w9899 w9900 l9902 l9903 w9912 l9915 hs9919 w9929 A9928; rcases A9928 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l9931 := L7 (0) (s 0 + q) (by clear * - hs9740; omega) (by clear * - m7 hs9740; omega)
    have l9932 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs9740; omega) (by clear * - hs9740; omega)
    have A9933 := loc2t (s 4 + q)
    have w9934 := Wc (s 4) (s 4 + q) (by ring)
    have w9935 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs9936 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j5 j6 p5 p6 p0 g5 g6 w9739 hs9740 l9932 w9934 A9933; rcases A9933 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9933
    have l9937 := L7 (0) (s 4 + q) (by clear * - hs9936; omega) (by clear * - hs9936; omega)
    have l9938 := L7 (0) (s 4 + q - 1) (by clear * - hs9936; omega) (by clear * - hs9936; omega)
    have A9939 := loc2t (s 1 + q)
    have w9940 := Wc (s 1) (s 1 + q) (by ring)
    have w9941 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs9942 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 hs9740 hs9936; omega
    clear A9939
    have l9943 := L7 (0) (s 1 + q) (by clear * - hs9942; omega) (by clear * - hs9942; omega)
    have l9944 := L7 (0) (s 1 + q - 1) (by clear * - hs9942; omega) (by clear * - hs9942; omega)
    have A9945 := loc2t (s 2 + q)
    have w9946 := Wc (s 2) (s 2 + q) (by ring)
    have w9947 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs9948 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 hs9936 hs9942; omega
    clear A9945
    have l9949 := L7 (0) (s 2 + q) (by clear * - hs9948; omega) (by clear * - hs9948; omega)
    have l9950 := L7 (0) (s 2 + q - 1) (by clear * - hs9948; omega) (by clear * - hs9948; omega)
    have A9951 := loc2t (s 3 + q)
    have w9952 := Wc (s 3) (s 3 + q) (by ring)
    have w9953 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs9954 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 hs9936 hs9942; omega
    clear A9951
    have l9955 := L7 (0) (s 3 + q) (by clear * - hs9954; omega) (by clear * - hs9954; omega)
    have l9956 := L7 (0) (s 3 + q - 1) (by clear * - hs9954; omega) (by clear * - hs9954; omega)
    have A9957 := loc2t (s 7 + q)
    have w9958 := Wc (s 7) (s 7 + q) (by ring)
    have w9959 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j5 j6 p5 p6 p7 g5 g6 hs9740 w9934 l9937 w9958 w9959 A9957; rcases A9957 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub9960 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A9961 := loc2t (s 0 + q)
  have w9962 := Wc (s 0) (s 0 + q) (by ring)
  have w9963 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs9964 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g6 g7 w9962 w9963 A9961; rcases A9961 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A9961
  rcases hs9964 with hs9964 | hs9964
  ·
    have l9965 := L2 (0) (s 0 + q) (by clear * - hs9964; omega) (by clear * - m2 hs9964; omega)
    have l9966 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs9964; omega) (by clear * - hs9964; omega)
    have A9967 := loc2u (s 0 - q)
    have w9968 := Wc (s 0 - q) (s 0) (by ring)
    have w9969 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs9970 : s 0 - q = (s 4 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j3 j4 j5 j6 j7 j8 k4 k8 p3 p4 p5 p6 p7 p8 p0 g3 g5 g6 g7 w9962 hs9964 l9965 w9968 w9969 A9967; rcases A9967 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9967
    have l9971 := L4 (-1) (s 0 - q) (by clear * - hs9970; omega) (by clear * - m4 hs9970; omega)
    have l9972 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs9970; omega) (by clear * - hs9970; omega)
    have A9973 := loc2t (s 4 + q)
    have w9974 := Wc (s 4) (s 4 + q) (by ring)
    have w9975 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs9976 : s 4 + q = (s 0 + 1 * K) := by clear * - hs9970; omega
    clear A9973
    have l9977 := L0 (1) (s 4 + q) (by clear * - hs9970; omega) (by clear * - m0 hs9970; omega)
    have l9978 := L8 (0) (s 4 + q - 1) (by clear * - m8 hlast hs9970; omega) (by clear * - hs9970; omega)
    have A9979 := loc2t (s 7 + q)
    have w9980 := Wc (s 7) (s 7 + q) (by ring)
    have w9981 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs9982 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j5 j6 p5 p6 p7 g5 g6 hs9964 w9968 hs9970 l9971 w9981 A9979; rcases A9979 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9979
    have l9983 := L1 (1) (s 7 + q) (by clear * - hs9982; omega) (by clear * - hs9982; omega)
    have l9984 := L1 (1) (s 7 + q - 1) (by clear * - hs9982; omega) (by clear * - hs9982; omega)
    have A9985 := loc2t (s 2 + q)
    have w9986 := Wc (s 2) (s 2 + q) (by ring)
    have w9987 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 hq2 m0 m7 j0 j2 j5 j6 j7 k2 p2 p5 p6 p7 p0 g5 g6 g7 w9962 hs9964 l9965 w9968 l9971 hs9976 w9980 hs9982 l9983 w9986 w9987 A9985; rcases A9985 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l9988 := L4 (0) (s 0 + q) (by clear * - hs9964; omega) (by clear * - m4 hs9964; omega)
    have l9989 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs9964; omega) (by clear * - hs9964; omega)
    have A9990 := loc2t (s 4 + q)
    have w9991 := Wc (s 4) (s 4 + q) (by ring)
    have w9992 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs9993 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j5 j6 j7 j8 k8 p5 p6 p7 p8 p0 g5 g6 g7 w9962 hs9964 l9988 w9991 A9990; rcases A9990 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9990
    have l9994 := L4 (0) (s 4 + q) (by clear * - hs9993; omega) (by clear * - hs9993; omega)
    have l9995 := L4 (0) (s 4 + q - 1) (by clear * - hs9993; omega) (by clear * - hs9993; omega)
    have A9996 := loc2t (s 1 + q)
    have w9997 := Wc (s 1) (s 1 + q) (by ring)
    have w9998 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs9999 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs9964 hs9993; omega
    clear A9996
    have l10000 := L4 (0) (s 1 + q) (by clear * - hs9999; omega) (by clear * - hs9999; omega)
    have l10001 := L4 (0) (s 1 + q - 1) (by clear * - hs9999; omega) (by clear * - hs9999; omega)
    have A10002 := loc2t (s 2 + q)
    have w10003 := Wc (s 2) (s 2 + q) (by ring)
    have w10004 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10005 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs9964 hs9993; omega
    clear A10002
    have l10006 := L4 (0) (s 2 + q) (by clear * - hs10005; omega) (by clear * - hs10005; omega)
    have l10007 := L4 (0) (s 2 + q - 1) (by clear * - hs10005; omega) (by clear * - hs10005; omega)
    have A10008 := loc2t (s 3 + q)
    have w10009 := Wc (s 3) (s 3 + q) (by ring)
    have w10010 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs10011 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs9964 hs9993; omega
    clear A10008
    have l10012 := L4 (0) (s 3 + q) (by clear * - hs10011; omega) (by clear * - hs10011; omega)
    have l10013 := L4 (0) (s 3 + q - 1) (by clear * - hs10011; omega) (by clear * - hs10011; omega)
    have A10014 := loc2t (s 6 + q)
    have w10015 := Wc (s 6) (s 6 + q) (by ring)
    have w10016 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m5 m6 m7 m8 hlast j0 j5 j6 j7 j8 k8 p4 p5 p6 p7 p8 p0 g5 g6 g7 w9963 hs9964 l9989 w9992 hs9993 l9995 w9997 l10000 w10003 l10006 w10015 A10014; rcases A10014 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub10017 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A10018 := loc2t (s 0 + q)
  have w10019 := Wc (s 0) (s 0 + q) (by ring)
  have w10020 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs10021 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g6 g7 g8 w10019 w10020 A10018; rcases A10018 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10018
  rcases hs10021 with hs10021 | hs10021
  ·
    have l10022 := L2 (0) (s 0 + q) (by clear * - hs10021; omega) (by clear * - m2 hs10021; omega)
    have l10023 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs10021; omega) (by clear * - hs10021; omega)
    have A10024 := loc2t (s 2 + q)
    have w10025 := Wc (s 2) (s 2 + q) (by ring)
    have w10026 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10027 : s 2 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 j0 j3 j4 j5 j6 j7 j8 k4 p2 p3 p4 p5 p6 p7 p8 p0 g3 g5 g6 g7 g8 w10019 w10020 hs10021 l10022 l10023 w10025 w10026 A10024; rcases A10024 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10024
    have l10028 := L4 (0) (s 2 + q) (by clear * - hs10027; omega) (by clear * - m4 hs10027; omega)
    have l10029 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs10027; omega) (by clear * - hs10027; omega)
    have A10030 := loc2t (s 1 + q)
    have w10031 := Wc (s 1) (s 1 + q) (by ring)
    have w10032 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs10033 : s 1 + q = (s 3 + 0 * K) := by clear * - hA m0 m1 m2 m4 m5 m6 m7 m8 hlast j5 j6 j7 j8 p1 p5 p6 p7 p8 p0 g5 g6 g7 g8 w10019 w10020 l10022 l10023 w10025 hs10027 l10028 w10031 w10032 A10030; rcases A10030 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10030
    have l10034 := L3 (0) (s 1 + q) (by clear * - hs10033; omega) (by clear * - m1 hs10027; omega)
    have l10035 := L2 (0) (s 1 + q - 1) (by clear * - m0 hs10021; omega) (by clear * - hs10033; omega)
    have A10036 := loc2t (s 3 + q)
    have w10037 := Wc (s 3) (s 3 + q) (by ring)
    have w10038 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs10039 : s 3 + q = (s 6 + 0 * K) := by clear * - m0 m1 m4 m5 m6 m7 m8 hlast j5 j6 j7 j8 p2 p3 p5 p6 p7 p8 p0 g5 g6 g7 g8 w10020 hs10021 l10023 w10025 w10026 hs10027 l10028 l10029 hs10033 w10037 w10038 A10036; rcases A10036 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10036
    have l10040 := L6 (0) (s 3 + q) (by clear * - hs10039; omega) (by clear * - m6 hs10039; omega)
    have l10041 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs10039; omega) (by clear * - hs10039; omega)
    have A10042 := loc2t (s 4 + q)
    have w10043 := Wc (s 4) (s 4 + q) (by ring)
    have w10044 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m2 m6 m7 m8 hlast j5 j6 j7 j8 p2 p4 p5 p6 p7 p8 p0 g5 g6 g7 g8 w10020 hs10021 l10023 w10026 hs10027 l10029 hs10039 w10043 w10044 A10042; rcases A10042 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10045 := L4 (0) (s 0 + q) (by clear * - hs10021; omega) (by clear * - m4 hs10021; omega)
    have l10046 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs10021; omega) (by clear * - hs10021; omega)
    have A10047 := loc2t (s 4 + q)
    have w10048 := Wc (s 4) (s 4 + q) (by ring)
    have w10049 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 j5 j6 j7 j8 p4 p5 p6 p7 p8 p0 g5 g6 g7 g8 w10020 hs10021 l10046 w10048 w10049 A10047; rcases A10047 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub10050 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A10051 := loc2t (s 4 + q)
  have w10052 := Wc (s 4) (s 4 + q) (by ring)
  have w10053 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs10054 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ ((s 1 + 1 * K) < s 4 + q ∧ s 4 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j3 j4 j5 j6 j7 j8 k2 p2 p3 p4 p5 p6 p7 p8 p0 g0 g3 g4 g5 g6 g7 g8 w10052 w10053 A10051; rcases A10051 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10051
  rcases hs10054 with hs10054 | hs10054
  ·
    have l10055 := L5 (0) (s 4 + q) (by clear * - hs10054; omega) (by clear * - hs10054; omega)
    have l10056 := L5 (0) (s 4 + q - 1) (by clear * - hs10054; omega) (by clear * - hs10054; omega)
    have A10057 := loc2t (s 1 + q)
    have w10058 := Wc (s 1) (s 1 + q) (by ring)
    have w10059 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs10060 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m6 m7 m8 hlast j0 j1 j2 j4 j6 j7 j8 k2 p1 p2 p4 p6 p7 p8 p0 g0 g1 g4 g6 g7 g8 w10053 hs10054 l10056 w10058 w10059 A10057; rcases A10057 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10057
    have l10061 := L2 (0) (s 1 + q) (by clear * - hs10060; omega) (by clear * - hs10060; omega)
    have l10062 := L2 (0) (s 1 + q - 1) (by clear * - hs10060; omega) (by clear * - hs10060; omega)
    have A10063 := loc2t (s 2 + q)
    have w10064 := Wc (s 2) (s 2 + q) (by ring)
    have w10065 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10066 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by clear * - m0 m1 m3 m6 m7 m8 hlast j0 j6 j7 j8 p1 p4 p6 p7 p8 p0 g0 g6 g7 g8 w10052 w10053 hs10054 l10055 l10056 w10059 hs10060 l10062 w10064 A10063; rcases A10063 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10063
    have l10067 := L2 (0) (s 2 + q) (by clear * - hs10066; omega) (by clear * - hs10066; omega)
    have l10068 := L2 (0) (s 2 + q - 1) (by clear * - hs10066; omega) (by clear * - hs10066; omega)
    have A10069 := loc2t (s 0 + q)
    have w10070 := Wc (s 0) (s 0 + q) (by ring)
    have w10071 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs10072 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m6 m7 m8 hlast hs10054 hs10066; omega
    clear A10069
    have l10073 := L2 (0) (s 0 + q) (by clear * - hs10072; omega) (by clear * - hs10072; omega)
    have l10074 := L2 (0) (s 0 + q - 1) (by clear * - hs10072; omega) (by clear * - hs10072; omega)
    have A10075 := loc2t (s 3 + q)
    have w10076 := Wc (s 3) (s 3 + q) (by ring)
    have w10077 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m6 m7 m8 hlast j0 j4 j6 j7 j8 p1 p3 p4 p6 p7 p8 p0 g0 g4 g6 g7 g8 hs10054 w10059 l10062 hs10066 w10076 w10077 A10075; rcases A10075 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10078 := L1 (1) (s 4 + q) (by clear * - hs10054; omega) (by clear * - hs10054; omega)
    have l10079 := L1 (1) (s 4 + q - 1) (by clear * - hs10054; omega) (by clear * - hs10054; omega)
    have A10080 := loc2t (s 0 + q)
    have w10081 := Wc (s 0) (s 0 + q) (by ring)
    have w10082 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m4 m5 m6 m7 m8 hlast j0 j2 j3 j4 j5 j6 j7 j8 k2 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g6 g7 g8 w10052 hs10054 l10078 w10081 A10080; rcases A10080 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub10120 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs10087 : s 4 + q = (s 8 + 0 * K))
    (hs10117 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w10085 := Wc (s 4) (s 4 + q) (by ring)
  have w10086 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l10111 := L8 (0) (s 4 + q) (by clear * - hs10087; omega) (by clear * - m8 hlast hs10087; omega)
  have l10112 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs10087; omega) (by clear * - hs10087; omega)
  have w10115 := Wc (s 3) (s 3 + q) (by ring)
  have w10116 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l10118 := L7 (0) (s 3 + q) (by clear * - hs10117; omega) (by clear * - hs10117; omega)
  have l10119 := L7 (0) (s 3 + q - 1) (by clear * - hs10117; omega) (by clear * - hs10117; omega)
  have A10121 := loc2t (s 8 + q)
  have w10122 := Wc (s 8) (s 8 + q) (by ring)
  have w10123 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs10124 : s 8 + q = (s 1 + 1 * K) := by clear * - hq1 m0 m1 m2 m4 m5 m6 m8 hlast j2 j5 j6 j7 p2 p4 p5 p6 p7 p8 g2 g5 g6 g7 w10085 w10086 hs10087 l10111 l10112 hs10117 w10122 w10123 A10121; rcases A10121 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10121
  have l10125 := L1 (1) (s 8 + q) (by clear * - hs10124; omega) (by clear * - m1 hs10124; omega)
  have l10126 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs10124; omega) (by clear * - hs10124; omega)
  have A10127 := loc2t (s 1 + q)
  have w10128 := Wc (s 1) (s 1 + q) (by ring)
  have w10129 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs10130 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m4 m8 hlast j0 j2 j3 j5 j6 j7 k2 p1 p2 p3 p4 p5 p6 p7 p0 g3 g5 g6 g7 w10085 w10086 hs10087 l10111 l10112 hs10117 w10122 hs10124 l10125 w10128 w10129 A10127; rcases A10127 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10127
  have l10131 := L6 (0) (s 1 + q) (by clear * - hs10130; omega) (by clear * - hs10130; omega)
  have l10132 := L6 (0) (s 1 + q - 1) (by clear * - hs10130; omega) (by clear * - hs10130; omega)
  have A10133 := loc2t (s 2 + q)
  have w10134 := Wc (s 2) (s 2 + q) (by ring)
  have w10135 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs10136 : s 2 + q = (s 7 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j3 j5 j6 j7 p2 p3 p4 p5 p6 p7 g3 g5 g6 g7 w10085 w10086 l10111 l10112 hs10117 w10122 l10125 w10134 w10135 A10133; rcases A10133 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10133
  have l10137 := L7 (0) (s 2 + q) (by clear * - hs10136; omega) (by clear * - m2 hs10117; omega)
  have l10138 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs10130; omega) (by clear * - hs10136; omega)
  have A10139 := loc2t (s 5 + q)
  have w10140 := Wc (s 5) (s 5 + q) (by ring)
  have w10141 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs10142 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m8 hlast j1 j5 j6 j7 p1 p6 p7 g1 g5 g6 g7 hs10117 hs10124 w10128 hs10130 l10131 w10140 w10141 A10139; rcases A10139 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10139
  have l10143 := L8 (0) (s 5 + q) (by clear * - hs10142; omega) (by clear * - hs10142; omega)
  have l10144 := L8 (0) (s 5 + q - 1) (by clear * - hs10142; omega) (by clear * - hs10142; omega)
  have A10145 := loc2t (s 6 + q)
  have w10146 := Wc (s 6) (s 6 + q) (by ring)
  have w10147 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs10148 : s 6 + q = (s 0 + 1 * K) := by clear * - hq1 m0 m1 m2 m4 m5 j1 j5 j6 p1 p5 p6 g1 g5 g6 w10085 l10111 hs10117 w10128 hs10130 l10131 hs10142 w10146 w10147 A10145; rcases A10145 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10145
  have l10149 := L0 (1) (s 6 + q) (by clear * - hs10148; omega) (by clear * - hs10117 hs10124 hs10130; omega)
  have l10150 := L8 (0) (s 6 + q - 1) (by clear * - m5 hs10142; omega) (by clear * - hs10148; omega)
  have A10151 := loc2t (s 0 + q)
  have w10152 := Wc (s 0) (s 0 + q) (by ring)
  have w10153 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs10154 : s 0 + q = (s 2 + 0 * K) := by clear * - m3 m4 m5 j1 j3 j5 j6 p1 p3 p5 p6 p0 g1 g3 g5 g6 w10085 l10111 hs10117 hs10124 w10128 hs10130 l10131 hs10148 w10152 w10153 A10151; rcases A10151 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10151
  have l10155 := L2 (0) (s 0 + q) (by clear * - hs10154; omega) (by clear * - m2 hs10154; omega)
  have l10156 := L1 (0) (s 0 + q - 1) (by clear * - m8 hlast hs10124; omega) (by clear * - hs10154; omega)
  have A10157 := loc2t (s 7 + q)
  have w10158 := Wc (s 7) (s 7 + q) (by ring)
  have w10159 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs10160 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - hA m2 hs10117 hs10124 hs10130 hs10154; omega
  clear A10157
  have l10161 := L0 (1) (s 7 + q) (by clear * - hs10160; omega) (by clear * - hs10160; omega)
  have l10162 := L0 (1) (s 7 + q - 1) (by clear * - hs10160; omega) (by clear * - hs10160; omega)
  have A10163 := loc2u (s 0 - q)
  have w10164 := Wc (s 0 - q) (s 0) (by ring)
  have w10165 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs10166 : s 0 - q = (s 6 - 1 * K) := by clear * - hs10148; omega
  clear A10163
  have l10167 := L6 (-1) (s 0 - q) (by clear * - hs10148; omega) (by clear * - hs10160; omega)
  have l10168 := L5 (-1) (s 0 - q - 1) (by clear * - hs10142; omega) (by clear * - hs10148; omega)
  have A10169 := loc2u (s 1 - q)
  have w10170 := Wc (s 1 - q) (s 1) (by ring)
  have w10171 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs10172 : s 1 - q = (s 8 - 1 * K) := by clear * - hs10124; omega
  clear A10169
  have l10173 := L8 (-1) (s 1 - q) (by clear * - hs10172; omega) (by clear * - m8 hlast hs10172; omega)
  have l10174 := L7 (-1) (s 1 - q - 1) (by clear * - hs10160; omega) (by clear * - hs10124; omega)
  have A10175 := loc2u (s 2 - q)
  have w10176 := Wc (s 2 - q) (s 2) (by ring)
  have w10177 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs10178 : s 2 - q = (s 0 + 0 * K) := by clear * - hs10154; omega
  clear A10175
  have l10179 := L0 (0) (s 2 - q) (by clear * - hs10154; omega) (by clear * - m2 m3 m4 m5 hs10130; omega)
  have l10180 := L8 (-1) (s 2 - q - 1) (by clear * - m1 hs10172; omega) (by clear * - hs10154; omega)
  have A10181 := loc2u (s 3 - q)
  have w10182 := Wc (s 3 - q) (s 3) (by ring)
  have w10183 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs10184 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - m2 m3 m4 m5 hs10130 hs10154; omega
  clear A10181
  have l10185 := L0 (0) (s 3 - q) (by clear * - hs10184; omega) (by clear * - hs10184; omega)
  have l10186 := L0 (0) (s 3 - q - 1) (by clear * - hs10184; omega) (by clear * - hs10184; omega)
  have A10187 := loc2u (s 4 - q)
  have w10188 := Wc (s 4 - q) (s 4) (by ring)
  have w10189 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  exfalso; (clear * - m1 m3 m4 m5 j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 w10116 l10119 hs10124 hs10148 hs10154 w10165 l10168 w10182 hs10184 l10185 w10188 w10189 A10187; rcases A10187 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub10113 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs10087 : s 4 + q = (s 8 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w10085 := Wc (s 4) (s 4 + q) (by ring)
  have w10086 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l10111 := L8 (0) (s 4 + q) (by clear * - hs10087; omega) (by clear * - m8 hlast hs10087; omega)
  have l10112 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs10087; omega) (by clear * - hs10087; omega)
  have A10114 := loc2t (s 3 + q)
  have w10115 := Wc (s 3) (s 3 + q) (by ring)
  have w10116 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs10117 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m8 hlast j3 j5 j6 j7 p4 p5 p6 p7 g3 g5 g6 g7 w10086 hs10087 l10112 w10116 A10114; rcases A10114 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10114
  have l10118 := L7 (0) (s 3 + q) (by clear * - hs10117; omega) (by clear * - hs10117; omega)
  have l10119 := L7 (0) (s 3 + q - 1) (by clear * - hs10117; omega) (by clear * - hs10117; omega)
  exact sub10120 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs10087 hs10117

theorem sub10192 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs10087 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w10085 := Wc (s 4) (s 4 + q) (by ring)
  have w10086 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l10190 := L8 (0) (s 4 + q) (by clear * - hs10087; omega) (by clear * - hs10087; omega)
  have l10191 := L8 (0) (s 4 + q - 1) (by clear * - hs10087; omega) (by clear * - hs10087; omega)
  have A10193 := loc2t (s 8 + q)
  have w10194 := Wc (s 8) (s 8 + q) (by ring)
  have w10195 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs10196 : s 8 + q = (s 1 + 1 * K) ∨ s 8 + q = (s 3 + 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j3 j4 j5 j6 j7 p3 p4 p5 p6 p7 p8 g3 g4 g5 g6 g7 w10085 hs10087 l10190 w10194 w10195 A10193; rcases A10193 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10193
  rcases hs10196 with hs10196 | hs10196
  ·
    have l10197 := L1 (1) (s 8 + q) (by clear * - hs10196; omega) (by clear * - m1 hs10196; omega)
    have l10198 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs10196; omega) (by clear * - hs10196; omega)
    have A10199 := loc2t (s 5 + q)
    have w10200 := Wc (s 5) (s 5 + q) (by ring)
    have w10201 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs10202 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 j6 j7 p6 p7 p8 g6 g7 hs10087 w10195 hs10196 l10198 w10200 A10199; rcases A10199 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10199
    have l10203 := L8 (0) (s 5 + q) (by clear * - hs10202; omega) (by clear * - hs10202; omega)
    have l10204 := L8 (0) (s 5 + q - 1) (by clear * - hs10202; omega) (by clear * - hs10202; omega)
    have A10205 := loc2t (s 6 + q)
    have w10206 := Wc (s 6) (s 6 + q) (by ring)
    have w10207 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs10208 : s 6 + q = (s 0 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w10085 hs10087 l10190 w10195 hs10196 l10198 w10206 w10207 A10205; rcases A10205 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10205
    have l10209 := L0 (1) (s 6 + q) (by clear * - hs10208; omega) (by clear * - m6 m7 hs10196; omega)
    have l10210 := L8 (0) (s 6 + q - 1) (by clear * - m4 m5 hs10087; omega) (by clear * - hs10208; omega)
    have A10211 := loc2t (s 0 + q)
    have w10212 := Wc (s 0) (s 0 + q) (by ring)
    have w10213 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs10214 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 m0 m1 m2 m4 j5 j6 j7 p4 p5 p6 p7 p8 p0 g5 g6 g7 w10085 w10086 hs10087 l10190 l10191 w10195 hs10196 l10198 hs10208 w10212 w10213 A10211; rcases A10211 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10211
    have l10215 := L2 (0) (s 0 + q) (by clear * - hs10214; omega) (by clear * - m2 hs10214; omega)
    have l10216 := L1 (0) (s 0 + q - 1) (by clear * - hs10087 hs10196; omega) (by clear * - hs10214; omega)
    have A10217 := loc2t (s 7 + q)
    have w10218 := Wc (s 7) (s 7 + q) (by ring)
    have w10219 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs10220 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m6 m7 hs10196 hs10208; omega
    clear A10217
    have l10221 := L0 (1) (s 7 + q) (by clear * - hs10220; omega) (by clear * - hs10220; omega)
    have l10222 := L0 (1) (s 7 + q - 1) (by clear * - hs10220; omega) (by clear * - hs10220; omega)
    have A10223 := loc2u (s 0 - q)
    have w10224 := Wc (s 0 - q) (s 0) (by ring)
    have w10225 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs10226 : s 0 - q = (s 6 - 1 * K) := by clear * - hs10208; omega
    clear A10223
    have l10227 := L6 (-1) (s 0 - q) (by clear * - hs10208; omega) (by clear * - hs10220; omega)
    have l10228 := L5 (-1) (s 0 - q - 1) (by clear * - hs10202; omega) (by clear * - hs10208; omega)
    have A10229 := loc2u (s 1 - q)
    have w10230 := Wc (s 1 - q) (s 1) (by ring)
    have w10231 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs10232 : s 1 - q = (s 8 - 1 * K) := by clear * - hs10196; omega
    clear A10229
    have l10233 := L8 (-1) (s 1 - q) (by clear * - hs10232; omega) (by clear * - hs10087 hs10196; omega)
    have l10234 := L7 (-1) (s 1 - q - 1) (by clear * - hs10220; omega) (by clear * - hs10196; omega)
    have A10235 := loc2u (s 2 - q)
    have w10236 := Wc (s 2 - q) (s 2) (by ring)
    have w10237 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs10238 : s 2 - q = (s 0 + 0 * K) := by clear * - hs10214; omega
    clear A10235
    have l10239 := L0 (0) (s 2 - q) (by clear * - hs10214; omega) (by clear * - m6 m7 hs10196 hs10208 hs10214; omega)
    have l10240 := L8 (-1) (s 2 - q - 1) (by clear * - hs10087 hs10214; omega) (by clear * - hs10214; omega)
    have A10241 := loc2u (s 4 - q)
    have w10242 := Wc (s 4 - q) (s 4) (by ring)
    have w10243 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs10244 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 m7 j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w10085 w10086 l10190 l10191 w10195 l10198 hs10208 hs10214 hs10220 w10243 A10241; rcases A10241 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10241
    have l10245 := L1 (0) (s 4 - q) (by clear * - hs10244; omega) (by clear * - hs10244; omega)
    have l10246 := L1 (0) (s 4 - q - 1) (by clear * - hs10244; omega) (by clear * - hs10244; omega)
    have A10247 := loc2t (s 1 + q)
    have w10248 := Wc (s 1) (s 1 + q) (by ring)
    have w10249 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs10250 : s 1 + q = (s 3 + 0 * K) := by clear * - m4 m5 m6 m7 j0 j2 j3 j4 k2 p1 p2 p3 p4 p0 g3 g4 w10086 l10191 hs10196 hs10208 hs10214 w10242 hs10244 l10245 w10248 w10249 A10247; rcases A10247 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10247
    have l10251 := L3 (0) (s 1 + q) (by clear * - hs10250; omega) (by clear * - hs10244; omega)
    have l10252 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs10250; omega) (by clear * - hs10250; omega)
    have A10253 := loc2t (s 2 + q)
    have w10254 := Wc (s 2) (s 2 + q) (by ring)
    have w10255 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hA m2 m3 m4 m5 m6 m7 j3 j4 p3 p4 g3 g4 w10085 l10190 hs10196 hs10208 hs10214 hs10244 w10254 A10253; rcases A10253 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10256 := L3 (1) (s 8 + q) (by clear * - hs10196; omega) (by clear * - hq1 hs10087; omega)
    have l10257 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs10196; omega) (by clear * - hs10196; omega)
    have A10258 := loc2t (s 3 + q)
    have w10259 := Wc (s 3) (s 3 + q) (by ring)
    have w10260 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs10261 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m4 j5 j6 j7 p3 p4 p5 p6 p7 p8 g5 g6 g7 w10085 w10086 hs10087 l10190 l10191 w10195 hs10196 l10257 w10259 w10260 A10258; rcases A10258 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10258
    have l10262 := L6 (0) (s 3 + q) (by clear * - hs10261; omega) (by clear * - hs10261; omega)
    have l10263 := L6 (0) (s 3 + q - 1) (by clear * - hs10261; omega) (by clear * - hs10261; omega)
    have A10264 := loc2t (s 0 + q)
    have w10265 := Wc (s 0) (s 0 + q) (by ring)
    have w10266 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs10267 : s 0 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m4 m5 m7 j0 j1 j2 j3 j4 j6 k2 p1 p2 p3 p4 p6 p0 g1 g3 g4 g6 w10085 w10086 hs10087 l10190 l10191 hs10196 w10259 hs10261 l10262 w10265 w10266 A10264; rcases A10264 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10264
    have l10268 := L6 (0) (s 0 + q) (by clear * - hs10267; omega) (by clear * - m0 m1 m2 hs10261; omega)
    have l10269 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs10267; omega) (by clear * - hs10267; omega)
    have A10270 := loc2t (s 1 + q)
    have w10271 := Wc (s 1) (s 1 + q) (by ring)
    have w10272 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs10273 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 hs10261 hs10267; omega
    clear A10270
    have l10274 := L6 (0) (s 1 + q) (by clear * - hs10273; omega) (by clear * - hs10273; omega)
    have l10275 := L6 (0) (s 1 + q - 1) (by clear * - hs10273; omega) (by clear * - hs10273; omega)
    have A10276 := loc2t (s 2 + q)
    have w10277 := Wc (s 2) (s 2 + q) (by ring)
    have w10278 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10279 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 hs10261 hs10273; omega
    clear A10276
    have l10280 := L6 (0) (s 2 + q) (by clear * - hs10279; omega) (by clear * - hs10279; omega)
    have l10281 := L6 (0) (s 2 + q - 1) (by clear * - hs10279; omega) (by clear * - hs10279; omega)
    have A10282 := loc2t (s 5 + q)
    have w10283 := Wc (s 5) (s 5 + q) (by ring)
    have w10284 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs10285 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m4 m5 m7 hs10087 hs10196 hs10261 hs10267; omega
    clear A10282
    have l10286 := L8 (0) (s 5 + q) (by clear * - hs10285; omega) (by clear * - hs10285; omega)
    have l10287 := L8 (0) (s 5 + q - 1) (by clear * - hs10285; omega) (by clear * - hs10285; omega)
    have A10288 := loc2t (s 6 + q)
    have w10289 := Wc (s 6) (s 6 + q) (by ring)
    have w10290 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m4 m5 m7 j5 j6 p5 p6 g5 g6 w10085 l10190 hs10196 hs10267 hs10273 hs10285 w10289 A10288; rcases A10288 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub10083 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A10084 := loc2t (s 4 + q)
  have w10085 := Wc (s 4) (s 4 + q) (by ring)
  have w10086 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs10087 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) ∨ s 4 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 4 + q ∧ s 4 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 k2 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g6 g7 w10085 w10086 A10084; rcases A10084 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10084
  rcases hs10087 with hs10087 | hs10087 | hs10087 | hs10087 | hs10087 | hs10087
  ·
    have l10088 := L5 (0) (s 4 + q) (by clear * - hs10087; omega) (by clear * - hs10087; omega)
    have l10089 := L5 (0) (s 4 + q - 1) (by clear * - hs10087; omega) (by clear * - hs10087; omega)
    have A10090 := loc2t (s 2 + q)
    have w10091 := Wc (s 2) (s 2 + q) (by ring)
    have w10092 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10093 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j3 j4 p3 p4 g3 g4 w10085 hs10087 l10088 w10091 A10090; rcases A10090 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10090
    have l10094 := L2 (0) (s 2 + q) (by clear * - hs10093; omega) (by clear * - hs10093; omega)
    have l10095 := L2 (0) (s 2 + q - 1) (by clear * - hs10093; omega) (by clear * - hs10093; omega)
    have A10096 := loc2t (s 0 + q)
    have w10097 := Wc (s 0) (s 0 + q) (by ring)
    have w10098 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs10099 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m6 m7 m8 hlast hs10087 hs10093; omega
    clear A10096
    have l10100 := L2 (0) (s 0 + q) (by clear * - hs10099; omega) (by clear * - hs10099; omega)
    have l10101 := L2 (0) (s 0 + q - 1) (by clear * - hs10099; omega) (by clear * - hs10099; omega)
    have A10102 := loc2t (s 1 + q)
    have w10103 := Wc (s 1) (s 1 + q) (by ring)
    have w10104 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs10105 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m6 m7 m8 hlast hs10087 hs10093; omega
    clear A10102
    have l10106 := L2 (0) (s 1 + q) (by clear * - hs10105; omega) (by clear * - hs10105; omega)
    have l10107 := L2 (0) (s 1 + q - 1) (by clear * - hs10105; omega) (by clear * - hs10105; omega)
    have A10108 := loc2t (s 3 + q)
    have w10109 := Wc (s 3) (s 3 + q) (by ring)
    have w10110 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m3 m4 m6 m7 m8 hlast j3 j4 p4 g3 g4 w10085 hs10087 l10088 hs10093 w10110 A10108; rcases A10108 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10111 := L8 (0) (s 4 + q) (by clear * - hs10087; omega) (by clear * - m8 hlast hs10087; omega)
    have l10112 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs10087; omega) (by clear * - hs10087; omega)
    exact sub10113 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs10087
  ·
    have l10190 := L8 (0) (s 4 + q) (by clear * - hs10087; omega) (by clear * - hs10087; omega)
    have l10191 := L8 (0) (s 4 + q - 1) (by clear * - hs10087; omega) (by clear * - hs10087; omega)
    exact sub10192 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs10087
  ·
    have l10291 := L0 (1) (s 4 + q) (by clear * - hs10087; omega) (by clear * - hs10087; omega)
    have l10292 := L0 (1) (s 4 + q - 1) (by clear * - hs10087; omega) (by clear * - hs10087; omega)
    have A10293 := loc2t (s 0 + q)
    have w10294 := Wc (s 0) (s 0 + q) (by ring)
    have w10295 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w10085 hs10087 l10291 w10295 A10293; rcases A10293 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10296 := L1 (1) (s 4 + q) (by clear * - hs10087; omega) (by clear * - m1 hs10087; omega)
    have l10297 := L0 (1) (s 4 + q - 1) (by clear * - m0 hs10087; omega) (by clear * - hs10087; omega)
    have A10298 := loc2t (s 0 + q)
    have w10299 := Wc (s 0) (s 0 + q) (by ring)
    have w10300 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs10301 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 m0 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w10086 hs10087 l10297 w10299 w10300 A10298; rcases A10298 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10298
    have l10302 := L2 (0) (s 0 + q) (by clear * - hs10301; omega) (by clear * - m2 hs10301; omega)
    have l10303 := L1 (0) (s 0 + q - 1) (by clear * - m4 m5 m6 m7 m8 hlast hs10087; omega) (by clear * - hs10301; omega)
    have A10304 := loc2t (s 5 + q)
    have w10305 := Wc (s 5) (s 5 + q) (by ring)
    have w10306 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs10307 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - m4 m5 m6 m7 m8 hlast hs10087 hs10301; omega
    clear A10304
    have l10308 := L1 (1) (s 5 + q) (by clear * - hs10307; omega) (by clear * - hs10307; omega)
    have l10309 := L1 (1) (s 5 + q - 1) (by clear * - hs10307; omega) (by clear * - hs10307; omega)
    have A10310 := loc2t (s 2 + q)
    have w10311 := Wc (s 2) (s 2 + q) (by ring)
    have w10312 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10313 : s 2 + q = (s 6 + 0 * K) := by clear * - hq1 m0 j3 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 g3 g4 g5 g6 g7 hs10301 w10305 w10306 hs10307 l10308 l10309 w10311 w10312 A10310; rcases A10310 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10310
    have l10314 := L6 (0) (s 2 + q) (by clear * - hs10313; omega) (by clear * - m6 hs10313; omega)
    have l10315 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs10313; omega) (by clear * - hs10313; omega)
    have A10316 := loc2t (s 6 + q)
    have w10317 := Wc (s 6) (s 6 + q) (by ring)
    have w10318 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - m0 m2 m3 m5 m6 m7 m8 hlast j1 j3 p1 p3 p4 g1 g3 w10086 hs10087 l10297 hs10301 hs10307 w10311 l10314 w10317 A10316; rcases A10316 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10319 := L1 (1) (s 4 + q) (by clear * - hs10087; omega) (by clear * - hs10087; omega)
    have l10320 := L1 (1) (s 4 + q - 1) (by clear * - hs10087; omega) (by clear * - hs10087; omega)
    have A10321 := loc2t (s 0 + q)
    have w10322 := Wc (s 0) (s 0 + q) (by ring)
    have w10323 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs10324 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 m0 m4 m5 m6 m7 m8 hlast j0 j2 j3 j4 k2 p2 p3 p4 g3 g4 w10085 hs10087 l10319 w10322 w10323 A10321; rcases A10321 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10321
    have l10325 := L2 (0) (s 0 + q) (by clear * - hs10324; omega) (by clear * - m2 hs10324; omega)
    have l10326 := L1 (0) (s 0 + q - 1) (by clear * - m4 m5 m6 m7 m8 hlast hs10087; omega) (by clear * - hs10324; omega)
    have A10327 := loc2t (s 5 + q)
    have w10328 := Wc (s 5) (s 5 + q) (by ring)
    have w10329 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs10330 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - m4 m5 m6 m7 m8 hlast hs10087 hs10324; omega
    clear A10327
    have l10331 := L1 (1) (s 5 + q) (by clear * - hs10330; omega) (by clear * - hs10330; omega)
    have l10332 := L1 (1) (s 5 + q - 1) (by clear * - hs10330; omega) (by clear * - hs10330; omega)
    have A10333 := loc2t (s 2 + q)
    have w10334 := Wc (s 2) (s 2 + q) (by ring)
    have w10335 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10336 : s 2 + q = (s 6 + 0 * K) := by clear * - hq1 m0 j3 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 g3 g4 g5 g6 g7 w10085 l10319 hs10324 w10328 hs10330 l10331 w10334 w10335 A10333; rcases A10333 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10333
    have l10337 := L6 (0) (s 2 + q) (by clear * - hs10336; omega) (by clear * - m6 hs10336; omega)
    have l10338 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs10336; omega) (by clear * - hs10336; omega)
    have A10339 := loc2t (s 6 + q)
    have w10340 := Wc (s 6) (s 6 + q) (by ring)
    have w10341 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - m0 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 p3 p4 g3 g4 w10085 hs10087 l10319 hs10324 w10334 l10337 w10340 A10339; rcases A10339 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub10342 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A10343 := loc2t (s 0 + q)
  have w10344 := Wc (s 0) (s 0 + q) (by ring)
  have w10345 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs10346 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k2 k5 p1 p2 p3 p4 p5 p8 p0 g0 g1 g3 g4 g8 w10344 w10345 A10343; rcases A10343 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10343
  rcases hs10346 with hs10346 | hs10346 | hs10346 | hs10346 | hs10346 | hs10346 | hs10346 | hs10346
  ·
    have l10347 := L0 (0) (s 0 + q) (by clear * - hs10346; omega) (by clear * - hs10346; omega)
    have l10348 := L0 (0) (s 0 + q - 1) (by clear * - hs10346; omega) (by clear * - hs10346; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w10345 l10348; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 w10345 l10348; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w10345 l10348; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 w10345 l10348; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 w10345 l10348; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w10345 l10348; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w10345 l10348; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 w10345 l10348; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w10345 l10348; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T36
  ·
    have l10349 := L2 (0) (s 0 + q) (by clear * - hs10346; omega) (by clear * - m2 hs10346; omega)
    have l10350 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs10346; omega) (by clear * - hs10346; omega)
    have A10351 := loc2u (s 2 - q)
    have w10352 := Wc (s 2 - q) (s 2) (by ring)
    have w10353 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs10354 : s 2 - q = (s 0 + 0 * K) := by clear * - hs10346; omega
    clear A10351
    have l10355 := L0 (0) (s 2 - q) (by clear * - hs10346; omega) (by clear * - m0 hs10346; omega)
    have l10356 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs10346; omega) (by clear * - hs10346; omega)
    have A10357 := loc2t (s 8 + q)
    have w10358 := Wc (s 8) (s 8 + q) (by ring)
    have w10359 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs10360 : ((s 8 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) ∨ s 8 + q = (s 0 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 g8 hs10346 w10359 A10357; rcases A10357 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10357
    rcases hs10360 with hs10360 | hs10360 | hs10360
    ·
      have l10361 := L8 (0) (s 8 + q) (by clear * - hs10360; omega) (by clear * - hs10360; omega)
      have l10362 := L8 (0) (s 8 + q - 1) (by clear * - hs10360; omega) (by clear * - hs10360; omega)
      have A10363 := loc2t (s 2 + q)
      have w10364 := Wc (s 2) (s 2 + q) (by ring)
      have w10365 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs10366 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 hs10346 hs10360; omega
      clear A10363
      have l10367 := L8 (0) (s 2 + q) (by clear * - hs10366; omega) (by clear * - hs10366; omega)
      have l10368 := L8 (0) (s 2 + q - 1) (by clear * - hs10366; omega) (by clear * - hs10366; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w10344 l10349 w10364 l10367; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w10344 w10345 l10349 l10350 w10364 l10367; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w10344 l10349 w10364 l10367; omega
      have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k5 k6 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 w10344 l10349 w10359 l10362 w10364 l10367; omega
      have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k5 k6 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 w10344 l10349 w10359 l10362 w10364 l10367; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w10344 l10349 w10364 l10367; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w10344 l10349 w10364 l10367; omega
      have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k5 k6 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 w10344 l10349 w10359 l10362 w10364 l10367; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w10344 l10349 w10364 l10367; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T36
    ·
      have l10369 := L0 (1) (s 8 + q) (by clear * - hs10360; omega) (by clear * - m0 hs10360; omega)
      have l10370 := L8 (0) (s 8 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs10360; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w10358 l10369; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w10345 l10350 w10358 l10369; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w10358 l10369; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 w10358 w10359 l10369 l10370; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 w10358 w10359 l10369 l10370; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w10358 l10369; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w10358 l10369; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 w10358 w10359 l10369 l10370; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w10358 l10369; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T36
    ·
      have l10371 := L1 (1) (s 8 + q) (by clear * - hs10360; omega) (by clear * - hs10360; omega)
      have l10372 := L1 (1) (s 8 + q - 1) (by clear * - hs10360; omega) (by clear * - hs10360; omega)
      have A10373 := loc2u (s 3 - q)
      have w10374 := Wc (s 3 - q) (s 3) (by ring)
      have w10375 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs10376 : s 3 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 3 - q ∧ s 3 - q < (s 2 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 j0 j2 j3 j8 k2 p2 p3 p0 g3 g8 hs10346 w10359 hs10360 l10372 w10374 A10373; rcases A10373 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10373
      rcases hs10376 with hs10376 | hs10376
      ·
        have l10377 := L1 (0) (s 3 - q) (by clear * - hs10376; omega) (by clear * - hs10360 hs10376; omega)
        have l10378 := L0 (0) (s 3 - q - 1) (by clear * - m2 hs10346; omega) (by clear * - hs10376; omega)
        have A10379 := loc2t (s 1 + q)
        have w10380 := Wc (s 1) (s 1 + q) (by ring)
        have w10381 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs10382 : s 1 + q = (s 3 + 0 * K) := by clear * - hs10376; omega
        clear A10379
        have l10383 := L3 (0) (s 1 + q) (by clear * - hs10376; omega) (by clear * - m3 hs10376; omega)
        have l10384 := L2 (0) (s 1 + q - 1) (by clear * - m0 hs10346; omega) (by clear * - hs10376; omega)
        have A10385 := loc2u (s 1 - q)
        have w10386 := Wc (s 1 - q) (s 1) (by ring)
        have w10387 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs10388 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) ∨ s 1 - q = (s 7 - 1 * K) := by clear * - hq1 m2 m3 m4 m5 m6 j0 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g3 g4 g6 g7 g8 hs10346 w10359 hs10360 l10372 hs10376 w10386 w10387 A10385; rcases A10385 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A10385
        rcases hs10388 with hs10388 | hs10388
        ·
          have l10389 := L6 (-1) (s 1 - q) (by clear * - hs10388; omega) (by clear * - hs10388; omega)
          have l10390 := L6 (-1) (s 1 - q - 1) (by clear * - hs10388; omega) (by clear * - hs10388; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p1 p0 g0 g8 w10359 l10372 w10386 w10387 l10389 l10390; omega
          have e1 : v 1 = 1 := by clear * - j1 g1 w10386 w10387 l10389 l10390; omega
          have e2 : v 2 = -1 := by clear * - j0 j8 k2 p1 p0 g2 g8 w10359 l10372 w10386 w10387 l10389 l10390; omega
          have e3 : v 3 = 1 := by clear * - j0 j2 j3 j8 k2 p1 p2 p3 p0 g3 g8 w10359 l10372 w10374 l10377 w10386 w10387 l10389 l10390; omega
          have e4 : v 4 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j8 k2 k5 k6 p1 p2 p3 p4 p5 p6 p0 g3 g4 g8 w10359 l10372 w10386 w10387 l10389 l10390; omega
          have e5 : v 5 = -1 := by clear * - j0 j8 k5 p1 p0 g5 g8 w10359 l10372 w10386 w10387 l10389 l10390; omega
          have e6 : v 6 = -1 := by clear * - j0 j8 k6 p1 p0 g6 g8 w10359 l10372 w10386 w10387 l10389 l10390; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w10359 l10372 w10386 l10389; omega
          have e8 : v 8 = -1 := by clear * - j8 p0 g8 w10345 l10350 w10359 l10372; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T36
        ·
          have l10391 := L7 (-1) (s 1 - q) (by clear * - hs10388; omega) (by clear * - hs10360; omega)
          have l10392 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs10388; omega) (by clear * - hs10388; omega)
          have A10393 := loc2t (s 3 + q)
          have w10394 := Wc (s 3) (s 3 + q) (by ring)
          have w10395 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
          have hs10396 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hA m0 m3 m4 m5 m6 m8 hlast j0 j2 j3 j8 k2 p2 p3 p8 p0 g0 g3 g8 w10344 l10349 w10359 hs10360 l10372 hs10376 hs10388 w10394 w10395 A10393; rcases A10393 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          clear A10393
          have l10397 := L8 (0) (s 3 + q) (by clear * - hs10396; omega) (by clear * - hs10396; omega)
          have l10398 := L8 (0) (s 3 + q - 1) (by clear * - hs10396; omega) (by clear * - hs10396; omega)
          have e0 : v 0 = -1 := by clear * - j0 p3 p0 g0 w10344 l10349 w10395 l10398; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p3 p0 g1 w10344 w10345 l10349 l10350 w10395 l10398; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p3 p0 g2 w10344 l10349 w10395 l10398; omega
          have e3 : v 3 = 1 := by clear * - j3 p0 g3 w10345 l10350 w10374 l10377 w10395 l10398; omega
          have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 k5 k6 p1 p3 p4 p5 p6 p0 g3 g4 w10344 l10349 w10387 l10392 w10395 l10398; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p3 p0 g5 w10344 l10349 w10395 l10398; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p3 p0 g6 w10344 l10349 w10395 l10398; omega
          have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k5 k6 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 w10344 w10345 l10349 l10350 w10359 l10372 w10395 l10398; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p3 p0 g8 w10344 l10349 w10395 l10398; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T36
      ·
        have l10399 := L1 (0) (s 3 - q) (by clear * - hs10376; omega) (by clear * - hs10376; omega)
        have l10400 := L1 (0) (s 3 - q - 1) (by clear * - hs10376; omega) (by clear * - hs10376; omega)
        have e0 : v 0 = -1 := by clear * - j0 j8 p3 p0 g0 g8 w10344 l10349 w10359 l10372 w10375 l10400; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p3 g1 w10344 l10349 w10375 l10400; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w10375 l10400; omega
        have e3 : v 3 = 1 := by clear * - j3 g3 w10374 w10375 l10399 l10400; omega
        have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k5 k6 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w10344 l10349 w10359 l10372 w10375 l10400; omega
        have e5 : v 5 = -1 := by clear * - j0 j8 k5 p3 p0 g5 g8 w10344 l10349 w10359 l10372 w10375 l10400; omega
        have e6 : v 6 = -1 := by clear * - j0 j8 k6 p3 p0 g6 g8 w10344 l10349 w10359 l10372 w10375 l10400; omega
        have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k5 k6 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w10344 l10349 w10359 l10372 w10375 l10400; omega
        have e8 : v 8 = -1 := by clear * - j8 p0 g8 w10345 l10350 w10359 l10372; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T36
  ·
    have l10401 := L2 (0) (s 0 + q) (by clear * - hs10346; omega) (by clear * - hs10346; omega)
    have l10402 := L2 (0) (s 0 + q - 1) (by clear * - hs10346; omega) (by clear * - hs10346; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w10344 w10345 l10401 l10402; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w10344 w10345 l10401 l10402; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w10344 w10345 l10401 l10402; omega
    have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k5 k6 k8 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 w10344 w10345 l10401 l10402; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k5 k6 k8 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 w10344 w10345 l10401 l10402; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w10344 w10345 l10401 l10402; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w10344 w10345 l10401 l10402; omega
    have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k5 k6 k8 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 w10344 w10345 l10401 l10402; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w10344 w10345 l10401 l10402; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T36
  ·
    have l10403 := L5 (0) (s 0 + q) (by clear * - hs10346; omega) (by clear * - m5 hs10346; omega)
    have l10404 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs10346; omega) (by clear * - hs10346; omega)
    have A10405 := loc2u (s 0 - q)
    have w10406 := Wc (s 0 - q) (s 0) (by ring)
    have w10407 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j8 k2 p1 p2 p3 p4 p8 p0 g1 g3 g4 g8 w10344 w10345 hs10346 l10403 l10404 w10406 w10407 A10405; rcases A10405 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10408 := L6 (0) (s 0 + q) (by clear * - hs10346; omega) (by clear * - m6 hs10346; omega)
    have l10409 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs10346; omega) (by clear * - hs10346; omega)
    have A10410 := loc2t (s 6 + q)
    have w10411 := Wc (s 6) (s 6 + q) (by ring)
    have w10412 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs10413 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) ∨ s 6 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j7 p7 g7 hs10346 w10411 A10410; rcases A10410 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10410
    rcases hs10413 with hs10413 | hs10413 | hs10413
    ·
      have l10414 := L6 (0) (s 6 + q) (by clear * - hs10413; omega) (by clear * - hs10413; omega)
      have l10415 := L6 (0) (s 6 + q - 1) (by clear * - hs10413; omega) (by clear * - hs10413; omega)
      have A10416 := loc2t (s 1 + q)
      have w10417 := Wc (s 1) (s 1 + q) (by ring)
      have w10418 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs10419 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs10346 hs10413; omega
      clear A10416
      have l10420 := L6 (0) (s 1 + q) (by clear * - hs10419; omega) (by clear * - hs10419; omega)
      have l10421 := L6 (0) (s 1 + q - 1) (by clear * - hs10419; omega) (by clear * - hs10419; omega)
      have A10422 := loc2t (s 2 + q)
      have w10423 := Wc (s 2) (s 2 + q) (by ring)
      have w10424 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs10425 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs10413 hs10419; omega
      clear A10422
      have l10426 := L6 (0) (s 2 + q) (by clear * - hs10425; omega) (by clear * - hs10425; omega)
      have l10427 := L6 (0) (s 2 + q - 1) (by clear * - hs10425; omega) (by clear * - hs10425; omega)
      have A10428 := loc2t (s 3 + q)
      have w10429 := Wc (s 3) (s 3 + q) (by ring)
      have w10430 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs10431 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs10413 hs10419; omega
      clear A10428
      have l10432 := L6 (0) (s 3 + q) (by clear * - hs10431; omega) (by clear * - hs10431; omega)
      have l10433 := L6 (0) (s 3 + q - 1) (by clear * - hs10431; omega) (by clear * - hs10431; omega)
      have A10434 := loc2t (s 4 + q)
      have w10435 := Wc (s 4) (s 4 + q) (by ring)
      have w10436 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j3 j4 p3 p4 g3 g4 hs10413 hs10419 w10423 l10426 w10435 A10434; rcases A10434 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l10437 := L8 (0) (s 6 + q) (by clear * - hs10413; omega) (by clear * - hq1 hs10346; omega)
      have l10438 := L7 (0) (s 6 + q - 1) (by clear * - m7 hs10413; omega) (by clear * - hs10413; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w10344 l10408 w10411 l10437; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k5 p1 p2 p3 p4 p5 p0 g1 g3 g4 w10344 w10345 l10408 l10409 w10411 l10437; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w10344 l10408 w10411 l10437; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k5 p1 p2 p3 p4 p5 p0 g1 g3 g4 w10344 w10345 l10408 l10409 w10411 l10437; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k5 p1 p2 p3 p4 p5 p0 g1 g3 g4 w10344 w10345 l10408 l10409 w10411 l10437; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w10344 l10408 w10411 l10437; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w10344 l10408 w10411 l10437; omega
      have e7 : v 7 = 1 := by clear * - j7 p6 p7 p0 g7 w10345 l10409 w10411 w10412 l10437 l10438; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w10344 l10408 w10411 l10437; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T36
    ·
      have l10439 := L8 (0) (s 6 + q) (by clear * - hs10413; omega) (by clear * - hs10413; omega)
      have l10440 := L8 (0) (s 6 + q - 1) (by clear * - hs10413; omega) (by clear * - hs10413; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w10344 l10408 w10411 l10439; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k5 p1 p2 p3 p4 p5 p0 g1 g3 g4 w10344 w10345 l10408 l10409 w10411 l10439; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w10344 l10408 w10411 l10439; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k5 p1 p2 p3 p4 p5 p0 g1 g3 g4 w10344 w10345 l10408 l10409 w10411 l10439; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k5 p1 p2 p3 p4 p5 p0 g1 g3 g4 w10344 w10345 l10408 l10409 w10411 l10439; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w10344 l10408 w10411 l10439; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w10344 l10408 w10411 l10439; omega
      have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w10344 l10408 w10411 l10439; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w10344 l10408 w10411 l10439; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T36
  ·
    have l10441 := L6 (0) (s 0 + q) (by clear * - hs10346; omega) (by clear * - hs10346; omega)
    have l10442 := L6 (0) (s 0 + q - 1) (by clear * - hs10346; omega) (by clear * - hs10346; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w10344 w10345 l10441 l10442; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k5 k6 p1 p2 p3 p4 p5 p6 g1 g3 g4 w10344 w10345 l10441 l10442; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w10344 w10345 l10441 l10442; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k5 k6 p1 p2 p3 p4 p5 p6 g1 g3 g4 w10344 w10345 l10441 l10442; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k5 k6 p1 p2 p3 p4 p5 p6 g1 g3 g4 w10344 w10345 l10441 l10442; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w10344 w10345 l10441 l10442; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w10344 w10345 l10441 l10442; omega
    have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w10344 w10345 l10441 l10442; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w10344 w10345 l10441 l10442; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T36
  ·
    have l10443 := L8 (0) (s 0 + q) (by clear * - hs10346; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast; omega)
    have l10444 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs10346; omega) (by clear * - hs10346; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w10344 l10443; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g7 w10344 w10345 l10443 l10444; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w10344 l10443; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g7 w10344 w10345 l10443 l10444; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g7 w10344 w10345 l10443 l10444; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w10344 l10443; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w10344 l10443; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g7 w10344 w10345 l10443 l10444; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w10344 l10443; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T36
  ·
    have l10445 := L8 (0) (s 0 + q) (by clear * - hs10346; omega) (by clear * - hs10346; omega)
    have l10446 := L8 (0) (s 0 + q - 1) (by clear * - hs10346; omega) (by clear * - hs10346; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w10344 l10445; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 w10344 l10445; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w10344 l10445; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 w10344 l10445; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 w10344 l10445; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w10344 l10445; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w10344 l10445; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 w10344 l10445; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w10344 l10445; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T36

end J9CycleWords
