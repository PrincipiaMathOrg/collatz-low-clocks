import Collatz.Community.Ledger.J8CycleWordsBase

/-!
# `J = 8` cycle words: generated case analysis, part 8

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-++-++++, -+++----, -+++---+, -+++--+-, -+++--++, -+++-+--, -+++-+-+, -+++-++-, -+++-+++, -++++---, -++++--+, -++++-+-, -++++-++, -+++++--, -+++++-+, -++++++-, -+++++++ of the labels `(v 0, …, v 7)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J8CycleWords

set_option maxHeartbeats 4000000

theorem sub4787 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4788 := loc2t (s 0 + q)
  have w4789 := Wc (s 0) (s 0 + q) (by ring)
  have w4790 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4791 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 j0 j1 j2 j3 j4 j5 j6 j7 k3 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g5 g6 g7 w4789 w4790 A4788; rcases A4788 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4788
  have l4792 := L3 (0) (s 0 + q) (by clear * - hs4791; omega) (by clear * - m3 hs4791; omega)
  have l4793 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs4791; omega) (by clear * - hs4791; omega)
  have A4794 := loc2t (s 3 + q)
  have w4795 := Wc (s 3) (s 3 + q) (by ring)
  have w4796 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 j4 j5 j6 j7 p3 p4 p5 p6 p7 p0 g4 g5 g6 g7 w4790 hs4791 l4793 w4795 w4796 A4794; rcases A4794 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4797 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4798 := loc2t (s 1 + q)
  have w4799 := Wc (s 1) (s 1 + q) (by ring)
  have w4800 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4801 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j4 j5 j6 j7 p1 p2 p4 p5 p6 p7 p0 g0 g1 g2 g4 g5 g6 g7 w4799 w4800 A4798; rcases A4798 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4798
  have l4802 := L7 (0) (s 1 + q) (by clear * - hs4801; omega) (by clear * - hs4801; omega)
  have l4803 := L7 (0) (s 1 + q - 1) (by clear * - hs4801; omega) (by clear * - hs4801; omega)
  have A4804 := loc2t (s 2 + q)
  have w4805 := Wc (s 2) (s 2 + q) (by ring)
  have w4806 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 g1 g2 w4800 hs4801 l4803 w4805 A4804; rcases A4804 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4807 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4808 := loc2t (s 0 + q)
  have w4809 := Wc (s 0) (s 0 + q) (by ring)
  have w4810 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4811 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g7 w4809 w4810 A4808; rcases A4808 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4808
  rcases hs4811 with hs4811 | hs4811 | hs4811
  ·
    have l4812 := L4 (0) (s 0 + q) (by clear * - hs4811; omega) (by clear * - m4 hs4811; omega)
    have l4813 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4811; omega) (by clear * - hs4811; omega)
    have A4814 := loc2t (s 1 + q)
    have w4815 := Wc (s 1) (s 1 + q) (by ring)
    have w4816 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4817 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j1 j2 j3 j5 j6 p1 p2 p3 p5 p6 p0 g1 g2 g3 g5 g6 w4809 w4810 hs4811 l4812 l4813 w4815 A4814; rcases A4814 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4814
    have l4818 := L4 (0) (s 1 + q) (by clear * - hs4817; omega) (by clear * - hs4817; omega)
    have l4819 := L4 (0) (s 1 + q - 1) (by clear * - hs4817; omega) (by clear * - hs4817; omega)
    have A4820 := loc2t (s 2 + q)
    have w4821 := Wc (s 2) (s 2 + q) (by ring)
    have w4822 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 hlast j1 j2 j3 j5 j6 p1 p2 p3 p5 p6 p0 g1 g2 g3 g5 g6 w4809 w4810 l4812 l4813 hs4817 w4821 w4822 A4820; rcases A4820 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4823 := L5 (0) (s 0 + q) (by clear * - hs4811; omega) (by clear * - m5 hs4811; omega)
    have l4824 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4811; omega) (by clear * - hs4811; omega)
    have A4825 := loc2t (s 2 + q)
    have w4826 := Wc (s 2) (s 2 + q) (by ring)
    have w4827 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4828 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j1 j2 j6 p1 p2 p6 g1 g2 g6 w4809 hs4811 l4823 w4826 w4827 A4825; rcases A4825 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4825
    have l4829 := L7 (0) (s 2 + q) (by clear * - hs4828; omega) (by clear * - hs4828; omega)
    have l4830 := L7 (0) (s 2 + q - 1) (by clear * - hs4828; omega) (by clear * - hs4828; omega)
    have A4831 := loc2t (s 3 + q)
    have w4832 := Wc (s 3) (s 3 + q) (by ring)
    have w4833 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m2 m3 m4 m5 m6 j1 j2 j3 p1 p2 p3 g1 g2 g3 hs4811 w4827 hs4828 l4830 w4832 A4831; rcases A4831 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4834 := L6 (0) (s 0 + q) (by clear * - hs4811; omega) (by clear * - m6 hs4811; omega)
    have l4835 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4811; omega) (by clear * - hs4811; omega)
    have A4836 := loc2t (s 3 + q)
    have w4837 := Wc (s 3) (s 3 + q) (by ring)
    have w4838 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j4 j5 p4 p5 p0 g0 g4 g5 w4809 w4810 hs4811 l4834 l4835 w4837 A4836; rcases A4836 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4839 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4840 := loc2t (s 0 + q)
  have w4841 := Wc (s 0) (s 0 + q) (by ring)
  have w4842 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4843 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g6 w4841 w4842 A4840; rcases A4840 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4840
  rcases hs4843 with hs4843 | hs4843
  ·
    have l4844 := L4 (0) (s 0 + q) (by clear * - hs4843; omega) (by clear * - m4 hs4843; omega)
    have l4845 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4843; omega) (by clear * - hs4843; omega)
    have A4846 := loc2t (s 1 + q)
    have w4847 := Wc (s 1) (s 1 + q) (by ring)
    have w4848 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4849 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 j1 j2 j3 j5 j7 p1 p2 p3 p5 p7 p0 g1 g2 g3 g5 g7 w4841 w4842 hs4843 l4844 l4845 w4847 w4848 A4846; rcases A4846 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4846
    have l4850 := L4 (0) (s 1 + q) (by clear * - hs4849; omega) (by clear * - hs4849; omega)
    have l4851 := L4 (0) (s 1 + q - 1) (by clear * - hs4849; omega) (by clear * - hs4849; omega)
    have A4852 := loc2t (s 2 + q)
    have w4853 := Wc (s 2) (s 2 + q) (by ring)
    have w4854 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m5 m6 j1 j2 j3 j5 j7 p1 p2 p3 p5 p7 p0 g1 g2 g3 g5 g7 w4841 w4842 hs4843 l4844 l4845 hs4849 w4853 w4854 A4852; rcases A4852 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4855 := L5 (0) (s 0 + q) (by clear * - hs4843; omega) (by clear * - m5 hs4843; omega)
    have l4856 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4843; omega) (by clear * - hs4843; omega)
    have A4857 := loc2t (s 5 + q)
    have w4858 := Wc (s 5) (s 5 + q) (by ring)
    have w4859 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4860 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j7 k4 p1 p2 p3 p4 p7 p0 g1 g2 g3 g7 w4841 w4842 hs4843 l4855 l4856 w4858 A4857; rcases A4857 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4857
    have l4861 := L5 (0) (s 5 + q) (by clear * - hs4860; omega) (by clear * - hs4860; omega)
    have l4862 := L5 (0) (s 5 + q - 1) (by clear * - hs4860; omega) (by clear * - hs4860; omega)
    have A4863 := loc2t (s 1 + q)
    have w4864 := Wc (s 1) (s 1 + q) (by ring)
    have w4865 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4866 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs4843 hs4860; omega
    clear A4863
    have l4867 := L5 (0) (s 1 + q) (by clear * - hs4866; omega) (by clear * - hs4866; omega)
    have l4868 := L5 (0) (s 1 + q - 1) (by clear * - hs4866; omega) (by clear * - hs4866; omega)
    have A4869 := loc2t (s 2 + q)
    have w4870 := Wc (s 2) (s 2 + q) (by ring)
    have w4871 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 hlast j1 j2 p1 p2 g1 g2 w4841 hs4843 l4855 hs4860 w4870 A4869; rcases A4869 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4872 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4873 := loc2t (s 0 + q)
  have w4874 := Wc (s 0) (s 0 + q) (by ring)
  have w4875 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4876 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g6 g7 w4874 w4875 A4873; rcases A4873 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4873
  rcases hs4876 with hs4876 | hs4876
  ·
    have l4877 := L4 (0) (s 0 + q) (by clear * - hs4876; omega) (by clear * - m4 hs4876; omega)
    have l4878 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4876; omega) (by clear * - hs4876; omega)
    have A4879 := loc2t (s 4 + q)
    have w4880 := Wc (s 4) (s 4 + q) (by ring)
    have w4881 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 j1 j2 j3 j5 p1 p2 p3 p4 p5 p0 g1 g2 g3 g5 w4874 w4875 hs4876 l4877 l4878 w4880 w4881 A4879; rcases A4879 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4882 := L5 (0) (s 0 + q) (by clear * - hs4876; omega) (by clear * - m5 hs4876; omega)
    have l4883 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4876; omega) (by clear * - hs4876; omega)
    have A4884 := loc2t (s 4 + q)
    have w4885 := Wc (s 4) (s 4 + q) (by ring)
    have w4886 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4887 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j4 j6 j7 p6 p7 p0 g4 g6 g7 w4875 hs4876 l4883 w4886 A4884; rcases A4884 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4884
    have l4888 := L7 (0) (s 4 + q) (by clear * - hs4887; omega) (by clear * - hs4887; omega)
    have l4889 := L7 (0) (s 4 + q - 1) (by clear * - hs4887; omega) (by clear * - hs4887; omega)
    have A4890 := loc2t (s 5 + q)
    have w4891 := Wc (s 5) (s 5 + q) (by ring)
    have w4892 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 j3 p1 p2 p3 p4 g1 g2 g3 w4874 hs4876 l4882 w4886 hs4887 l4889 w4891 A4890; rcases A4890 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4893 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4894 := loc2t (s 0 + q)
  have w4895 := Wc (s 0) (s 0 + q) (by ring)
  have w4896 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4897 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g5 g7 w4895 w4896 A4894; rcases A4894 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4894
  have l4898 := L4 (0) (s 0 + q) (by clear * - hs4897; omega) (by clear * - m4 hs4897; omega)
  have l4899 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4897; omega) (by clear * - hs4897; omega)
  have A4900 := loc2t (s 1 + q)
  have w4901 := Wc (s 1) (s 1 + q) (by ring)
  have w4902 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4903 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 j1 j2 j3 j6 j7 p2 p3 p6 p7 p0 g1 g2 g3 g6 g7 w4896 hs4897 l4899 w4901 w4902 A4900; rcases A4900 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4900
  have l4904 := L4 (0) (s 1 + q) (by clear * - hs4903; omega) (by clear * - hs4903; omega)
  have l4905 := L4 (0) (s 1 + q - 1) (by clear * - hs4903; omega) (by clear * - hs4903; omega)
  have A4906 := loc2t (s 2 + q)
  have w4907 := Wc (s 2) (s 2 + q) (by ring)
  have w4908 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 m5 m6 j1 j2 j3 j6 j7 p1 p2 p3 p6 p7 p0 g1 g2 g3 g6 g7 w4895 w4896 hs4897 l4898 l4899 hs4903 w4907 w4908 A4906; rcases A4906 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4909 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4910 := loc2t (s 0 + q)
  have w4911 := Wc (s 0) (s 0 + q) (by ring)
  have w4912 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4913 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g5 g7 w4911 w4912 A4910; rcases A4910 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4910
  rcases hs4913 with hs4913 | hs4913
  ·
    have l4914 := L4 (0) (s 0 + q) (by clear * - hs4913; omega) (by clear * - m4 hs4913; omega)
    have l4915 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4913; omega) (by clear * - hs4913; omega)
    have A4916 := loc2t (s 4 + q)
    have w4917 := Wc (s 4) (s 4 + q) (by ring)
    have w4918 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4919 : s 4 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m4 m5 j1 j2 j3 p1 p2 p3 p4 p0 g1 g2 g3 w4911 w4912 hs4913 l4914 l4915 w4917 w4918 A4916; rcases A4916 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4916
    have l4920 := L6 (0) (s 4 + q) (by clear * - hs4919; omega) (by clear * - m6 hs4919; omega)
    have l4921 := L5 (0) (s 4 + q - 1) (by clear * - m5 hs4919; omega) (by clear * - hs4919; omega)
    have A4922 := loc2t (s 1 + q)
    have w4923 := Wc (s 1) (s 1 + q) (by ring)
    have w4924 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4925 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m6 m7 hlast j2 j3 p2 p3 p4 g2 g3 hs4913 w4918 hs4919 l4921 w4923 A4922; rcases A4922 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4922
    have l4926 := L4 (0) (s 1 + q) (by clear * - hs4925; omega) (by clear * - hs4925; omega)
    have l4927 := L4 (0) (s 1 + q - 1) (by clear * - hs4925; omega) (by clear * - hs4925; omega)
    have A4928 := loc2t (s 2 + q)
    have w4929 := Wc (s 2) (s 2 + q) (by ring)
    have w4930 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4931 : s 2 + q = (s 5 + 0 * K) := by clear * - m0 m1 m2 m3 m6 m7 hlast j1 j2 j3 p1 p2 p3 p4 g1 g2 g3 w4911 l4914 w4918 hs4919 l4921 hs4925 w4929 w4930 A4928; rcases A4928 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4928
    have l4932 := L5 (0) (s 2 + q) (by clear * - hs4931; omega) (by clear * - m2 m3 hs4919; omega)
    have l4933 := L4 (0) (s 2 + q - 1) (by clear * - m1 hs4925; omega) (by clear * - hs4931; omega)
    have A4934 := loc2t (s 3 + q)
    have w4935 := Wc (s 3) (s 3 + q) (by ring)
    have w4936 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4937 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - m2 m3 hs4919 hs4931; omega
    clear A4934
    have l4938 := L5 (0) (s 3 + q) (by clear * - hs4937; omega) (by clear * - hs4937; omega)
    have l4939 := L5 (0) (s 3 + q - 1) (by clear * - hs4937; omega) (by clear * - hs4937; omega)
    have A4940 := loc2t (s 5 + q)
    have w4941 := Wc (s 5) (s 5 + q) (by ring)
    have w4942 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4943 : s 5 + q = (s 7 + 0 * K) := by clear * - m2 m3 m6 m7 hlast j1 j2 j3 p1 p2 p3 p4 p5 g1 g2 g3 w4911 hs4913 l4914 w4918 hs4919 l4921 hs4925 hs4931 w4941 w4942 A4940; rcases A4940 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4940
    have l4944 := L7 (0) (s 5 + q) (by clear * - hs4943; omega) (by clear * - m7 hlast hs4943; omega)
    have l4945 := L6 (0) (s 5 + q - 1) (by clear * - hs4919 hs4925; omega) (by clear * - hs4943; omega)
    have A4946 := loc2t (s 6 + q)
    have w4947 := Wc (s 6) (s 6 + q) (by ring)
    have w4948 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m6 m7 hlast j1 j2 j3 p1 p2 p3 p4 p6 g1 g2 g3 w4911 hs4913 l4914 w4917 w4918 hs4919 l4920 l4921 w4947 w4948 A4946; rcases A4946 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4949 := L6 (0) (s 0 + q) (by clear * - hs4913; omega) (by clear * - m6 hs4913; omega)
    have l4950 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4913; omega) (by clear * - hs4913; omega)
    have A4951 := loc2t (s 3 + q)
    have w4952 := Wc (s 3) (s 3 + q) (by ring)
    have w4953 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4954 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j1 j2 j3 p1 p2 p3 g1 g2 g3 w4911 hs4913 l4949 w4952 w4953 A4951; rcases A4951 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4951
    have l4955 := L7 (0) (s 3 + q) (by clear * - hs4954; omega) (by clear * - hs4954; omega)
    have l4956 := L7 (0) (s 3 + q - 1) (by clear * - hs4954; omega) (by clear * - hs4954; omega)
    have A4957 := loc2t (s 1 + q)
    have w4958 := Wc (s 1) (s 1 + q) (by ring)
    have w4959 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4960 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j2 j3 p2 p3 g2 g3 hs4913 w4952 hs4954 l4955 w4958 A4957; rcases A4957 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4957
    have l4961 := L6 (0) (s 1 + q) (by clear * - hs4960; omega) (by clear * - hs4960; omega)
    have l4962 := L6 (0) (s 1 + q - 1) (by clear * - hs4960; omega) (by clear * - hs4960; omega)
    have A4963 := loc2t (s 2 + q)
    have w4964 := Wc (s 2) (s 2 + q) (by ring)
    have w4965 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4966 : s 2 + q = (s 7 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 m5 j1 j2 j3 p1 p2 p3 g1 g2 g3 w4911 hs4913 l4949 w4952 l4955 hs4960 w4964 w4965 A4963; rcases A4963 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4963
    have l4967 := L7 (0) (s 2 + q) (by clear * - hs4966; omega) (by clear * - m2 hs4954; omega)
    have l4968 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs4960; omega) (by clear * - hs4966; omega)
    have A4969 := loc2t (s 4 + q)
    have w4970 := Wc (s 4) (s 4 + q) (by ring)
    have w4971 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4972 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 m5 hs4913 hs4954; omega
    clear A4969
    have l4973 := L7 (0) (s 4 + q) (by clear * - hs4972; omega) (by clear * - hs4972; omega)
    have l4974 := L7 (0) (s 4 + q - 1) (by clear * - hs4972; omega) (by clear * - hs4972; omega)
    have A4975 := loc2t (s 5 + q)
    have w4976 := Wc (s 5) (s 5 + q) (by ring)
    have w4977 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4978 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 m5 hs4913 hs4954; omega
    clear A4975
    have l4979 := L7 (0) (s 5 + q) (by clear * - hs4978; omega) (by clear * - hs4978; omega)
    have l4980 := L7 (0) (s 5 + q - 1) (by clear * - hs4978; omega) (by clear * - hs4978; omega)
    have A4981 := loc2t (s 6 + q)
    have w4982 := Wc (s 6) (s 6 + q) (by ring)
    have w4983 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m4 m5 j1 j2 j3 p1 p2 p3 g1 g2 g3 w4911 hs4913 l4949 w4952 hs4954 l4955 hs4960 w4982 A4981; rcases A4981 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4984 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4985 := loc2t (s 0 + q)
  have w4986 := Wc (s 0) (s 0 + q) (by ring)
  have w4987 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4988 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k4 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g5 g6 w4986 w4987 A4985; rcases A4985 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4985
  have l4989 := L4 (0) (s 0 + q) (by clear * - hs4988; omega) (by clear * - m4 hs4988; omega)
  have l4990 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4988; omega) (by clear * - hs4988; omega)
  have A4991 := loc2t (s 4 + q)
  have w4992 := Wc (s 4) (s 4 + q) (by ring)
  have w4993 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 j1 j2 j3 j6 p1 p2 p3 p4 p6 p0 g1 g2 g3 g6 w4986 w4987 hs4988 l4989 l4990 w4992 w4993 A4991; rcases A4991 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4994 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4995 := loc2t (s 0 + q)
  have w4996 := Wc (s 0) (s 0 + q) (by ring)
  have w4997 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4998 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 k4 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g5 g6 g7 w4996 w4997 A4995; rcases A4995 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4995
  have l4999 := L4 (0) (s 0 + q) (by clear * - hs4998; omega) (by clear * - m4 hs4998; omega)
  have l5000 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4998; omega) (by clear * - hs4998; omega)
  have A5001 := loc2t (s 4 + q)
  have w5002 := Wc (s 4) (s 4 + q) (by ring)
  have w5003 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m3 j5 j6 j7 p4 p5 p6 p7 p0 g5 g6 g7 w4997 hs4998 l5000 w5002 w5003 A5001; rcases A5001 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5004 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A5005 := loc2t (s 0 + q)
  have w5006 := Wc (s 0) (s 0 + q) (by ring)
  have w5007 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k5 k6 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g4 g6 g7 w5006 w5007 A5005; rcases A5005 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5008 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A5009 := loc2t (s 0 + q)
  have w5010 := Wc (s 0) (s 0 + q) (by ring)
  have w5011 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs5012 : s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g4 g7 w5010 w5011 A5009; rcases A5009 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5009
  rcases hs5012 with hs5012 | hs5012
  ·
    have l5013 := L5 (0) (s 0 + q) (by clear * - hs5012; omega) (by clear * - m5 hs5012; omega)
    have l5014 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs5012; omega) (by clear * - hs5012; omega)
    have A5015 := loc2t (s 1 + q)
    have w5016 := Wc (s 1) (s 1 + q) (by ring)
    have w5017 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5018 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j1 j2 j3 j4 j6 p1 p2 p3 p4 p6 p0 g1 g2 g3 g4 g6 w5010 w5011 hs5012 l5013 l5014 w5016 A5015; rcases A5015 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5015
    have l5019 := L5 (0) (s 1 + q) (by clear * - hs5018; omega) (by clear * - hs5018; omega)
    have l5020 := L5 (0) (s 1 + q - 1) (by clear * - hs5018; omega) (by clear * - hs5018; omega)
    have A5021 := loc2t (s 2 + q)
    have w5022 := Wc (s 2) (s 2 + q) (by ring)
    have w5023 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m6 j1 j2 j3 j4 j6 p1 p2 p3 p4 p6 p0 g1 g2 g3 g4 g6 w5010 w5011 hs5012 l5013 l5014 hs5018 w5022 A5021; rcases A5021 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5024 := L6 (0) (s 0 + q) (by clear * - hs5012; omega) (by clear * - m6 hs5012; omega)
    have l5025 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs5012; omega) (by clear * - hs5012; omega)
    have A5026 := loc2t (s 3 + q)
    have w5027 := Wc (s 3) (s 3 + q) (by ring)
    have w5028 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs5029 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j2 p1 p2 p3 g1 g2 w5010 hs5012 l5024 w5028 A5026; rcases A5026 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5026
    have l5030 := L7 (0) (s 3 + q) (by clear * - hs5029; omega) (by clear * - hs5029; omega)
    have l5031 := L7 (0) (s 3 + q - 1) (by clear * - hs5029; omega) (by clear * - hs5029; omega)
    have A5032 := loc2t (s 1 + q)
    have w5033 := Wc (s 1) (s 1 + q) (by ring)
    have w5034 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5035 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j2 j3 p2 p3 g2 g3 hs5012 w5027 l5030 w5033 A5032; rcases A5032 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5032
    have l5036 := L6 (0) (s 1 + q) (by clear * - hs5035; omega) (by clear * - hs5035; omega)
    have l5037 := L6 (0) (s 1 + q - 1) (by clear * - hs5035; omega) (by clear * - hs5035; omega)
    have A5038 := loc2t (s 2 + q)
    have w5039 := Wc (s 2) (s 2 + q) (by ring)
    have w5040 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5041 : s 2 + q = (s 7 + 0 * K) := by clear * - m1 m2 m3 m4 m5 j1 j2 j3 p1 p2 p3 g1 g2 g3 w5010 hs5012 l5024 w5027 hs5029 l5030 hs5035 w5039 w5040 A5038; rcases A5038 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5038
    have l5042 := L7 (0) (s 2 + q) (by clear * - hs5041; omega) (by clear * - m2 hs5029; omega)
    have l5043 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs5035; omega) (by clear * - hs5041; omega)
    have A5044 := loc2t (s 4 + q)
    have w5045 := Wc (s 4) (s 4 + q) (by ring)
    have w5046 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j3 j4 p4 g3 g4 hs5012 w5028 hs5029 l5031 hs5035 w5045 A5044; rcases A5044 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5047 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A5048 := loc2t (s 0 + q)
  have w5049 := Wc (s 0) (s 0 + q) (by ring)
  have w5050 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs5051 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g4 g6 w5049 w5050 A5048; rcases A5048 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5048
  have l5052 := L5 (0) (s 0 + q) (by clear * - hs5051; omega) (by clear * - m5 hs5051; omega)
  have l5053 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs5051; omega) (by clear * - hs5051; omega)
  have A5054 := loc2t (s 1 + q)
  have w5055 := Wc (s 1) (s 1 + q) (by ring)
  have w5056 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs5057 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j2 j3 j4 j7 p2 p3 p4 p7 p0 g2 g3 g4 g7 w5050 hs5051 l5053 w5055 A5054; rcases A5054 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5054
  have l5058 := L5 (0) (s 1 + q) (by clear * - hs5057; omega) (by clear * - hs5057; omega)
  have l5059 := L5 (0) (s 1 + q - 1) (by clear * - hs5057; omega) (by clear * - hs5057; omega)
  have A5060 := loc2t (s 2 + q)
  have w5061 := Wc (s 2) (s 2 + q) (by ring)
  have w5062 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 m4 m6 j1 j2 j3 j4 j7 p1 p2 p3 p4 p7 p0 g1 g2 g3 g4 g7 w5049 w5050 hs5051 l5052 l5053 hs5057 w5061 A5060; rcases A5060 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5063 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A5064 := loc2t (s 0 + q)
  have w5065 := Wc (s 0) (s 0 + q) (by ring)
  have w5066 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs5067 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g4 g6 g7 w5065 w5066 A5064; rcases A5064 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5064
  have l5068 := L5 (0) (s 0 + q) (by clear * - hs5067; omega) (by clear * - m5 hs5067; omega)
  have l5069 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs5067; omega) (by clear * - hs5067; omega)
  have A5070 := loc2t (s 5 + q)
  have w5071 := Wc (s 5) (s 5 + q) (by ring)
  have w5072 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m3 m4 j1 j2 j3 j4 p1 p2 p3 p4 p5 p0 g1 g2 g3 g4 w5065 w5066 hs5067 l5068 l5069 w5071 w5072 A5070; rcases A5070 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5073 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A5074 := loc2t (s 0 + q)
  have w5075 := Wc (s 0) (s 0 + q) (by ring)
  have w5076 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k6 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g4 g5 g7 w5075 w5076 A5074; rcases A5074 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5077 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A5078 := loc2t (s 0 + q)
  have w5079 := Wc (s 0) (s 0 + q) (by ring)
  have w5080 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs5081 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g4 g5 g7 w5079 w5080 A5078; rcases A5078 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5078
  have l5082 := L6 (0) (s 0 + q) (by clear * - hs5081; omega) (by clear * - m6 hs5081; omega)
  have l5083 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs5081; omega) (by clear * - hs5081; omega)
  have A5084 := loc2t (s 1 + q)
  have w5085 := Wc (s 1) (s 1 + q) (by ring)
  have w5086 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs5087 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j2 j3 j4 j5 p2 p3 p4 p5 p0 g2 g3 g4 g5 w5080 hs5081 l5083 w5085 A5084; rcases A5084 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5084
  have l5088 := L6 (0) (s 1 + q) (by clear * - hs5087; omega) (by clear * - hs5087; omega)
  have l5089 := L6 (0) (s 1 + q - 1) (by clear * - hs5087; omega) (by clear * - hs5087; omega)
  have A5090 := loc2t (s 2 + q)
  have w5091 := Wc (s 2) (s 2 + q) (by ring)
  have w5092 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j1 j2 j3 j4 j5 p1 p2 p3 p4 p5 p0 g1 g2 g3 g4 g5 w5079 w5080 hs5081 l5082 l5083 hs5087 w5091 A5090; rcases A5090 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5093 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A5094 := loc2t (s 0 + q)
  have w5095 := Wc (s 0) (s 0 + q) (by ring)
  have w5096 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 j0 j1 j2 j3 j4 j5 j6 j7 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g4 g5 g6 w5095 w5096 A5094; rcases A5094 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5097 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A5098 := loc2t (s 0 + q)
  have w5099 := Wc (s 0) (s 0 + q) (by ring)
  have w5100 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g4 g5 g6 g7 w5099 w5100 A5098; rcases A5098 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J8CycleWords
