import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 11

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+--+-+++, -+--++---, -+--++--+, -+--++-+-, -+--++-++, -+--+++-- of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub6887 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A6888 := loc2t (s 0 + q)
  have w6889 := Wc (s 0) (s 0 + q) (by ring)
  have w6890 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs6891 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 g8 w6889 w6890 A6888; rcases A6888 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A6888
  rcases hs6891 with hs6891 | hs6891 | hs6891
  ·
    have l6892 := L2 (0) (s 0 + q) (by clear * - hs6891; omega) (by clear * - m2 hs6891; omega)
    have l6893 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs6891; omega) (by clear * - hs6891; omega)
    have A6894 := loc2t (s 6 + q)
    have w6895 := Wc (s 6) (s 6 + q) (by ring)
    have w6896 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs6897 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j6 j7 j8 p7 p8 p0 g6 g7 g8 w6890 hs6891 l6893 w6895 w6896 A6894; rcases A6894 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6894
    have l6898 := L0 (1) (s 6 + q) (by clear * - hs6897; omega) (by clear * - hs6897; omega)
    have l6899 := L0 (1) (s 6 + q - 1) (by clear * - hs6897; omega) (by clear * - hs6897; omega)
    have A6900 := loc2t (s 2 + q)
    have w6901 := Wc (s 2) (s 2 + q) (by ring)
    have w6902 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs6903 : s 2 + q = (s 5 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 j3 j6 j7 j8 p2 p3 p6 p7 p8 p0 g3 g6 g7 g8 w6889 w6890 hs6891 l6892 l6893 w6896 hs6897 l6899 w6901 w6902 A6900; rcases A6900 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6900
    have l6904 := L5 (0) (s 2 + q) (by clear * - hs6903; omega) (by clear * - m5 hs6903; omega)
    have l6905 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs6903; omega) (by clear * - hs6903; omega)
    have A6906 := loc2t (s 1 + q)
    have w6907 := Wc (s 1) (s 1 + q) (by ring)
    have w6908 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs6909 : s 1 + q = (s 4 + 0 * K) := by clear * - m1 m2 m3 m5 m6 m7 m8 hlast j3 j6 j7 j8 p1 p3 p7 p8 p0 g3 g6 g7 g8 w6890 l6893 w6896 hs6897 l6899 hs6903 w6907 w6908 A6906; rcases A6906 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6906
    have l6910 := L4 (0) (s 1 + q) (by clear * - hs6909; omega) (by clear * - m1 hs6903; omega)
    have l6911 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs6909; omega) (by clear * - hs6909; omega)
    have A6912 := loc2t (s 4 + q)
    have w6913 := Wc (s 4) (s 4 + q) (by ring)
    have w6914 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m5 m6 m7 m8 hlast j6 j7 j8 p2 p7 p8 p0 g6 g7 g8 w6890 hs6891 l6893 w6896 hs6897 l6899 w6902 hs6903 l6905 hs6909 w6913 A6912; rcases A6912 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6915 := L3 (0) (s 0 + q) (by clear * - hs6891; omega) (by clear * - m3 hs6891; omega)
    have l6916 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs6891; omega) (by clear * - hs6891; omega)
    have A6917 := loc2t (s 3 + q)
    have w6918 := Wc (s 3) (s 3 + q) (by ring)
    have w6919 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs6920 : s 3 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 j0 j4 j5 j6 j7 j8 k5 p3 p4 p5 p6 p7 p8 p0 g4 g6 g7 g8 w6889 w6890 hs6891 l6915 l6916 w6918 w6919 A6917; rcases A6917 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6917
    have l6921 := L5 (0) (s 3 + q) (by clear * - hs6920; omega) (by clear * - m5 hs6920; omega)
    have l6922 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs6920; omega) (by clear * - hs6920; omega)
    have A6923 := loc2t (s 1 + q)
    have w6924 := Wc (s 1) (s 1 + q) (by ring)
    have w6925 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs6926 : s 1 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j0 j2 j4 j5 j6 j7 j8 k5 p1 p2 p4 p5 p6 p7 p8 p0 g2 g4 g6 g7 g8 w6890 hs6891 l6916 hs6920 w6924 w6925 A6923; rcases A6923 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6923
    have l6927 := L4 (0) (s 1 + q) (by clear * - hs6926; omega) (by clear * - m1 m2 hs6920; omega)
    have l6928 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs6891; omega) (by clear * - hs6926; omega)
    have A6929 := loc2t (s 2 + q)
    have w6930 := Wc (s 2) (s 2 + q) (by ring)
    have w6931 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs6932 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - m1 m2 hs6920 hs6926; omega
    clear A6929
    have l6933 := L4 (0) (s 2 + q) (by clear * - hs6932; omega) (by clear * - hs6932; omega)
    have l6934 := L4 (0) (s 2 + q - 1) (by clear * - hs6932; omega) (by clear * - hs6932; omega)
    have A6935 := loc2t (s 4 + q)
    have w6936 := Wc (s 4) (s 4 + q) (by ring)
    have w6937 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs6938 : s 4 + q = (s 7 + 0 * K) := by clear * - m0 m5 m6 m7 m8 hlast j2 j6 j7 j8 p2 p4 p6 p7 p8 p0 g2 g6 g7 g8 w6890 hs6891 l6916 w6918 hs6920 l6921 w6924 hs6926 l6927 hs6932 w6936 w6937 A6935; rcases A6935 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6935
    have l6939 := L7 (0) (s 4 + q) (by clear * - hs6938; omega) (by clear * - m7 hs6938; omega)
    have l6940 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs6938; omega) (by clear * - hs6938; omega)
    have A6941 := loc2t (s 5 + q)
    have w6942 := Wc (s 5) (s 5 + q) (by ring)
    have w6943 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hA m5 m6 m7 m8 hlast j2 j6 j7 j8 p2 p6 p7 p8 p0 g2 g6 g7 g8 w6890 hs6891 l6916 hs6920 hs6926 hs6938 w6942 A6941; rcases A6941 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6944 := L5 (0) (s 0 + q) (by clear * - hs6891; omega) (by clear * - m5 hs6891; omega)
    have l6945 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs6891; omega) (by clear * - hs6891; omega)
    have A6946 := loc2t (s 5 + q)
    have w6947 := Wc (s 5) (s 5 + q) (by ring)
    have w6948 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 j6 j7 j8 p5 p6 p7 p8 p0 g6 g7 g8 w6890 hs6891 l6945 w6947 w6948 A6946; rcases A6946 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub6949 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A6950 := loc2t (s 5 + q)
  have w6951 := Wc (s 5) (s 5 + q) (by ring)
  have w6952 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs6953 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 5 + q ∧ s 5 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j4 j5 j6 j7 j8 p2 p4 p5 p6 p7 p8 p0 g0 g2 g4 g5 g6 g7 g8 w6951 w6952 A6950; rcases A6950 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A6950
  rcases hs6953 with hs6953 | hs6953 | hs6953 | hs6953
  ·
    have l6954 := L6 (0) (s 5 + q) (by clear * - hs6953; omega) (by clear * - hs6953; omega)
    have l6955 := L6 (0) (s 5 + q - 1) (by clear * - hs6953; omega) (by clear * - hs6953; omega)
    have A6956 := loc2t (s 3 + q)
    have w6957 := Wc (s 3) (s 3 + q) (by ring)
    have w6958 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs6959 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j4 j5 p4 p5 g4 g5 w6951 hs6953 l6954 w6957 A6956; rcases A6956 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6956
    have l6960 := L3 (0) (s 3 + q) (by clear * - hs6959; omega) (by clear * - hs6959; omega)
    have l6961 := L3 (0) (s 3 + q - 1) (by clear * - hs6959; omega) (by clear * - hs6959; omega)
    have A6962 := loc2t (s 0 + q)
    have w6963 := Wc (s 0) (s 0 + q) (by ring)
    have w6964 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs6965 : ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) := by clear * - hA m0 m1 m2 m4 m7 m8 hlast hs6953 hs6959; omega
    clear A6962
    have l6966 := L3 (0) (s 0 + q) (by clear * - hs6965; omega) (by clear * - hs6965; omega)
    have l6967 := L3 (0) (s 0 + q - 1) (by clear * - hs6965; omega) (by clear * - hs6965; omega)
    have A6968 := loc2t (s 1 + q)
    have w6969 := Wc (s 1) (s 1 + q) (by ring)
    have w6970 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m7 m8 hlast j0 j2 j3 j7 j8 p1 p2 p3 p7 p8 p0 g0 g2 g3 g7 g8 w6951 hs6953 l6954 hs6959 w6969 w6970 A6968; rcases A6968 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6971 := L1 (1) (s 5 + q) (by clear * - hs6953; omega) (by clear * - m1 hs6953; omega)
    have l6972 := L0 (1) (s 5 + q - 1) (by clear * - m0 hs6953; omega) (by clear * - hs6953; omega)
    have A6973 := loc2t (s 0 + q)
    have w6974 := Wc (s 0) (s 0 + q) (by ring)
    have w6975 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs6976 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m0 m1 m2 m5 m6 m7 m8 hlast j0 j2 j3 j4 j6 j7 j8 k2 k3 p2 p3 p4 p6 p7 p8 p0 g4 g6 g7 g8 w6951 hs6953 l6971 w6974 w6975 A6973; rcases A6973 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6973
    have l6977 := L3 (0) (s 0 + q) (by clear * - hs6976; omega) (by clear * - m3 hs6976; omega)
    have l6978 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs6976; omega) (by clear * - hs6976; omega)
    have A6979 := loc2t (s 1 + q)
    have w6980 := Wc (s 1) (s 1 + q) (by ring)
    have w6981 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m5 j0 j2 j3 j4 j6 j7 j8 k2 k3 p2 p3 p4 p5 p6 p7 p8 p0 g4 g6 g7 g8 w6951 w6952 hs6953 l6971 l6972 hs6976 w6980 A6979; rcases A6979 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6982 := L1 (1) (s 5 + q) (by clear * - hs6953; omega) (by clear * - hs6953; omega)
    have l6983 := L1 (1) (s 5 + q - 1) (by clear * - hs6953; omega) (by clear * - hs6953; omega)
    have A6984 := loc2t (s 0 + q)
    have w6985 := Wc (s 0) (s 0 + q) (by ring)
    have w6986 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs6987 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m0 m2 m5 m6 m7 m8 hlast j0 j2 j3 j4 j6 j7 j8 k2 k3 p2 p3 p4 p6 p7 p8 p0 g4 g6 g7 g8 w6951 hs6953 l6982 w6985 w6986 A6984; rcases A6984 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6984
    have l6988 := L3 (0) (s 0 + q) (by clear * - hs6987; omega) (by clear * - m3 hs6987; omega)
    have l6989 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs6987; omega) (by clear * - hs6987; omega)
    have A6990 := loc2t (s 1 + q)
    have w6991 := Wc (s 1) (s 1 + q) (by ring)
    have w6992 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs6993 : s 1 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m2 j0 j2 j3 j5 j6 j7 j8 k2 k3 p1 p2 p3 p5 p6 p7 p8 p0 g5 g6 g7 g8 w6951 hs6953 l6982 w6985 hs6987 l6988 w6991 w6992 A6990; rcases A6990 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6990
    have l6994 := L4 (0) (s 1 + q) (by clear * - hs6993; omega) (by clear * - hq1 hs6953; omega)
    have l6995 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs6987; omega) (by clear * - hs6993; omega)
    have A6996 := loc2t (s 2 + q)
    have w6997 := Wc (s 2) (s 2 + q) (by ring)
    have w6998 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs6999 : s 2 + q = (s 7 + 0 * K) := by clear * - hq1 m0 m2 m5 j0 j3 j6 j7 j8 k3 p2 p3 p6 p7 p8 p0 g6 g7 g8 w6951 hs6953 l6982 w6985 hs6987 l6988 hs6993 w6997 w6998 A6996; rcases A6996 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6996
    have l7000 := L7 (0) (s 2 + q) (by clear * - hs6999; omega) (by clear * - m7 hs6999; omega)
    have l7001 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs6999; omega) (by clear * - hs6999; omega)
    have A7002 := loc2t (s 3 + q)
    have w7003 := Wc (s 3) (s 3 + q) (by ring)
    have w7004 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m5 m6 m7 m8 hlast j0 j2 j3 j6 j7 j8 k2 k3 p2 p3 p6 p7 p8 p0 g6 g7 g8 w6951 hs6953 l6982 w6985 hs6987 l6988 w7003 w7004 A7002; rcases A7002 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7005 := L2 (1) (s 5 + q) (by clear * - hs6953; omega) (by clear * - hs6953; omega)
    have l7006 := L2 (1) (s 5 + q - 1) (by clear * - hs6953; omega) (by clear * - hs6953; omega)
    have A7007 := loc2t (s 0 + q)
    have w7008 := Wc (s 0) (s 0 + q) (by ring)
    have w7009 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m5 m6 m7 m8 hlast j0 j3 j4 j5 j6 j7 j8 k3 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w6951 hs6953 l7005 w7008 A7007; rcases A7007 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub7026 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs7014 : s 0 + q = (s 2 + 0 * K))
    (hs7023 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w7012 := Wc (s 0) (s 0 + q) (by ring)
  have w7013 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l7017 := L2 (0) (s 0 + q) (by clear * - hs7014; omega) (by clear * - m2 hs7014; omega)
  have l7018 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs7014; omega) (by clear * - hs7014; omega)
  have w7021 := Wc (s 2 - q) (s 2) (by ring)
  have w7022 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l7024 := L0 (0) (s 2 - q) (by clear * - hs7014; omega) (by clear * - m0 hs7014; omega)
  have l7025 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs7014; omega) (by clear * - hs7014; omega)
  have A7027 := loc2t (s 8 + q)
  have w7028 := Wc (s 8) (s 8 + q) (by ring)
  have w7029 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs7030 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j8 g8 hs7014 w7029 A7027; rcases A7027 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7027
  rcases hs7030 with hs7030 | hs7030 | hs7030
  ·
    have l7031 := L0 (1) (s 8 + q) (by clear * - hs7030; omega) (by clear * - hs7030; omega)
    have l7032 := L0 (1) (s 8 + q - 1) (by clear * - hs7030; omega) (by clear * - hs7030; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7028 l7031; omega
    have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w7013 l7018 w7028 l7031; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7028 l7031; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7028 l7031; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g8 w7028 l7031; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g8 w7028 l7031; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7028 l7031; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w7028 l7031; omega
    have e8 : v 8 = 1 := by clear * - j8 g8 w7028 w7029 l7031 l7032; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
  ·
    have l7033 := L1 (1) (s 8 + q) (by clear * - hs7030; omega) (by clear * - m1 hs7030; omega)
    have l7034 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs7030; omega) (by clear * - hs7030; omega)
    have A7035 := loc2u (s 1 - q)
    have w7036 := Wc (s 1 - q) (s 1) (by ring)
    have w7037 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs7038 : s 1 - q = (s 8 - 1 * K) := by clear * - hs7030; omega
    clear A7035
    have l7039 := L8 (-1) (s 1 - q) (by clear * - hs7030; omega) (by clear * - m8 hlast hs7030; omega)
    have l7040 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs7030; omega) (by clear * - hs7030; omega)
    have A7041 := loc2u (s 0 - q)
    have w7042 := Wc (s 0 - q) (s 0) (by ring)
    have w7043 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs7044 : ((s 2 - 1 * K) < s 0 - q ∧ s 0 - q < (s 3 - 1 * K)) ∨ s 0 - q = (s 3 - 1 * K) ∨ ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j3 j6 j7 j8 p3 p6 p7 p8 p0 g3 g6 g7 g8 w7012 hs7014 l7017 w7029 l7034 hs7038 w7042 w7043 A7041; rcases A7041 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7041
    rcases hs7044 with hs7044 | hs7044 | hs7044 | hs7044 | hs7044 | hs7044
    ·
      have l7045 := L2 (-1) (s 0 - q) (by clear * - hs7044; omega) (by clear * - hs7044; omega)
      have l7046 := L2 (-1) (s 0 - q - 1) (by clear * - hs7044; omega) (by clear * - hs7044; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7012 l7017 w7043 l7046; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w7012 w7013 l7017 l7018 w7043 l7046; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7012 l7017 w7043 l7046; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7012 l7017 w7043 l7046; omega
      have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g8 w7012 l7017 w7043 l7046; omega
      have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g8 w7012 l7017 w7043 l7046; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7012 l7017 w7043 l7046; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w7012 l7017 w7043 l7046; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w7012 l7017 w7029 l7034 w7043 l7046; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
    ·
      have l7047 := L3 (-1) (s 0 - q) (by clear * - hs7044; omega) (by clear * - m3 hs7044; omega)
      have l7048 := L2 (-1) (s 0 - q - 1) (by clear * - m2 hs7044; omega) (by clear * - hs7044; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7012 l7017 w7043 l7048; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w7012 w7013 l7017 l7018 w7043 l7048; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7012 l7017 w7043 l7048; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7012 l7017 w7043 l7048; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k6 k7 p4 p5 p6 p7 p8 p0 g4 g5 g8 w7012 l7017 w7042 w7043 l7047 l7048; omega
      have e5 : v 5 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k6 k7 p4 p5 p6 p7 p8 p0 g4 g5 g8 w7012 l7017 w7042 w7043 l7047 l7048; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7012 l7017 w7043 l7048; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w7012 l7017 w7043 l7048; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w7012 l7017 w7029 l7034 w7043 l7048; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
    ·
      have l7049 := L4 (-1) (s 0 - q) (by clear * - hs7044; omega) (by clear * - hs7044; omega)
      have l7050 := L4 (-1) (s 0 - q - 1) (by clear * - hs7044; omega) (by clear * - hs7044; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7042 w7043 l7049 l7050; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w7013 l7018 w7042 w7043 l7049 l7050; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7042 w7043 l7049 l7050; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7042 w7043 l7049 l7050; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w7042 w7043 l7049 l7050; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w7042 w7043 l7049 l7050; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7042 w7043 l7049 l7050; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w7042 w7043 l7049 l7050; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w7029 l7034 w7042 w7043 l7049 l7050; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
    ·
      have l7051 := L6 (-1) (s 0 - q) (by clear * - hs7044; omega) (by clear * - m6 hs7044; omega)
      have l7052 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs7044; omega) (by clear * - hs7044; omega)
      have A7053 := loc2t (s 6 + q)
      have w7054 := Wc (s 6) (s 6 + q) (by ring)
      have w7055 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs7056 : s 6 + q = (s 0 + 1 * K) := by clear * - hs7044; omega
      clear A7053
      have l7057 := L0 (1) (s 6 + q) (by clear * - hs7044; omega) (by clear * - m0 hs7056; omega)
      have l7058 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs7044; omega) (by clear * - hs7044; omega)
      have A7059 := loc2t (s 7 + q)
      have w7060 := Wc (s 7) (s 7 + q) (by ring)
      have w7061 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs7062 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m6 m7 hs7030 hs7044; omega
      clear A7059
      have l7063 := L0 (1) (s 7 + q) (by clear * - hs7062; omega) (by clear * - hs7062; omega)
      have l7064 := L0 (1) (s 7 + q - 1) (by clear * - hs7062; omega) (by clear * - hs7062; omega)
      have A7065 := loc2u (s 3 - q)
      have w7066 := Wc (s 3 - q) (s 3) (by ring)
      have w7067 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs7068 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 j2 j3 p2 p3 g2 g3 hs7014 hs7038 hs7044 w7066 A7065; rcases A7065 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7065
      have l7069 := L0 (0) (s 3 - q) (by clear * - hs7068; omega) (by clear * - hs7068; omega)
      have l7070 := L0 (0) (s 3 - q - 1) (by clear * - hs7068; omega) (by clear * - hs7068; omega)
      have A7071 := loc2u (s 6 - q)
      have w7072 := Wc (s 6 - q) (s 6) (by ring)
      have w7073 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      have hs7074 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 m8 hlast j4 j5 p4 p5 p6 g4 g5 hs7014 hs7038 hs7044 w7066 l7069 w7073 A7071; rcases A7071 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7071
      have l7075 := L1 (0) (s 6 - q) (by clear * - hs7074; omega) (by clear * - hs7074; omega)
      have l7076 := L1 (0) (s 6 - q - 1) (by clear * - hs7074; omega) (by clear * - hs7074; omega)
      have A7077 := loc2t (s 2 + q)
      have w7078 := Wc (s 2) (s 2 + q) (by ring)
      have w7079 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs7080 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hA m2 m3 m4 m5 m7 j1 j7 p1 p2 p7 g1 g7 hs7014 hs7030 w7042 l7051 hs7056 hs7074 w7079 A7077; rcases A7077 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7077
      have l7081 := L8 (0) (s 2 + q) (by clear * - hs7080; omega) (by clear * - hs7080; omega)
      have l7082 := L8 (0) (s 2 + q - 1) (by clear * - hs7080; omega) (by clear * - hs7080; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7012 l7017 w7078 l7081; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w7042 l7051 w7072 l7075; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7012 l7017 w7078 l7081; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7012 l7017 w7078 l7081; omega
      have e4 : v 4 = 1 := by clear * - j4 j5 p4 p5 p6 g4 g5 w7042 l7051 w7066 l7069 w7072 w7073 l7075 l7076; omega
      have e5 : v 5 = 1 := by clear * - j4 j5 p4 p5 p6 g4 g5 w7042 l7051 w7066 l7069 w7072 w7073 l7075 l7076; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7012 l7017 w7078 l7081; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w7012 l7017 w7078 l7081; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w7012 l7017 w7029 l7034 w7078 l7081; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
    ·
      have l7083 := L6 (-1) (s 0 - q) (by clear * - hs7044; omega) (by clear * - hs7044; omega)
      have l7084 := L6 (-1) (s 0 - q - 1) (by clear * - hs7044; omega) (by clear * - hs7044; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7042 w7043 l7083 l7084; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w7013 l7018 w7042 w7043 l7083 l7084; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7042 w7043 l7083 l7084; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7042 w7043 l7083 l7084; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k6 p1 p2 p3 p4 p5 p6 g1 g4 g5 w7042 w7043 l7083 l7084; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k6 p1 p2 p3 p4 p5 p6 g1 g4 g5 w7042 w7043 l7083 l7084; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7042 w7043 l7083 l7084; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w7042 w7043 l7083 l7084; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w7029 l7034 w7042 w7043 l7083 l7084; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
    ·
      have l7085 := L7 (-1) (s 0 - q) (by clear * - hs7044; omega) (by clear * - m0 hs7030; omega)
      have l7086 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs7044; omega) (by clear * - hs7044; omega)
      have A7087 := loc2t (s 2 + q)
      have w7088 := Wc (s 2) (s 2 + q) (by ring)
      have w7089 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs7090 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j1 j8 p1 p2 p8 g1 g8 w7012 hs7014 l7017 hs7044 w7088 w7089 A7087; rcases A7087 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7087
      rcases hs7090 with hs7090 | hs7090
      ·
        have l7091 := L7 (0) (s 2 + q) (by clear * - hs7090; omega) (by clear * - hs7090; omega)
        have l7092 := L7 (0) (s 2 + q - 1) (by clear * - hs7090; omega) (by clear * - hs7090; omega)
        have A7093 := loc2t (s 1 + q)
        have w7094 := Wc (s 1) (s 1 + q) (by ring)
        have w7095 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs7096 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j1 j7 p2 p7 g1 g7 hs7014 hs7030 hs7044 w7089 hs7090 l7092 w7095 A7093; rcases A7093 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A7093
        have l7097 := L7 (0) (s 1 + q) (by clear * - hs7096; omega) (by clear * - hs7096; omega)
        have l7098 := L7 (0) (s 1 + q - 1) (by clear * - hs7096; omega) (by clear * - hs7096; omega)
        have A7099 := loc2t (s 3 + q)
        have w7100 := Wc (s 3) (s 3 + q) (by ring)
        have w7101 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        exfalso; (clear * - m2 m3 m4 m5 m6 j1 j3 j8 p1 p2 p3 p8 g1 g3 g8 w7012 hs7014 l7017 hs7044 w7089 hs7090 l7092 w7100 A7099; rcases A7099 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
      ·
        have l7102 := L8 (0) (s 2 + q) (by clear * - hs7090; omega) (by clear * - hs7090; omega)
        have l7103 := L8 (0) (s 2 + q - 1) (by clear * - hs7090; omega) (by clear * - hs7090; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7012 l7017 w7088 l7102; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w7012 w7013 l7017 l7018 w7088 l7102; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7012 l7017 w7088 l7102; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7012 l7017 w7088 l7102; omega
        have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g8 w7012 l7017 w7088 l7102; omega
        have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g8 w7012 l7017 w7088 l7102; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7012 l7017 w7088 l7102; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w7012 l7017 w7088 l7102; omega
        have e8 : v 8 = 1 := by clear * - j8 g8 w7012 l7017 w7029 l7034 w7088 l7102; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
  ·
    have l7104 := L1 (1) (s 8 + q) (by clear * - hs7030; omega) (by clear * - hs7030; omega)
    have l7105 := L1 (1) (s 8 + q - 1) (by clear * - hs7030; omega) (by clear * - hs7030; omega)
    have A7106 := loc2u (s 0 - q)
    have w7107 := Wc (s 0 - q) (s 0) (by ring)
    have w7108 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs7109 : s 0 - q = (s 7 - 1 * K) := by clear * - hq1 hA m2 m3 m4 m5 m6 j1 j3 j6 j7 j8 p1 p3 p6 p7 p8 p0 g1 g3 g6 g7 g8 w7012 hs7014 l7017 w7029 l7105 w7107 w7108 A7106; rcases A7106 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7106
    have l7110 := L7 (-1) (s 0 - q) (by clear * - hs7109; omega) (by clear * - m0 hs7030; omega)
    have l7111 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs7109; omega) (by clear * - hs7109; omega)
    have A7112 := loc2t (s 2 + q)
    have w7113 := Wc (s 2) (s 2 + q) (by ring)
    have w7114 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs7115 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m0 m2 m3 m4 m5 m6 j1 j8 p1 g1 g8 w7012 hs7014 l7017 w7029 hs7030 l7105 hs7109 w7113 A7112; rcases A7112 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7112
    have l7116 := L7 (0) (s 2 + q) (by clear * - hs7115; omega) (by clear * - hs7115; omega)
    have l7117 := L7 (0) (s 2 + q - 1) (by clear * - hs7115; omega) (by clear * - hs7115; omega)
    have A7118 := loc2t (s 3 + q)
    have w7119 := Wc (s 3) (s 3 + q) (by ring)
    have w7120 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m2 m3 m4 m5 m6 j1 j3 j8 p1 p3 p8 g1 g3 g8 w7012 hs7014 l7017 w7029 l7105 hs7109 hs7115 w7119 A7118; rcases A7118 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub7019 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs7014 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w7012 := Wc (s 0) (s 0 + q) (by ring)
  have w7013 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l7017 := L2 (0) (s 0 + q) (by clear * - hs7014; omega) (by clear * - m2 hs7014; omega)
  have l7018 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs7014; omega) (by clear * - hs7014; omega)
  have A7020 := loc2u (s 2 - q)
  have w7021 := Wc (s 2 - q) (s 2) (by ring)
  have w7022 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs7023 : s 2 - q = (s 0 + 0 * K) := by clear * - hs7014; omega
  clear A7020
  have l7024 := L0 (0) (s 2 - q) (by clear * - hs7014; omega) (by clear * - m0 hs7014; omega)
  have l7025 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs7014; omega) (by clear * - hs7014; omega)
  exact sub7026 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs7014 hs7023

theorem sub7132 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs7014 : s 0 + q = (s 3 + 0 * K))
    (hs7129 : s 3 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w7012 := Wc (s 0) (s 0 + q) (by ring)
  have w7013 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l7123 := L3 (0) (s 0 + q) (by clear * - hs7014; omega) (by clear * - m3 hs7014; omega)
  have l7124 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs7014; omega) (by clear * - hs7014; omega)
  have w7127 := Wc (s 3 - q) (s 3) (by ring)
  have w7128 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l7130 := L0 (0) (s 3 - q) (by clear * - hs7014; omega) (by clear * - m0 hs7014; omega)
  have l7131 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs7014; omega) (by clear * - hs7014; omega)
  have A7133 := loc2t (s 8 + q)
  have w7134 := Wc (s 8) (s 8 + q) (by ring)
  have w7135 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs7136 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j8 p2 p0 g2 g8 w7013 hs7014 l7124 w7135 A7133; rcases A7133 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7133
  rcases hs7136 with hs7136 | hs7136 | hs7136
  ·
    have l7137 := L0 (1) (s 8 + q) (by clear * - hs7136; omega) (by clear * - hs7136; omega)
    have l7138 := L0 (1) (s 8 + q - 1) (by clear * - hs7136; omega) (by clear * - hs7136; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7134 l7137; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g8 w7134 l7137; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7134 l7137; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7134 l7137; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g8 w7013 l7124 w7134 l7137; omega
    have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g8 w7013 l7124 w7134 l7137; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7134 l7137; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w7134 l7137; omega
    have e8 : v 8 = 1 := by clear * - j8 g8 w7134 w7135 l7137 l7138; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
  ·
    have l7139 := L1 (1) (s 8 + q) (by clear * - hs7136; omega) (by clear * - m1 hs7136; omega)
    have l7140 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs7136; omega) (by clear * - hs7136; omega)
    have A7141 := loc2u (s 1 - q)
    have w7142 := Wc (s 1 - q) (s 1) (by ring)
    have w7143 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs7144 : s 1 - q = (s 8 - 1 * K) := by clear * - hs7136; omega
    clear A7141
    have l7145 := L8 (-1) (s 1 - q) (by clear * - hs7136; omega) (by clear * - m8 hlast hs7144; omega)
    have l7146 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs7136; omega) (by clear * - hs7136; omega)
    have A7147 := loc2u (s 2 - q)
    have w7148 := Wc (s 2 - q) (s 2) (by ring)
    have w7149 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs7150 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by clear * - m1 m2 hs7014 hs7136; omega
    clear A7147
    have l7151 := L8 (-1) (s 2 - q) (by clear * - hs7150; omega) (by clear * - hs7150; omega)
    have l7152 := L8 (-1) (s 2 - q - 1) (by clear * - hs7150; omega) (by clear * - hs7150; omega)
    have A7153 := loc2t (s 1 + q)
    have w7154 := Wc (s 1) (s 1 + q) (by ring)
    have w7155 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs7156 : s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j2 j3 j4 j5 j8 p1 p2 p3 p4 p5 p8 p0 g2 g3 g4 g5 g8 w7012 w7013 hs7014 l7123 l7124 hs7144 w7154 w7155 A7153; rcases A7153 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7153
    rcases hs7156 with hs7156 | hs7156 | hs7156 | hs7156
    ·
      have l7157 := L4 (0) (s 1 + q) (by clear * - hs7156; omega) (by clear * - m4 hs7156; omega)
      have l7158 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs7014; omega) (by clear * - hs7156; omega)
      have A7159 := loc2t (s 4 + q)
      have w7160 := Wc (s 4) (s 4 + q) (by ring)
      have w7161 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs7162 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 j0 j4 j5 j6 j7 j8 k6 k7 p4 p5 p6 p7 p8 p0 g4 g5 g8 w7012 hs7014 l7123 hs7136 hs7156 w7161 A7159; rcases A7159 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7159
      have l7163 := L0 (1) (s 4 + q) (by clear * - hs7162; omega) (by clear * - hs7162; omega)
      have l7164 := L0 (1) (s 4 + q - 1) (by clear * - hs7162; omega) (by clear * - hs7162; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p2 g0 g2 w7013 l7124 w7154 l7157 w7160 l7163; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w7154 l7157 w7160 l7163; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p0 g2 w7013 l7124 w7134 l7139; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p2 g2 g3 w7013 l7124 w7154 l7157 w7160 l7163; omega
      have e4 : v 4 = 1 := by clear * - j4 p4 g4 w7012 l7123 w7160 l7163; omega
      have e5 : v 5 = 1 := by clear * - j0 j2 j5 j6 j7 j8 k6 k7 p2 p5 p6 p7 p8 p0 g2 g5 g8 w7013 l7124 w7154 l7157 w7160 l7163; omega
      have e6 : v 6 = -1 := by clear * - j0 j2 k6 p2 g2 g6 w7013 l7124 w7154 l7157 w7160 l7163; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p2 g2 g7 w7013 l7124 w7154 l7157 w7160 l7163; omega
      have e8 : v 8 = 1 := by clear * - j2 j8 p2 p0 g2 g8 w7013 l7124 w7135 l7140 w7154 l7157 w7160 l7163; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
    ·
      have l7165 := L4 (0) (s 1 + q) (by clear * - hs7156; omega) (by clear * - hs7156; omega)
      have l7166 := L4 (0) (s 1 + q - 1) (by clear * - hs7156; omega) (by clear * - hs7156; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w7013 l7124 w7154 w7155 l7165 l7166; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w7154 w7155 l7165 l7166; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p0 g2 w7013 l7124 w7134 l7139; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w7013 l7124 w7154 w7155 l7165 l7166; omega
      have e4 : v 4 = 1 := by clear * - j4 p1 p4 g4 w7012 l7123 w7155 l7166; omega
      have e5 : v 5 = 1 := by clear * - j0 j2 j5 j6 j7 j8 k6 k7 p1 p2 p5 p6 p7 p8 p0 g2 g5 g8 w7013 l7124 w7154 w7155 l7165 l7166; omega
      have e6 : v 6 = -1 := by clear * - j0 j2 k6 p1 p2 g2 g6 w7013 l7124 w7154 w7155 l7165 l7166; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w7013 l7124 w7154 w7155 l7165 l7166; omega
      have e8 : v 8 = 1 := by clear * - j2 j8 p1 p2 p0 g2 g8 w7013 l7124 w7135 l7140 w7154 w7155 l7165 l7166; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
    ·
      have l7167 := L5 (0) (s 1 + q) (by clear * - hs7156; omega) (by clear * - m5 hs7156; omega)
      have l7168 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs7156; omega) (by clear * - hs7156; omega)
      have A7169 := loc2t (s 3 + q)
      have w7170 := Wc (s 3) (s 3 + q) (by ring)
      have w7171 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs7172 : s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 p8 g2 g3 g4 g5 g7 hs7014 w7134 w7135 hs7136 l7139 l7140 w7155 hs7156 l7168 w7170 A7169; rcases A7169 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7169
      rcases hs7172 with hs7172 | hs7172
      ·
        have l7173 := L7 (0) (s 3 + q) (by clear * - hs7172; omega) (by clear * - m7 hs7172; omega)
        have l7174 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs7172; omega) (by clear * - hs7172; omega)
        have A7175 := loc2t (s 5 + q)
        have w7176 := Wc (s 5) (s 5 + q) (by ring)
        have w7177 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        exfalso; (clear * - hA m1 m2 m4 m5 m7 j4 j5 p4 p5 g4 g5 w7012 hs7014 l7123 hs7136 hs7156 hs7172 w7176 w7177 A7175; rcases A7175 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
      ·
        have l7178 := L7 (0) (s 3 + q) (by clear * - hs7172; omega) (by clear * - hs7172; omega)
        have l7179 := L7 (0) (s 3 + q - 1) (by clear * - hs7172; omega) (by clear * - hs7172; omega)
        have e0 : v 0 = -1 := by clear * - j0 j4 p1 p3 p4 g0 g4 w7013 l7124 w7155 l7168 w7170 w7171 l7178 l7179; omega
        have e1 : v 1 = 1 := by clear * - j1 j4 p3 p4 p0 g1 g4 w7013 l7124 w7134 l7139 w7155 l7168 w7170 w7171 l7178 l7179; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p0 g2 w7013 l7124 w7134 l7139; omega
        have e3 : v 3 = -1 := by clear * - j3 g3 w7170 w7171 l7178 l7179; omega
        have e4 : v 4 = 1 := by clear * - j4 p1 p4 g4 w7012 l7123 w7155 l7168; omega
        have e5 : v 5 = 1 := by clear * - j4 j5 p3 p4 p5 p0 g4 g5 w7013 l7124 w7134 l7139 w7154 l7167 w7170 w7171 l7178 l7179; omega
        have e6 : v 6 = -1 := by clear * - j0 j4 k6 p1 p3 p4 g4 g6 w7013 l7124 w7155 l7168 w7170 w7171 l7178 l7179; omega
        have e7 : v 7 = -1 := by clear * - j0 j4 k7 p1 p3 p4 g4 g7 w7013 l7124 w7155 l7168 w7170 w7171 l7178 l7179; omega
        have e8 : v 8 = 1 := by clear * - j8 p3 p8 p0 g8 w7013 l7124 w7171 l7179; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
    ·
      have l7180 := L6 (0) (s 1 + q) (by clear * - hs7156; omega) (by clear * - hs7156; omega)
      have l7181 := L6 (0) (s 1 + q - 1) (by clear * - hs7156; omega) (by clear * - hs7156; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w7013 l7124 w7154 w7155 l7180 l7181; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w7154 w7155 l7180 l7181; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p0 g2 w7013 l7124 w7134 l7139; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w7013 l7124 w7154 w7155 l7180 l7181; omega
      have e4 : v 4 = 1 := by clear * - j0 j2 j4 j5 j6 k6 p1 p2 p4 p5 p6 g2 g4 g5 w7012 w7013 l7123 l7124 w7154 w7155 l7180 l7181; omega
      have e5 : v 5 = 1 := by clear * - j0 j2 j4 j5 j6 k6 p1 p2 p4 p5 p6 g2 g4 g5 w7012 w7013 l7123 l7124 w7154 w7155 l7180 l7181; omega
      have e6 : v 6 = -1 := by clear * - j0 j2 k6 p1 p2 g2 g6 w7013 l7124 w7154 w7155 l7180 l7181; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w7013 l7124 w7154 w7155 l7180 l7181; omega
      have e8 : v 8 = 1 := by clear * - j2 j8 p1 p2 p0 g2 g8 w7013 l7124 w7135 l7140 w7154 w7155 l7180 l7181; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
  ·
    have l7182 := L2 (1) (s 8 + q) (by clear * - hs7136; omega) (by clear * - hs7136; omega)
    have l7183 := L2 (1) (s 8 + q - 1) (by clear * - hs7136; omega) (by clear * - hs7136; omega)
    have A7184 := loc2u (s 0 - q)
    have w7185 := Wc (s 0 - q) (s 0) (by ring)
    have w7186 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs7187 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) := by clear * - hq1 m0 m1 m3 m4 m5 m6 j3 j4 j5 j8 p3 p4 p5 p8 p0 g3 g4 g5 g8 w7012 hs7014 l7123 w7135 hs7136 l7183 w7185 w7186 A7184; rcases A7184 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7184
    rcases hs7187 with hs7187 | hs7187 | hs7187 | hs7187
    ·
      have l7188 := L4 (-1) (s 0 - q) (by clear * - hs7187; omega) (by clear * - hs7187; omega)
      have l7189 := L4 (-1) (s 0 - q - 1) (by clear * - hs7187; omega) (by clear * - hs7187; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7185 w7186 l7188 l7189; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w7185 w7186 l7188 l7189; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7185 w7186 l7188 l7189; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7185 w7186 l7188 l7189; omega
      have e4 : v 4 = 1 := by clear * - j4 p4 g4 w7012 l7123 w7185 l7188; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w7185 w7186 l7188 l7189; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7185 w7186 l7188 l7189; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w7185 w7186 l7188 l7189; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w7013 l7124 w7135 l7183; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
    ·
      have l7190 := L6 (-1) (s 0 - q) (by clear * - hs7187; omega) (by clear * - m6 hs7187; omega)
      have l7191 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs7187; omega) (by clear * - hs7187; omega)
      have e0 : v 0 = -1 := by clear * - j0 j7 p7 p8 g0 g7 w7013 l7124 w7135 l7183 w7185 l7190; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j7 k2 p1 p2 p7 p8 g1 g7 w7013 l7124 w7135 l7183 w7185 l7190; omega
      have e2 : v 2 = -1 := by clear * - j0 j7 k2 p7 p8 g2 g7 w7013 l7124 w7135 l7183 w7185 l7190; omega
      have e3 : v 3 = -1 := by clear * - j0 j7 k3 p7 p8 g3 g7 w7013 l7124 w7135 l7183 w7185 l7190; omega
      have e4 : v 4 = 1 := by clear * - j4 j5 j7 p4 p5 p7 p8 g4 g5 g7 w7012 w7013 l7123 l7124 w7135 l7183 w7185 w7186 l7190 l7191; omega
      have e5 : v 5 = 1 := by clear * - j4 j5 j7 p4 p5 p7 p8 g4 g5 g7 w7012 w7013 l7123 l7124 w7135 l7183 w7185 w7186 l7190 l7191; omega
      have e6 : v 6 = -1 := by clear * - j0 j7 k6 p7 p8 g6 g7 w7013 l7124 w7135 l7183 w7185 l7190; omega
      have e7 : v 7 = -1 := by clear * - j0 j7 k7 p7 p8 g7 w7013 l7124 w7135 l7183 w7185 l7190; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w7013 l7124 w7135 l7183; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
    ·
      have l7192 := L6 (-1) (s 0 - q) (by clear * - hs7187; omega) (by clear * - hs7187; omega)
      have l7193 := L6 (-1) (s 0 - q - 1) (by clear * - hs7187; omega) (by clear * - hs7187; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7185 w7186 l7192 l7193; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k6 p1 p2 p3 p4 p5 p6 g1 g4 g5 w7185 w7186 l7192 l7193; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7185 w7186 l7192 l7193; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7185 w7186 l7192 l7193; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 k6 p4 p5 p6 g4 g5 w7012 l7123 w7185 w7186 l7192 l7193; omega
      have e5 : v 5 = 1 := by clear * - j0 j4 j5 j6 k6 p4 p5 p6 g4 g5 w7012 l7123 w7185 w7186 l7192 l7193; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7185 w7186 l7192 l7193; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w7185 w7186 l7192 l7193; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w7013 l7124 w7135 l7183; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
    ·
      have l7194 := L7 (-1) (s 0 - q) (by clear * - hs7187; omega) (by clear * - m0 m1 hs7136; omega)
      have l7195 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs7187; omega) (by clear * - hs7187; omega)
      have A7196 := loc2t (s 3 + q)
      have w7197 := Wc (s 3) (s 3 + q) (by ring)
      have w7198 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs7199 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m3 m4 m5 m6 j3 j8 p3 g3 g8 hs7014 w7135 hs7136 l7183 hs7187 w7197 A7196; rcases A7196 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7196
      have l7200 := L7 (0) (s 3 + q) (by clear * - hs7199; omega) (by clear * - hs7199; omega)
      have l7201 := L7 (0) (s 3 + q - 1) (by clear * - hs7199; omega) (by clear * - hs7199; omega)
      have A7202 := loc2t (s 1 + q)
      have w7203 := Wc (s 1) (s 1 + q) (by ring)
      have w7204 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs7205 : s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m3 m4 m5 m6 j2 j3 j4 j5 p1 p2 p3 p4 p5 g2 g3 g4 g5 w7012 hs7014 l7123 hs7136 hs7187 w7197 l7200 w7203 w7204 A7202; rcases A7202 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7202
      rcases hs7205 with hs7205 | hs7205 | hs7205 | hs7205
      ·
        have l7206 := L4 (0) (s 1 + q) (by clear * - hs7205; omega) (by clear * - m4 hs7205; omega)
        have l7207 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs7014; omega) (by clear * - hs7205; omega)
        have A7208 := loc2t (s 6 + q)
        have w7209 := Wc (s 6) (s 6 + q) (by ring)
        have w7210 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        have hs7211 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - m0 m1 m4 m5 m6 j6 j7 p7 g6 g7 hs7014 hs7136 hs7187 hs7199 hs7205 w7210 A7208; rcases A7208 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A7208
        have l7212 := L8 (0) (s 6 + q) (by clear * - hs7211; omega) (by clear * - hs7211; omega)
        have l7213 := L8 (0) (s 6 + q - 1) (by clear * - hs7211; omega) (by clear * - hs7211; omega)
        have A7214 := loc2t (s 7 + q)
        have w7215 := Wc (s 7) (s 7 + q) (by ring)
        have w7216 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs7217 : s 7 + q = (s 0 + 1 * K) := by clear * - hs7187; omega
        clear A7214
        have l7218 := L0 (1) (s 7 + q) (by clear * - hs7187; omega) (by clear * - m0 hs7187; omega)
        have l7219 := L8 (0) (s 7 + q - 1) (by clear * - m6 hs7211; omega) (by clear * - hs7187; omega)
        have A7220 := loc2u (s 1 - q)
        have w7221 := Wc (s 1 - q) (s 1) (by ring)
        have w7222 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        exfalso; (clear * - m0 m1 m4 m5 m6 j2 j6 j7 p2 p7 p0 g2 g6 g7 w7013 hs7014 l7124 hs7136 hs7187 hs7205 w7210 l7213 w7221 A7220; rcases A7220 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
      ·
        have l7223 := L4 (0) (s 1 + q) (by clear * - hs7205; omega) (by clear * - hs7205; omega)
        have l7224 := L4 (0) (s 1 + q - 1) (by clear * - hs7205; omega) (by clear * - hs7205; omega)
        have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w7013 l7124 w7203 w7204 l7223 l7224; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w7203 w7204 l7223 l7224; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w7013 l7124 w7203 w7204 l7223 l7224; omega
        have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w7013 l7124 w7203 w7204 l7223 l7224; omega
        have e4 : v 4 = 1 := by clear * - j4 p1 p4 g4 w7012 l7123 w7204 l7224; omega
        have e5 : v 5 = 1 := by clear * - j0 j2 j3 j5 j6 j7 k6 k7 p1 p2 p3 p5 p6 p7 g2 g3 g5 w7013 l7124 w7197 l7200 w7203 w7204 l7223 l7224; omega
        have e6 : v 6 = -1 := by clear * - j0 j2 k6 p1 p2 g2 g6 w7013 l7124 w7203 w7204 l7223 l7224; omega
        have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w7013 l7124 w7203 w7204 l7223 l7224; omega
        have e8 : v 8 = 1 := by clear * - j8 p0 g8 w7013 l7124 w7135 l7183; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
      ·
        have l7225 := L5 (0) (s 1 + q) (by clear * - hs7205; omega) (by clear * - m5 hs7205; omega)
        have l7226 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs7205; omega) (by clear * - hs7205; omega)
        have e0 : v 0 = -1 := by clear * - j0 j4 p1 p4 p8 g0 g4 w7013 l7124 w7135 l7183 w7197 l7200 w7204 l7226; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j4 k2 p1 p2 p4 p8 g1 g4 w7013 l7124 w7135 l7183 w7197 l7200 w7204 l7226; omega
        have e2 : v 2 = -1 := by clear * - j0 j4 k2 p1 p4 p8 g2 g4 w7013 l7124 w7135 l7183 w7197 l7200 w7204 l7226; omega
        have e3 : v 3 = -1 := by clear * - j3 p3 p8 g3 w7135 l7183 w7197 l7200; omega
        have e4 : v 4 = 1 := by clear * - j4 p1 p4 g4 w7012 l7123 w7204 l7226; omega
        have e5 : v 5 = 1 := by clear * - j0 j2 j4 j5 k2 p1 p2 p4 p5 p8 g4 g5 w7013 l7124 w7135 l7183 w7197 l7200 w7203 w7204 l7225 l7226; omega
        have e6 : v 6 = -1 := by clear * - j0 j4 k6 p1 p4 p8 g4 g6 w7013 l7124 w7135 l7183 w7197 l7200 w7204 l7226; omega
        have e7 : v 7 = -1 := by clear * - j0 j4 k7 p1 p4 p8 g4 g7 w7013 l7124 w7135 l7183 w7197 l7200 w7204 l7226; omega
        have e8 : v 8 = 1 := by clear * - j8 p0 g8 w7013 l7124 w7135 l7183; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
      ·
        have l7227 := L6 (0) (s 1 + q) (by clear * - hs7205; omega) (by clear * - hs7205; omega)
        have l7228 := L6 (0) (s 1 + q - 1) (by clear * - hs7205; omega) (by clear * - hs7205; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w7186 l7195 w7204 l7228; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w7203 w7204 l7227 l7228; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w7186 l7195 w7204 l7228; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w7186 l7195 w7204 l7228; omega
        have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 k6 p1 p4 p5 p6 p8 g4 g5 w7013 l7124 w7135 l7183 w7197 l7200 w7204 l7228; omega
        have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 k3 k6 p1 p3 p4 p5 p6 g4 g5 w7013 l7124 w7186 l7195 w7204 l7228; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w7186 l7195 w7204 l7228; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w7186 l7195 w7204 l7228; omega
        have e8 : v 8 = 1 := by clear * - j8 p0 g8 w7013 l7124 w7135 l7183; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25

theorem sub7125 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs7014 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w7012 := Wc (s 0) (s 0 + q) (by ring)
  have w7013 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l7123 := L3 (0) (s 0 + q) (by clear * - hs7014; omega) (by clear * - m3 hs7014; omega)
  have l7124 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs7014; omega) (by clear * - hs7014; omega)
  have A7126 := loc2u (s 3 - q)
  have w7127 := Wc (s 3 - q) (s 3) (by ring)
  have w7128 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs7129 : s 3 - q = (s 0 + 0 * K) := by clear * - hs7014; omega
  clear A7126
  have l7130 := L0 (0) (s 3 - q) (by clear * - hs7014; omega) (by clear * - m0 hs7014; omega)
  have l7131 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs7014; omega) (by clear * - hs7014; omega)
  exact sub7132 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs7014 hs7129

theorem sub7010 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A7011 := loc2t (s 0 + q)
  have w7012 := Wc (s 0) (s 0 + q) (by ring)
  have w7013 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs7014 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g8 w7012 w7013 A7011; rcases A7011 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7011
  rcases hs7014 with hs7014 | hs7014 | hs7014 | hs7014 | hs7014 | hs7014 | hs7014 | hs7014 | hs7014
  ·
    have l7015 := L0 (0) (s 0 + q) (by clear * - hs7014; omega) (by clear * - hs7014; omega)
    have l7016 := L0 (0) (s 0 + q - 1) (by clear * - hs7014; omega) (by clear * - hs7014; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w7013 l7016; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g8 w7013 l7016; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7013 l7016; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7013 l7016; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g8 w7013 l7016; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g8 w7013 l7016; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7013 l7016; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w7013 l7016; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g8 w7013 l7016; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
  ·
    have l7017 := L2 (0) (s 0 + q) (by clear * - hs7014; omega) (by clear * - m2 hs7014; omega)
    have l7018 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs7014; omega) (by clear * - hs7014; omega)
    exact sub7019 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs7014
  ·
    have l7121 := L2 (0) (s 0 + q) (by clear * - hs7014; omega) (by clear * - hs7014; omega)
    have l7122 := L2 (0) (s 0 + q - 1) (by clear * - hs7014; omega) (by clear * - hs7014; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w7012 w7013 l7121 l7122; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w7012 w7013 l7121 l7122; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7012 w7013 l7121 l7122; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7012 w7013 l7121 l7122; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g8 w7012 w7013 l7121 l7122; omega
    have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g8 w7012 w7013 l7121 l7122; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7012 w7013 l7121 l7122; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w7012 w7013 l7121 l7122; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g8 w7012 w7013 l7121 l7122; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
  ·
    have l7123 := L3 (0) (s 0 + q) (by clear * - hs7014; omega) (by clear * - m3 hs7014; omega)
    have l7124 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs7014; omega) (by clear * - hs7014; omega)
    exact sub7125 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs7014
  ·
    have l7229 := L4 (0) (s 0 + q) (by clear * - hs7014; omega) (by clear * - hs7014; omega)
    have l7230 := L4 (0) (s 0 + q - 1) (by clear * - hs7014; omega) (by clear * - hs7014; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w7012 w7013 l7229 l7230; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w7012 w7013 l7229 l7230; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7012 w7013 l7229 l7230; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7012 w7013 l7229 l7230; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w7012 w7013 l7229 l7230; omega
    have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w7012 w7013 l7229 l7230; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7012 w7013 l7229 l7230; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w7012 w7013 l7229 l7230; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w7012 w7013 l7229 l7230; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
  ·
    have l7231 := L6 (0) (s 0 + q) (by clear * - hs7014; omega) (by clear * - m6 hs7014; omega)
    have l7232 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs7014; omega) (by clear * - hs7014; omega)
    have A7233 := loc2u (s 0 - q)
    have w7234 := Wc (s 0 - q) (s 0) (by ring)
    have w7235 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs7236 : ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j7 p7 g0 g7 w7012 hs7014 l7231 w7235 A7233; rcases A7233 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7233
    rcases hs7236 with hs7236 | hs7236 | hs7236
    ·
      have l7237 := L6 (-1) (s 0 - q) (by clear * - hs7236; omega) (by clear * - hs7236; omega)
      have l7238 := L6 (-1) (s 0 - q - 1) (by clear * - hs7236; omega) (by clear * - hs7236; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7012 l7231 w7235 l7238; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w7012 w7013 l7231 l7232 w7235 l7238; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7012 l7231 w7235 l7238; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7012 l7231 w7235 l7238; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w7012 w7013 l7231 l7232 w7235 l7238; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w7012 w7013 l7231 l7232 w7235 l7238; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7012 l7231 w7235 l7238; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w7012 l7231 w7235 l7238; omega
      have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w7012 l7231 w7235 l7238; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
    ·
      have l7239 := L7 (-1) (s 0 - q) (by clear * - hs7236; omega) (by clear * - m7 hs7236; omega)
      have l7240 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs7236; omega) (by clear * - hs7236; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7012 l7231 w7235 l7240; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w7012 w7013 l7231 l7232 w7235 l7240; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7012 l7231 w7235 l7240; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7012 l7231 w7235 l7240; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w7012 w7013 l7231 l7232 w7235 l7240; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w7012 w7013 l7231 l7232 w7235 l7240; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7012 l7231 w7235 l7240; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w7012 l7231 w7235 l7240; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 p0 g8 w7012 l7231 w7234 w7235 l7239 l7240; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
    ·
      have l7241 := L8 (-1) (s 0 - q) (by clear * - hs7236; omega) (by clear * - hs7236; omega)
      have l7242 := L8 (-1) (s 0 - q - 1) (by clear * - hs7236; omega) (by clear * - hs7236; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7234 l7241; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 p0 g1 g4 g5 w7013 l7232 w7234 l7241; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7234 l7241; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7234 l7241; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 p0 g1 g4 g5 w7013 l7232 w7234 l7241; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 p0 g1 g4 g5 w7013 l7232 w7234 l7241; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7234 l7241; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w7234 l7241; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g8 w7234 l7241; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
  ·
    have l7243 := L6 (0) (s 0 + q) (by clear * - hs7014; omega) (by clear * - hs7014; omega)
    have l7244 := L6 (0) (s 0 + q - 1) (by clear * - hs7014; omega) (by clear * - hs7014; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w7012 w7013 l7243 l7244; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k6 p1 p2 p3 p4 p5 p6 g1 g4 g5 w7012 w7013 l7243 l7244; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7012 w7013 l7243 l7244; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7012 w7013 l7243 l7244; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k6 p1 p2 p3 p4 p5 p6 g1 g4 g5 w7012 w7013 l7243 l7244; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k6 p1 p2 p3 p4 p5 p6 g1 g4 g5 w7012 w7013 l7243 l7244; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7012 w7013 l7243 l7244; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w7012 w7013 l7243 l7244; omega
    have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w7012 w7013 l7243 l7244; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
  ·
    have l7245 := L7 (0) (s 0 + q) (by clear * - hs7014; omega) (by clear * - m7 hs7014; omega)
    have l7246 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs7014; omega) (by clear * - hs7014; omega)
    have A7247 := loc2t (s 6 + q)
    have w7248 := Wc (s 6) (s 6 + q) (by ring)
    have w7249 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs7250 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j6 j7 p7 g6 g7 hs7014 w7249 A7247; rcases A7247 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7247
    have l7251 := L8 (0) (s 6 + q) (by clear * - hs7250; omega) (by clear * - hs7250; omega)
    have l7252 := L8 (0) (s 6 + q - 1) (by clear * - hs7250; omega) (by clear * - hs7250; omega)
    have A7253 := loc2t (s 3 + q)
    have w7254 := Wc (s 3) (s 3 + q) (by ring)
    have w7255 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs7256 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j4 j5 p4 p5 p6 g4 g5 hs7014 w7249 hs7250 l7252 w7254 A7253; rcases A7253 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7253
    have l7257 := L7 (0) (s 3 + q) (by clear * - hs7256; omega) (by clear * - hs7256; omega)
    have l7258 := L7 (0) (s 3 + q - 1) (by clear * - hs7256; omega) (by clear * - hs7256; omega)
    have A7259 := loc2t (s 1 + q)
    have w7260 := Wc (s 1) (s 1 + q) (by ring)
    have w7261 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 j2 j3 p2 p3 g2 g3 hs7014 hs7250 w7254 hs7256 l7257 w7260 A7259; rcases A7259 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7262 := L8 (0) (s 0 + q) (by clear * - hs7014; omega) (by clear * - hs7014; omega)
    have l7263 := L8 (0) (s 0 + q - 1) (by clear * - hs7014; omega) (by clear * - hs7014; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7012 l7262; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g8 w7012 l7262; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7012 l7262; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7012 l7262; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g8 w7012 l7262; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g8 w7012 l7262; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7012 l7262; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w7012 l7262; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g8 w7012 l7262; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T25
theorem sub7264 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A7265 := loc2t (s 0 + q)
  have w7266 := Wc (s 0) (s 0 + q) (by ring)
  have w7267 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs7268 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w7266 w7267 A7265; rcases A7265 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7265
  rcases hs7268 with hs7268 | hs7268 | hs7268 | hs7268 | hs7268 | hs7268 | hs7268 | hs7268 | hs7268
  ·
    have l7269 := L0 (0) (s 0 + q) (by clear * - hs7268; omega) (by clear * - hs7268; omega)
    have l7270 := L0 (0) (s 0 + q - 1) (by clear * - hs7268; omega) (by clear * - hs7268; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w7267 l7270; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w7267 l7270; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7267 l7270; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7267 l7270; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w7267 l7270; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w7267 l7270; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7267 l7270; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w7267 l7270; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w7267 l7270; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
  ·
    have l7271 := L2 (0) (s 0 + q) (by clear * - hs7268; omega) (by clear * - m2 hs7268; omega)
    have l7272 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs7268; omega) (by clear * - hs7268; omega)
    have A7273 := loc2u (s 0 - q)
    have w7274 := Wc (s 0 - q) (s 0) (by ring)
    have w7275 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs7276 : ((s 2 - 1 * K) < s 0 - q ∧ s 0 - q < (s 3 - 1 * K)) ∨ s 0 - q = (s 3 - 1 * K) ∨ ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k2 k3 p1 p2 p3 p4 p5 p8 p0 g1 g3 g4 g5 g8 w7266 hs7268 l7271 w7274 w7275 A7273; rcases A7273 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7273
    rcases hs7276 with hs7276 | hs7276 | hs7276 | hs7276 | hs7276 | hs7276 | hs7276
    ·
      have l7277 := L2 (-1) (s 0 - q) (by clear * - hs7276; omega) (by clear * - hs7276; omega)
      have l7278 := L2 (-1) (s 0 - q - 1) (by clear * - hs7276; omega) (by clear * - hs7276; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7266 l7271 w7275 l7278; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w7266 w7267 l7271 l7272 w7275 l7278; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7266 l7271 w7275 l7278; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7266 l7271 w7275 l7278; omega
      have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 l7271 w7275 l7278; omega
      have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 l7271 w7275 l7278; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7266 l7271 w7275 l7278; omega
      have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 l7271 w7275 l7278; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w7266 l7271 w7275 l7278; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
    ·
      have l7279 := L3 (-1) (s 0 - q) (by clear * - hs7276; omega) (by clear * - m3 hs7276; omega)
      have l7280 := L2 (-1) (s 0 - q - 1) (by clear * - m2 hs7276; omega) (by clear * - hs7276; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7266 l7271 w7275 l7280; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w7266 w7267 l7271 l7272 w7275 l7280; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7266 l7271 w7275 l7280; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7266 l7271 w7275 l7280; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k6 k8 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 l7271 w7274 w7275 l7279 l7280; omega
      have e5 : v 5 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k6 k8 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 l7271 w7274 w7275 l7279 l7280; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7266 l7271 w7275 l7280; omega
      have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k6 k8 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 l7271 w7274 w7275 l7279 l7280; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w7266 l7271 w7275 l7280; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
    ·
      have l7281 := L4 (-1) (s 0 - q) (by clear * - hs7276; omega) (by clear * - hs7276; omega)
      have l7282 := L4 (-1) (s 0 - q - 1) (by clear * - hs7276; omega) (by clear * - hs7276; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7274 w7275 l7281 l7282; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w7267 l7272 w7274 w7275 l7281 l7282; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7274 w7275 l7281 l7282; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7274 w7275 l7281 l7282; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w7274 w7275 l7281 l7282; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w7274 w7275 l7281 l7282; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7274 w7275 l7281 l7282; omega
      have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w7274 w7275 l7281 l7282; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w7274 w7275 l7281 l7282; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
    ·
      have l7283 := L6 (-1) (s 0 - q) (by clear * - hs7276; omega) (by clear * - m6 hs7276; omega)
      have l7284 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs7276; omega) (by clear * - hs7276; omega)
      have A7285 := loc2t (s 2 + q)
      have w7286 := Wc (s 2) (s 2 + q) (by ring)
      have w7287 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs7288 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j0 j3 j4 j5 j8 k3 p3 p4 p5 p8 p0 g4 g5 g8 w7266 hs7268 l7271 w7275 hs7276 l7284 w7286 A7285; rcases A7285 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7285
      rcases hs7288 with hs7288 | hs7288 | hs7288
      ·
        have l7289 := L6 (0) (s 2 + q) (by clear * - hs7288; omega) (by clear * - hs7288; omega)
        have l7290 := L6 (0) (s 2 + q - 1) (by clear * - hs7288; omega) (by clear * - hs7288; omega)
        have A7291 := loc2t (s 3 + q)
        have w7292 := Wc (s 3) (s 3 + q) (by ring)
        have w7293 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        exfalso; (clear * - hq1 m2 m3 m4 m5 m7 j0 j2 j3 j7 p2 p3 p7 p0 g0 g2 g3 g7 w7266 l7271 hs7276 w7287 hs7288 l7290 w7292 A7291; rcases A7291 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
      ·
        have l7294 := L8 (0) (s 2 + q) (by clear * - hs7288; omega) (by clear * - m2 m3 m4 m5 hs7276; omega)
        have l7295 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs7288; omega) (by clear * - hs7288; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7266 l7271 w7286 l7294; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w7266 w7267 l7271 l7272 w7286 l7294; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7266 l7271 w7286 l7294; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7266 l7271 w7286 l7294; omega
        have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 k3 p3 p4 p5 p0 g4 g5 w7266 l7271 w7275 l7284 w7286 l7294; omega
        have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 k3 p3 p4 p5 p0 g4 g5 w7266 l7271 w7275 l7284 w7286 l7294; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7266 l7271 w7286 l7294; omega
        have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k3 k6 p2 p3 p4 p5 p6 p7 p0 g4 g5 g7 w7266 w7267 l7271 l7272 w7286 w7287 l7294 l7295; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w7266 l7271 w7286 l7294; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
      ·
        have l7296 := L8 (0) (s 2 + q) (by clear * - hs7288; omega) (by clear * - hs7288; omega)
        have l7297 := L8 (0) (s 2 + q - 1) (by clear * - hs7288; omega) (by clear * - hs7288; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7266 l7271 w7286 l7296; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w7266 w7267 l7271 l7272 w7286 l7296; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7266 l7271 w7286 l7296; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7266 l7271 w7286 l7296; omega
        have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 k3 p3 p4 p5 p0 g4 g5 w7266 l7271 w7275 l7284 w7286 l7296; omega
        have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 k3 p3 p4 p5 p0 g4 g5 w7266 l7271 w7275 l7284 w7286 l7296; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7266 l7271 w7286 l7296; omega
        have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 l7271 w7286 l7296; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w7266 l7271 w7286 l7296; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
    ·
      have l7298 := L6 (-1) (s 0 - q) (by clear * - hs7276; omega) (by clear * - hs7276; omega)
      have l7299 := L6 (-1) (s 0 - q - 1) (by clear * - hs7276; omega) (by clear * - hs7276; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7274 w7275 l7298 l7299; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w7267 l7272 w7274 w7275 l7298 l7299; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7274 w7275 l7298 l7299; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7274 w7275 l7298 l7299; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k6 p1 p2 p3 p4 p5 p6 g1 g4 g5 w7274 w7275 l7298 l7299; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k6 p1 p2 p3 p4 p5 p6 g1 g4 g5 w7274 w7275 l7298 l7299; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7274 w7275 l7298 l7299; omega
      have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w7274 w7275 l7298 l7299; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w7274 w7275 l7298 l7299; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
    ·
      have l7300 := L8 (-1) (s 0 - q) (by clear * - hs7276; omega) (by clear * - hq1 hq2; omega)
      have l7301 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs7276; omega) (by clear * - hs7276; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7274 l7300; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w7267 l7272 w7274 l7300; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7274 l7300; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7274 l7300; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g7 w7274 w7275 l7300 l7301; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g7 w7274 w7275 l7300 l7301; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7274 l7300; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g7 w7274 w7275 l7300 l7301; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w7274 l7300; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
    ·
      have l7302 := L8 (-1) (s 0 - q) (by clear * - hs7276; omega) (by clear * - hs7276; omega)
      have l7303 := L8 (-1) (s 0 - q - 1) (by clear * - hs7276; omega) (by clear * - hs7276; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7274 l7302; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w7267 l7272 w7274 l7302; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7274 l7302; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7274 l7302; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w7274 l7302; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w7274 l7302; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7274 l7302; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w7274 l7302; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w7274 l7302; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
  ·
    have l7304 := L2 (0) (s 0 + q) (by clear * - hs7268; omega) (by clear * - hs7268; omega)
    have l7305 := L2 (0) (s 0 + q - 1) (by clear * - hs7268; omega) (by clear * - hs7268; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w7266 w7267 l7304 l7305; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w7266 w7267 l7304 l7305; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7266 w7267 l7304 l7305; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7266 w7267 l7304 l7305; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 w7267 l7304 l7305; omega
    have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 w7267 l7304 l7305; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7266 w7267 l7304 l7305; omega
    have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 w7267 l7304 l7305; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w7266 w7267 l7304 l7305; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
  ·
    have l7306 := L3 (0) (s 0 + q) (by clear * - hs7268; omega) (by clear * - m3 hs7268; omega)
    have l7307 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs7268; omega) (by clear * - hs7268; omega)
    have A7308 := loc2u (s 0 - q)
    have w7309 := Wc (s 0 - q) (s 0) (by ring)
    have w7310 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs7311 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j4 j5 j6 j7 j8 k6 k8 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 hs7268 l7306 w7309 w7310 A7308; rcases A7308 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7308
    rcases hs7311 with hs7311 | hs7311 | hs7311 | hs7311 | hs7311
    ·
      have l7312 := L4 (-1) (s 0 - q) (by clear * - hs7311; omega) (by clear * - hs7311; omega)
      have l7313 := L4 (-1) (s 0 - q - 1) (by clear * - hs7311; omega) (by clear * - hs7311; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7309 w7310 l7312 l7313; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w7309 w7310 l7312 l7313; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7309 w7310 l7312 l7313; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7309 w7310 l7312 l7313; omega
      have e4 : v 4 = 1 := by clear * - j4 p4 g4 w7266 l7306 w7309 l7312; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w7309 w7310 l7312 l7313; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7309 w7310 l7312 l7313; omega
      have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w7309 w7310 l7312 l7313; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w7309 w7310 l7312 l7313; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
    ·
      have l7314 := L6 (-1) (s 0 - q) (by clear * - hs7311; omega) (by clear * - m6 hs7311; omega)
      have l7315 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs7311; omega) (by clear * - hs7311; omega)
      have A7316 := loc2t (s 3 + q)
      have w7317 := Wc (s 3) (s 3 + q) (by ring)
      have w7318 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs7319 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j4 j5 j8 p4 p5 p8 p0 g4 g5 g8 hs7268 w7310 hs7311 l7315 w7317 A7316; rcases A7316 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7316
      have l7320 := L6 (0) (s 3 + q) (by clear * - hs7319; omega) (by clear * - hs7319; omega)
      have l7321 := L6 (0) (s 3 + q - 1) (by clear * - hs7319; omega) (by clear * - hs7319; omega)
      have A7322 := loc2t (s 1 + q)
      have w7323 := Wc (s 1) (s 1 + q) (by ring)
      have w7324 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs7325 : s 1 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 j0 j2 j4 j5 j6 j8 k6 p1 p2 p3 p4 p5 p6 p8 g2 g4 g5 g8 w7267 l7307 hs7311 w7317 w7318 hs7319 l7320 l7321 w7323 w7324 A7322; rcases A7322 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7322
      have l7326 := L4 (0) (s 1 + q) (by clear * - hs7325; omega) (by clear * - m4 hs7325; omega)
      have l7327 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs7268; omega) (by clear * - hs7325; omega)
      have A7328 := loc2t (s 4 + q)
      have w7329 := Wc (s 4) (s 4 + q) (by ring)
      have w7330 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs7331 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m4 m7 m8 hlast j0 j2 j3 j5 j6 j8 k6 p2 p3 p4 p5 p6 p8 p0 g2 g3 g5 g8 w7267 hs7268 l7307 w7309 l7314 w7317 hs7319 l7320 w7323 hs7325 l7326 w7329 w7330 A7328; rcases A7328 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7328
      have l7332 := L6 (0) (s 4 + q) (by clear * - hs7331; omega) (by clear * - hs7331; omega)
      have l7333 := L6 (0) (s 4 + q - 1) (by clear * - hs7331; omega) (by clear * - hs7331; omega)
      have A7334 := loc2t (s 6 + q)
      have w7335 := Wc (s 6) (s 6 + q) (by ring)
      have w7336 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs7337 : s 6 + q = (s 0 + 1 * K) := by clear * - hs7311; omega
      clear A7334
      have l7338 := L0 (1) (s 6 + q) (by clear * - hs7311; omega) (by clear * - m0 hs7311; omega)
      have l7339 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs7337; omega) (by clear * - hs7311; omega)
      have A7340 := loc2t (s 7 + q)
      have w7341 := Wc (s 7) (s 7 + q) (by ring)
      have w7342 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (clear * - hA m0 m4 m7 m8 hlast j0 j2 j3 j5 j6 j8 k6 p2 p3 p5 p6 p7 p8 p0 g2 g3 g5 g8 w7266 l7306 w7317 l7320 w7323 hs7325 l7326 hs7331 w7341 w7342 A7340; rcases A7340 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l7343 := L6 (-1) (s 0 - q) (by clear * - hs7311; omega) (by clear * - hs7311; omega)
      have l7344 := L6 (-1) (s 0 - q - 1) (by clear * - hs7311; omega) (by clear * - hs7311; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w7309 w7310 l7343 l7344; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k6 p1 p2 p3 p4 p5 p6 g1 g4 g5 w7309 w7310 l7343 l7344; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7309 w7310 l7343 l7344; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7309 w7310 l7343 l7344; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 k6 p4 p5 p6 g4 g5 w7266 l7306 w7309 w7310 l7343 l7344; omega
      have e5 : v 5 = 1 := by clear * - j0 j4 j5 j6 k6 p4 p5 p6 g4 g5 w7266 l7306 w7309 w7310 l7343 l7344; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7309 w7310 l7343 l7344; omega
      have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w7309 w7310 l7343 l7344; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w7309 w7310 l7343 l7344; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
    ·
      have l7345 := L8 (-1) (s 0 - q) (by clear * - hs7311; omega) (by clear * - hq1 hq2; omega)
      have l7346 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs7311; omega) (by clear * - hs7311; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7309 l7345; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g7 w7309 w7310 l7345 l7346; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7309 l7345; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7309 l7345; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p0 g4 g5 g7 w7266 l7306 w7309 w7310 l7345 l7346; omega
      have e5 : v 5 = 1 := by clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p0 g4 g5 g7 w7266 l7306 w7309 w7310 l7345 l7346; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7309 l7345; omega
      have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p0 g4 g5 g7 w7266 l7306 w7309 w7310 l7345 l7346; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w7309 l7345; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
    ·
      have l7347 := L8 (-1) (s 0 - q) (by clear * - hs7311; omega) (by clear * - hs7311; omega)
      have l7348 := L8 (-1) (s 0 - q - 1) (by clear * - hs7311; omega) (by clear * - hs7311; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7309 l7347; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w7309 l7347; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7309 l7347; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7309 l7347; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k6 k8 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 l7306 w7309 l7347; omega
      have e5 : v 5 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k6 k8 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 l7306 w7309 l7347; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7309 l7347; omega
      have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k6 k8 p4 p5 p6 p7 p8 p0 g4 g5 g7 w7266 l7306 w7309 l7347; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w7309 l7347; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
  ·
    have l7349 := L4 (0) (s 0 + q) (by clear * - hs7268; omega) (by clear * - hs7268; omega)
    have l7350 := L4 (0) (s 0 + q - 1) (by clear * - hs7268; omega) (by clear * - hs7268; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w7266 w7267 l7349 l7350; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w7266 w7267 l7349 l7350; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7266 w7267 l7349 l7350; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7266 w7267 l7349 l7350; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w7266 w7267 l7349 l7350; omega
    have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w7266 w7267 l7349 l7350; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7266 w7267 l7349 l7350; omega
    have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w7266 w7267 l7349 l7350; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w7266 w7267 l7349 l7350; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
  ·
    have l7351 := L6 (0) (s 0 + q) (by clear * - hs7268; omega) (by clear * - m6 hs7268; omega)
    have l7352 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs7268; omega) (by clear * - hs7268; omega)
    have A7353 := loc2t (s 3 + q)
    have w7354 := Wc (s 3) (s 3 + q) (by ring)
    have w7355 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs7356 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j4 j5 j8 p4 p5 p8 p0 g4 g5 g8 w7267 hs7268 l7352 w7354 A7353; rcases A7353 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7353
    have l7357 := L6 (0) (s 3 + q) (by clear * - hs7356; omega) (by clear * - hs7356; omega)
    have l7358 := L6 (0) (s 3 + q - 1) (by clear * - hs7356; omega) (by clear * - hs7356; omega)
    have A7359 := loc2t (s 1 + q)
    have w7360 := Wc (s 1) (s 1 + q) (by ring)
    have w7361 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j2 j3 p2 p3 g2 g3 hs7268 w7354 hs7356 l7357 w7360 A7359; rcases A7359 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7362 := L6 (0) (s 0 + q) (by clear * - hs7268; omega) (by clear * - hs7268; omega)
    have l7363 := L6 (0) (s 0 + q - 1) (by clear * - hs7268; omega) (by clear * - hs7268; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w7266 w7267 l7362 l7363; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k6 p1 p2 p3 p4 p5 p6 g1 g4 g5 w7266 w7267 l7362 l7363; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w7266 w7267 l7362 l7363; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w7266 w7267 l7362 l7363; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k6 p1 p2 p3 p4 p5 p6 g1 g4 g5 w7266 w7267 l7362 l7363; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k6 p1 p2 p3 p4 p5 p6 g1 g4 g5 w7266 w7267 l7362 l7363; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w7266 w7267 l7362 l7363; omega
    have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w7266 w7267 l7362 l7363; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w7266 w7267 l7362 l7363; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
  ·
    have l7364 := L8 (0) (s 0 + q) (by clear * - hs7268; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast; omega)
    have l7365 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs7268; omega) (by clear * - hs7268; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7266 l7364; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g7 w7266 w7267 l7364 l7365; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7266 l7364; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7266 l7364; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g7 w7266 w7267 l7364 l7365; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g7 w7266 w7267 l7364 l7365; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7266 l7364; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g7 w7266 w7267 l7364 l7365; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w7266 l7364; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
  ·
    have l7366 := L8 (0) (s 0 + q) (by clear * - hs7268; omega) (by clear * - hs7268; omega)
    have l7367 := L8 (0) (s 0 + q - 1) (by clear * - hs7268; omega) (by clear * - hs7268; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w7266 l7366; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w7266 l7366; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w7266 l7366; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w7266 l7366; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w7266 l7366; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w7266 l7366; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w7266 l7366; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w7266 l7366; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w7266 l7366; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T26
theorem sub7368 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A7369 := loc2t (s 0 + q)
  have w7370 := Wc (s 0) (s 0 + q) (by ring)
  have w7371 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs7372 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 g8 w7370 w7371 A7369; rcases A7369 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7369
  rcases hs7372 with hs7372 | hs7372 | hs7372
  ·
    have l7373 := L2 (0) (s 0 + q) (by clear * - hs7372; omega) (by clear * - m2 hs7372; omega)
    have l7374 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs7372; omega) (by clear * - hs7372; omega)
    have A7375 := loc2u (s 0 - q)
    have w7376 := Wc (s 0 - q) (s 0) (by ring)
    have w7377 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs7378 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j3 j4 j5 j6 j7 j8 k3 k6 p3 p4 p5 p6 p7 p8 p0 g4 g5 g7 g8 w7370 hs7372 l7373 w7376 w7377 A7375; rcases A7375 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7375
    have l7379 := L6 (-1) (s 0 - q) (by clear * - hs7378; omega) (by clear * - m6 hs7378; omega)
    have l7380 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs7378; omega) (by clear * - hs7378; omega)
    have A7381 := loc2t (s 2 + q)
    have w7382 := Wc (s 2) (s 2 + q) (by ring)
    have w7383 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs7384 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j7 j8 p2 p7 p8 p0 g7 g8 w7370 w7371 hs7372 l7373 l7374 w7376 hs7378 l7379 w7382 w7383 A7381; rcases A7381 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7381
    have l7385 := L7 (0) (s 2 + q) (by clear * - hs7384; omega) (by clear * - hs7384; omega)
    have l7386 := L7 (0) (s 2 + q - 1) (by clear * - hs7384; omega) (by clear * - hs7384; omega)
    have A7387 := loc2t (s 3 + q)
    have w7388 := Wc (s 3) (s 3 + q) (by ring)
    have w7389 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 j2 j3 j8 p3 p8 g2 g3 g8 hs7378 w7383 hs7384 l7386 w7388 A7387; rcases A7387 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7390 := L3 (0) (s 0 + q) (by clear * - hs7372; omega) (by clear * - m3 hs7372; omega)
    have l7391 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs7372; omega) (by clear * - hs7372; omega)
    have A7392 := loc2t (s 3 + q)
    have w7393 := Wc (s 3) (s 3 + q) (by ring)
    have w7394 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs7395 : s 3 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j4 j5 j6 j7 j8 k6 p3 p4 p5 p6 p7 p8 p0 g4 g5 g7 g8 w7370 w7371 hs7372 l7390 l7391 w7393 w7394 A7392; rcases A7392 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7392
    have l7396 := L6 (0) (s 3 + q) (by clear * - hs7395; omega) (by clear * - m6 hs7395; omega)
    have l7397 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs7395; omega) (by clear * - hs7395; omega)
    have A7398 := loc2t (s 1 + q)
    have w7399 := Wc (s 1) (s 1 + q) (by ring)
    have w7400 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs7401 : s 1 + q = (s 5 + 0 * K) := by clear * - hA m0 m1 m2 m6 m7 m8 hlast j2 j4 j5 p1 p2 p3 p4 p5 g2 g4 g5 w7370 l7390 w7394 hs7395 l7397 w7399 w7400 A7398; rcases A7398 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7398
    have l7402 := L5 (0) (s 1 + q) (by clear * - hs7401; omega) (by clear * - m1 m2 hs7395; omega)
    have l7403 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs7401; omega) (by clear * - hs7401; omega)
    have A7404 := loc2t (s 2 + q)
    have w7405 := Wc (s 2) (s 2 + q) (by ring)
    have w7406 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs7407 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m1 m2 hs7395 hs7401; omega
    clear A7404
    have l7408 := L5 (0) (s 2 + q) (by clear * - hs7407; omega) (by clear * - hs7407; omega)
    have l7409 := L5 (0) (s 2 + q - 1) (by clear * - hs7407; omega) (by clear * - hs7407; omega)
    have A7410 := loc2t (s 6 + q)
    have w7411 := Wc (s 6) (s 6 + q) (by ring)
    have w7412 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m6 m7 m8 hlast j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 hs7372 w7393 w7394 hs7395 l7396 l7397 w7411 w7412 A7410; rcases A7410 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7413 := L6 (0) (s 0 + q) (by clear * - hs7372; omega) (by clear * - m6 hs7372; omega)
    have l7414 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs7372; omega) (by clear * - hs7372; omega)
    have A7415 := loc2t (s 6 + q)
    have w7416 := Wc (s 6) (s 6 + q) (by ring)
    have w7417 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 j7 j8 p6 p7 p8 p0 g7 g8 w7371 hs7372 l7414 w7416 w7417 A7415; rcases A7415 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub7418 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A7419 := loc2t (s 6 + q)
  have w7420 := Wc (s 6) (s 6 + q) (by ring)
  have w7421 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs7422 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j4 j5 j6 j7 j8 k2 p2 p4 p5 p6 p7 p8 p0 g2 g4 g5 g6 g7 g8 w7420 w7421 A7419; rcases A7419 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7419
  rcases hs7422 with hs7422 | hs7422 | hs7422 | hs7422
  ·
    have l7423 := L7 (0) (s 6 + q) (by clear * - hs7422; omega) (by clear * - hs7422; omega)
    have l7424 := L7 (0) (s 6 + q - 1) (by clear * - hs7422; omega) (by clear * - hs7422; omega)
    have A7425 := loc2t (s 3 + q)
    have w7426 := Wc (s 3) (s 3 + q) (by ring)
    have w7427 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs7428 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m8 hlast j4 j5 j6 p4 p5 p6 g4 g5 g6 w7420 hs7422 l7423 w7426 A7425; rcases A7425 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7425
    have l7429 := L3 (0) (s 3 + q) (by clear * - hs7428; omega) (by clear * - hs7428; omega)
    have l7430 := L3 (0) (s 3 + q - 1) (by clear * - hs7428; omega) (by clear * - hs7428; omega)
    have A7431 := loc2t (s 0 + q)
    have w7432 := Wc (s 0) (s 0 + q) (by ring)
    have w7433 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m6 m8 hlast j0 j4 j5 j6 j8 k8 p4 p5 p6 p8 p0 g4 g5 g6 w7420 hs7422 l7423 hs7428 w7432 w7433 A7431; rcases A7431 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7434 := L1 (1) (s 6 + q) (by clear * - hs7422; omega) (by clear * - m1 hs7422; omega)
    have l7435 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs7422; omega) (by clear * - hs7422; omega)
    have A7436 := loc2t (s 0 + q)
    have w7437 := Wc (s 0) (s 0 + q) (by ring)
    have w7438 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j3 j4 j5 j7 j8 k2 k3 p2 p3 p4 p5 p6 p7 p8 p0 g4 g5 g7 g8 w7420 w7421 hs7422 l7434 l7435 w7437 w7438 A7436; rcases A7436 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7439 := L1 (1) (s 6 + q) (by clear * - hs7422; omega) (by clear * - hs7422; omega)
    have l7440 := L1 (1) (s 6 + q - 1) (by clear * - hs7422; omega) (by clear * - hs7422; omega)
    have A7441 := loc2t (s 0 + q)
    have w7442 := Wc (s 0) (s 0 + q) (by ring)
    have w7443 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs7444 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m0 m2 m6 m7 m8 hlast j0 j2 j3 j4 j5 j6 j7 j8 k2 k3 p2 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w7420 hs7422 l7439 w7442 w7443 A7441; rcases A7441 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7441
    have l7445 := L3 (0) (s 0 + q) (by clear * - hs7444; omega) (by clear * - m3 hs7444; omega)
    have l7446 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs7444; omega) (by clear * - hs7444; omega)
    have A7447 := loc2t (s 1 + q)
    have w7448 := Wc (s 1) (s 1 + q) (by ring)
    have w7449 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs7450 : s 1 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m2 j0 j2 j3 j4 j5 j6 j7 j8 k2 k3 p1 p2 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w7420 hs7422 l7439 hs7444 w7448 w7449 A7447; rcases A7447 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7447
    have l7451 := L5 (0) (s 1 + q) (by clear * - hs7450; omega) (by clear * - hq1 hs7422; omega)
    have l7452 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs7450; omega) (by clear * - hs7450; omega)
    have A7453 := loc2t (s 2 + q)
    have w7454 := Wc (s 2) (s 2 + q) (by ring)
    have w7455 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs7456 : s 2 + q = (s 8 + 0 * K) := by clear * - hq1 m0 m2 m6 j0 j3 j4 j7 j8 k3 p1 p2 p3 p4 p7 p8 p0 g4 g7 g8 w7420 hs7422 l7439 hs7444 w7449 hs7450 l7452 w7454 w7455 A7453; rcases A7453 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7453
    have l7457 := L8 (0) (s 2 + q) (by clear * - hs7456; omega) (by clear * - hq1 m2 hs7444; omega)
    have l7458 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs7456; omega) (by clear * - hs7456; omega)
    have A7459 := loc2t (s 3 + q)
    have w7460 := Wc (s 3) (s 3 + q) (by ring)
    have w7461 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m2 j0 j2 j3 j4 j7 j8 k2 k3 p1 p2 p3 p4 p7 p8 p0 g4 g7 g8 w7420 hs7422 l7439 hs7444 w7449 hs7450 l7452 w7460 w7461 A7459; rcases A7459 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7462 := L2 (1) (s 6 + q) (by clear * - hs7422; omega) (by clear * - hs7422; omega)
    have l7463 := L2 (1) (s 6 + q - 1) (by clear * - hs7422; omega) (by clear * - hs7422; omega)
    have A7464 := loc2t (s 0 + q)
    have w7465 := Wc (s 0) (s 0 + q) (by ring)
    have w7466 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m6 m7 m8 hlast j0 j3 j4 j5 j6 j7 j8 k3 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w7420 hs7422 l7462 w7465 A7464; rcases A7464 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
