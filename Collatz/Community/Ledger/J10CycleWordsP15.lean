import Collatz.Community.Ledger.J10CycleWordsLoc3

/-!
# `J = 10` cycle words: generated case analysis, part 15

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+--++-+-+, -+--++-++-, -+--++-+++, -+--+++---, -+--+++--+, -+--+++-+-, -+--+++-++, -+--++++--, -+--++++-+, -+--+++++-, -+--++++++, -+-+------, -+-+-----+, -+-+----+-, -+-+----++, -+-+---+--, -+-+---+-+ of the labels `(v 0, …, v 9)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J10CycleWords

set_option maxHeartbeats 4000000

theorem sub1011903 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1011893 : s 0 + q = (s 2 + 0 * K))
    (hs1011900 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1011891 := Wc (s 0) (s 0 + q) (by ring)
  have w1011892 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1011894 := L2 (0) (s 0 + q) (by clear * - hs1011893; omega) (by clear * - m2 hs1011893; omega)
  have l1011895 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1011893; omega) (by clear * - hs1011893; omega)
  have w1011898 := Wc (s 2 - q) (s 2) (by ring)
  have w1011899 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1011901 := L0 (0) (s 2 - q) (by clear * - hs1011893; omega) (by clear * - m0 hs1011893; omega)
  have l1011902 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1011893; omega) (by clear * - hs1011893; omega)
  have A1011904 := loc2t (s 9 + q)
  have w1011905 := Wc (s 9) (s 9 + q) (by ring)
  have w1011906 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1011907 : s 9 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1011904 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs1011893; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1011906 hR; omega); (next => clear * - j9 g9 w1011906 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g7 g9 w1011905 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1011904
  rcases hs1011907 with hs1011907 | hs1011907
  ·
    have l1011908 := L1 (1) (s 9 + q) (by clear * - hs1011907; omega) (by clear * - m9 hlast hs1011893; omega)
    have l1011909 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1011907; omega) (by clear * - hs1011907; omega)
    have A1011910 := loc2u (s 1 - q)
    have w1011911 := Wc (s 1 - q) (s 1) (by ring)
    have w1011912 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1011913 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1011907; omega
    clear A1011910
    have l1011914 := L9 (-1) (s 1 - q) (by clear * - hs1011907; omega) (by clear * - m9 hlast hs1011907; omega)
    have l1011915 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1011907; omega) (by clear * - hs1011913; omega)
    have A1011916 := loc2u (s 0 - q)
    have w1011917 := Wc (s 0 - q) (s 0) (by ring)
    have w1011918 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1011919 : s 0 - q = (s 6 - 1 * K) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_6_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1011916 (by clear * - hq1 hs1011893; omega) (by clear * - m0 hs1011907; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g9 w1011891 l1011894 w1011918 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k6 k8 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g9 w1011891 l1011894 w1011917 w1011918 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1011891 w1011892 l1011894 l1011895 w1011918 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1011891 l1011894 w1011918 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k8 p5 p6 p7 p8 p9 p0 g5 g7 g9 w1011917 w1011918 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1011917 w1011918 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w1011917 w1011918 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1011917 w1011918 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1011917 w1011918 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g7 w1011917 w1011918 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1011918 hR; omega)
    clear A1011916
    rcases hs1011919 with hs1011919 | hs1011919
    ·
      have l1011920 := L6 (-1) (s 0 - q) (by clear * - hs1011919; omega) (by clear * - m6 hs1011919; omega)
      have l1011921 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1011919; omega) (by clear * - hs1011919; omega)
      have A1011922 := loc2t (s 6 + q)
      have w1011923 := Wc (s 6) (s 6 + q) (by ring)
      have w1011924 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1011925 : s 6 + q = (s 0 + 1 * K) := by clear * - hs1011919; omega
      clear A1011922
      have l1011926 := L0 (1) (s 6 + q) (by clear * - hs1011925; omega) (by clear * - m6 m7 m8 hs1011907; omega)
      have l1011927 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1011919; omega) (by clear * - hs1011919; omega)
      have A1011928 := loc2t (s 7 + q)
      have w1011929 := Wc (s 7) (s 7 + q) (by ring)
      have w1011930 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1011931 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m6 m7 m8 hs1011913 hs1011925; omega
      clear A1011928
      have l1011932 := L0 (1) (s 7 + q) (by clear * - hs1011931; omega) (by clear * - hs1011931; omega)
      have l1011933 := L0 (1) (s 7 + q - 1) (by clear * - hs1011931; omega) (by clear * - hs1011931; omega)
      have A1011934 := loc2t (s 8 + q)
      have w1011935 := Wc (s 8) (s 8 + q) (by ring)
      have w1011936 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1011937 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by clear * - m6 m7 m8 hs1011907 hs1011919; omega
      clear A1011934
      have l1011938 := L0 (1) (s 8 + q) (by clear * - hs1011937; omega) (by clear * - hs1011937; omega)
      have l1011939 := L0 (1) (s 8 + q - 1) (by clear * - hs1011937; omega) (by clear * - hs1011937; omega)
      have A1011940 := loc2u (s 3 - q)
      have w1011941 := Wc (s 3 - q) (s 3) (by ring)
      have w1011942 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs1011943 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1011940 (by clear * - m2 hs1011893; omega) (by clear * - hA m1 m3 m4 m5 m6 m7 m8 hs1011893 hs1011907 hs1011925; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1011891 l1011894 w1011941 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1011891 l1011894 w1011941 hR; omega)
      clear A1011940
      have l1011944 := L0 (0) (s 3 - q) (by clear * - hs1011943; omega) (by clear * - hs1011943; omega)
      have l1011945 := L0 (0) (s 3 - q - 1) (by clear * - hs1011943; omega) (by clear * - hs1011943; omega)
      have A1011946 := loc2u (s 6 - q)
      have w1011947 := Wc (s 6 - q) (s 6) (by ring)
      have w1011948 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      exfalso; (have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1011946 (by clear * - m3 m4 m5 hs1011943; omega) (by clear * - hA m3 m4 m5 hs1011893 hs1011925 hs1011943; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1011941 l1011944 w1011948 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1011941 l1011944 w1011948 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1011929 l1011932 w1011947 hR; omega))
    ·
      have l1011949 := L8 (-1) (s 0 - q) (by clear * - hs1011919; omega) (by clear * - m0 hs1011913; omega)
      have l1011950 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1011919; omega) (by clear * - hs1011919; omega)
      have A1011951 := loc2t (s 2 + q)
      have w1011952 := Wc (s 2) (s 2 + q) (by ring)
      have w1011953 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1011954 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1011951 (by clear * - hA m2 m3 m4 m5 m6 m7 hs1011893 hs1011919; omega) (by clear * - m2 m3 m4 m5 m6 m7 hs1011919; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p2 p9 g1 g9 w1011891 l1011894 w1011952 w1011953 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g9 w1011891 l1011894 w1011952 hR; omega)
      clear A1011951
      have l1011955 := L8 (0) (s 2 + q) (by clear * - hs1011954; omega) (by clear * - hs1011954; omega)
      have l1011956 := L8 (0) (s 2 + q - 1) (by clear * - hs1011954; omega) (by clear * - hs1011954; omega)
      have A1011957 := loc2t (s 1 + q)
      have w1011958 := Wc (s 1) (s 1 + q) (by ring)
      have w1011959 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1011960 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by have hR := rT_17_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1011957 (by clear * - hA hs1011893 hs1011913 hs1011919 hs1011954; omega) (by clear * - m1 hs1011954; omega); rcases hR with hR | hR; (next => clear * - j0 j1 j3 j4 j5 j6 j7 k3 k6 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g7 w1011918 l1011950 w1011952 w1011953 l1011955 l1011956 w1011959 hR; omega); (next => clear * - hR; omega)
      clear A1011957
      have l1011961 := L8 (0) (s 1 + q) (by clear * - hs1011960; omega) (by clear * - hs1011960; omega)
      have l1011962 := L8 (0) (s 1 + q - 1) (by clear * - hs1011960; omega) (by clear * - hs1011960; omega)
      have A1011963 := loc2t (s 3 + q)
      have w1011964 := Wc (s 3) (s 3 + q) (by ring)
      have w1011965 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1011963 (by clear * - m1 m2 hs1011960; omega) (by clear * - m3 m4 m5 m6 m7 hs1011919; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 p2 p3 g1 g3 w1011891 l1011894 w1011953 l1011956 w1011964 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w1011891 l1011894 w1011964 hR; omega); (next => clear * - j1 j3 p1 p3 p0 g1 g3 w1011891 w1011892 l1011894 l1011895 w1011964 hR; omega))
  ·
    have l1011966 := L1 (1) (s 9 + q) (by clear * - hs1011907; omega) (by clear * - hs1011907; omega)
    have l1011967 := L1 (1) (s 9 + q - 1) (by clear * - hs1011907; omega) (by clear * - hs1011907; omega)
    have A1011968 := loc2u (s 0 - q)
    have w1011969 := Wc (s 0 - q) (s 0) (by ring)
    have w1011970 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1011971 : s 0 - q = (s 6 - 1 * K) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_6_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1011968 (by clear * - hq1 hs1011893; omega) (by clear * - m0 hs1011907; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j9 p1 p0 g1 g9 w1011891 l1011894 w1011906 l1011967 w1011970 hR; omega); (next => clear * - j1 j9 p1 p0 g1 g9 w1011891 l1011894 w1011906 l1011967 w1011970 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1011891 w1011892 l1011894 l1011895 w1011970 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1011891 l1011894 w1011970 hR; omega); (next => clear * - j1 j9 p1 p0 g1 g9 w1011906 l1011967 w1011969 w1011970 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1011969 w1011970 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w1011969 w1011970 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p0 g1 g9 w1011906 l1011967 w1011969 w1011970 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1011969 w1011970 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g7 w1011969 w1011970 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1011970 hR; omega)
    clear A1011968
    rcases hs1011971 with hs1011971 | hs1011971
    ·
      have l1011972 := L6 (-1) (s 0 - q) (by clear * - hs1011971; omega) (by clear * - m6 hs1011971; omega)
      have l1011973 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1011971; omega) (by clear * - hs1011971; omega)
      have A1011974 := loc2t (s 3 + q)
      have w1011975 := Wc (s 3) (s 3 + q) (by ring)
      have w1011976 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1011977 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1011974 (by clear * - hA m2 m6 m7 m8 hs1011893 hs1011907 hs1011971; omega) (by clear * - m3 m4 m5 hs1011971; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w1011891 l1011894 w1011969 l1011972 w1011975 hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w1011891 l1011894 w1011969 l1011972 w1011975 hR; omega); (next => clear * - j1 j3 p1 p3 p9 g1 g3 w1011891 l1011894 w1011906 l1011967 w1011975 hR; omega); (next => clear * - j1 j3 p1 p3 p9 g1 g3 w1011891 l1011894 w1011906 l1011967 w1011975 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w1011891 l1011894 w1011975 hR; omega); (next => clear * - j1 j3 p1 p3 p0 g1 g3 w1011891 w1011892 l1011894 l1011895 w1011975 hR; omega)
      clear A1011974
      have l1011978 := L6 (0) (s 3 + q) (by clear * - hs1011977; omega) (by clear * - hs1011977; omega)
      have l1011979 := L6 (0) (s 3 + q - 1) (by clear * - hs1011977; omega) (by clear * - hs1011977; omega)
      have A1011980 := loc2t (s 2 + q)
      have w1011981 := Wc (s 2) (s 2 + q) (by ring)
      have w1011982 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1011980 (by clear * - hA m7 m8 hs1011893 hs1011907 hs1011971 hs1011977; omega) (by clear * - m2 hs1011977; omega); clear * - j1 j3 p1 p2 p3 g1 g3 w1011891 l1011894 w1011975 l1011978 w1011982 hR; omega)
    ·
      have l1011983 := L8 (-1) (s 0 - q) (by clear * - hs1011971; omega) (by clear * - m0 hs1011907; omega)
      have l1011984 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1011971; omega) (by clear * - hs1011971; omega)
      have A1011985 := loc2t (s 2 + q)
      have w1011986 := Wc (s 2) (s 2 + q) (by ring)
      have w1011987 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1011988 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1011985 (by clear * - hA m2 m3 m4 m5 m6 m7 hs1011893 hs1011971; omega) (by clear * - m2 m3 m4 m5 m6 m7 hs1011971; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1011891 l1011894 w1011906 l1011967 w1011986 hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1011891 l1011894 w1011906 l1011967 w1011986 hR; omega)
      clear A1011985
      have l1011989 := L8 (0) (s 2 + q) (by clear * - hs1011988; omega) (by clear * - hs1011988; omega)
      have l1011990 := L8 (0) (s 2 + q - 1) (by clear * - hs1011988; omega) (by clear * - hs1011988; omega)
      have A1011991 := loc2t (s 3 + q)
      have w1011992 := Wc (s 3) (s 3 + q) (by ring)
      have w1011993 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1011991 (by clear * - m2 hs1011988; omega) (by clear * - m3 m4 m5 m6 m7 hs1011971; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 p3 p9 g1 g3 w1011891 l1011894 w1011906 l1011967 w1011992 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w1011891 l1011894 w1011992 hR; omega); (next => clear * - j1 j3 p1 p3 p0 g1 g3 w1011891 w1011892 l1011894 l1011895 w1011992 hR; omega))

theorem sub1011896 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1011893 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1011891 := Wc (s 0) (s 0 + q) (by ring)
  have w1011892 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1011894 := L2 (0) (s 0 + q) (by clear * - hs1011893; omega) (by clear * - m2 hs1011893; omega)
  have l1011895 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1011893; omega) (by clear * - hs1011893; omega)
  have A1011897 := loc2u (s 2 - q)
  have w1011898 := Wc (s 2 - q) (s 2) (by ring)
  have w1011899 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs1011900 : s 2 - q = (s 0 + 0 * K) := by clear * - hs1011893; omega
  clear A1011897
  have l1011901 := L0 (0) (s 2 - q) (by clear * - hs1011893; omega) (by clear * - m0 hs1011893; omega)
  have l1011902 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1011893; omega) (by clear * - hs1011893; omega)
  exact sub1011903 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1011893 hs1011900

theorem sub1012076 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1011893 : s 0 + q = (s 3 + 0 * K))
    (hs1012000 : s 3 - q = (s 0 + 0 * K))
    (hs1012007 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)))
    (hs1012066 : s 0 - q = (s 6 - 1 * K))
    (hs1012073 : s 6 + q = (s 0 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1011891 := Wc (s 0) (s 0 + q) (by ring)
  have w1011892 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1011994 := L3 (0) (s 0 + q) (by clear * - hs1011893; omega) (by clear * - m3 hs1011893; omega)
  have l1011995 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1011893; omega) (by clear * - hs1011893; omega)
  have w1011998 := Wc (s 3 - q) (s 3) (by ring)
  have w1011999 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1012001 := L0 (0) (s 3 - q) (by clear * - hs1011893; omega) (by clear * - m0 hs1011893; omega)
  have l1012002 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1011893; omega) (by clear * - hs1011893; omega)
  have w1012005 := Wc (s 9) (s 9 + q) (by ring)
  have w1012006 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1012060 := L2 (1) (s 9 + q) (by clear * - hs1012007; omega) (by clear * - hs1012007; omega)
  have l1012061 := L2 (1) (s 9 + q - 1) (by clear * - hs1012007; omega) (by clear * - hs1012007; omega)
  have w1012064 := Wc (s 0 - q) (s 0) (by ring)
  have w1012065 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1012067 := L6 (-1) (s 0 - q) (by clear * - hs1012066; omega) (by clear * - m6 hs1012066; omega)
  have l1012068 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1012066; omega) (by clear * - hs1012066; omega)
  have w1012071 := Wc (s 6) (s 6 + q) (by ring)
  have w1012072 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1012074 := L0 (1) (s 6 + q) (by clear * - hs1012066; omega) (by clear * - m0 hs1012066; omega)
  have l1012075 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1012066; omega) (by clear * - hs1012066; omega)
  have A1012077 := loc2u (s 1 - q)
  have w1012078 := Wc (s 1 - q) (s 1) (by ring)
  have w1012079 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs1012080 : s 1 - q = (s 7 - 1 * K) := by have hR := rU_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012077 (by clear * - m0 hs1012066; omega) (by clear * - m1 hs1012007; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j7 j8 j9 k8 p2 p7 p8 p9 p0 g2 g7 g9 w1011892 l1011995 w1012064 l1012067 w1012078 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j4 j5 j6 j7 k6 p1 p2 p4 p5 p6 p7 g2 g4 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012078 w1012079 hR; omega); (next => clear * - j1 j8 p8 g1 g8 w1012078 w1012079 hR; omega); (next => clear * - j2 j9 p2 p9 p0 g2 g9 w1011892 l1011995 w1012078 hR; omega)
  clear A1012077
  have l1012081 := L7 (-1) (s 1 - q) (by clear * - hs1012080; omega) (by clear * - m7 hs1012080; omega)
  have l1012082 := L6 (-1) (s 1 - q - 1) (by clear * - m0 hs1012073; omega) (by clear * - hs1012080; omega)
  have A1012083 := loc2t (s 7 + q)
  have w1012084 := Wc (s 7) (s 7 + q) (by ring)
  have w1012085 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1012086 : s 7 + q = (s 1 + 1 * K) := by clear * - hs1012080; omega
  clear A1012083
  have l1012087 := L1 (1) (s 7 + q) (by clear * - hs1012080; omega) (by clear * - m1 hs1012086; omega)
  have l1012088 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1012073; omega) (by clear * - hs1012080; omega)
  have A1012089 := loc2t (s 1 + q)
  have w1012090 := Wc (s 1) (s 1 + q) (by ring)
  have w1012091 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1012092 : s 1 + q = (s 4 + 0 * K) ∨ s 1 + q = (s 5 + 0 * K) := by have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012089 (by clear * - m0 hs1011893; omega) (by clear * - hq1 hs1012080; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1012090 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j5 j6 j7 j8 j9 k6 k8 p1 p2 p5 p6 p7 p8 p9 p0 g2 g5 g7 g9 w1011892 l1011995 w1012090 w1012091 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w1011891 l1011994 w1012091 hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w1011891 l1011994 w1012091 hR; omega); (next => clear * - j0 j2 j7 j8 j9 k8 p2 p7 p8 p9 p0 g2 g7 g9 w1011892 l1011995 w1012064 l1012067 w1012090 hR; omega)
  clear A1012089
  rcases hs1012092 with hs1012092 | hs1012092
  ·
    have l1012093 := L4 (0) (s 1 + q) (by clear * - hs1012092; omega) (by clear * - m4 hs1012092; omega)
    have l1012094 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs1011893; omega) (by clear * - hs1012092; omega)
    have A1012095 := loc2t (s 3 + q)
    have w1012096 := Wc (s 3) (s 3 + q) (by ring)
    have w1012097 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1012098 : s 3 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012095 (by clear * - hA m4 m5 hs1011893 hs1012066 hs1012080 hs1012092; omega) (by clear * - hq1 hs1011893; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1012078 l1012081 w1012096 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 j5 p2 p3 p5 p0 g2 g3 g5 w1012065 l1012068 w1012090 l1012093 w1012096 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p5 p0 g2 g3 g5 w1012065 l1012068 w1012090 l1012093 w1012096 hR; omega)
    clear A1012095
    rcases hs1012098 with hs1012098 | hs1012098
    ·
      have l1012099 := L8 (0) (s 3 + q) (by clear * - hs1012098; omega) (by clear * - m8 hs1012098; omega)
      have l1012100 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs1012098; omega) (by clear * - hs1012098; omega)
      have e0 : v 0 = -2 := by clear * - j0 j2 j5 j6 j7 k6 p2 p3 p5 p6 p7 p9 g2 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012090 l1012093 w1012096 w1012097 l1012099 l1012100; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j5 j6 j7 k6 p1 p2 p3 p5 p6 p7 p9 g2 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012090 l1012093 w1012096 w1012097 l1012099 l1012100; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1012078 l1012081 w1012097 l1012100; omega
      have e3 : v 3 = -1 := by clear * - j3 p3 p9 g3 w1012006 l1012061 w1012096 l1012099; omega
      have e4 : v 4 = 1 := by clear * - j4 j5 p4 p5 p9 g4 g5 w1011892 l1011995 w1012006 l1012061 w1012065 l1012068 w1012096 l1012099; omega
      have e5 : v 5 = 1 := by clear * - j2 j5 p2 p5 g2 g5 w1011892 l1011995 w1012065 l1012068 w1012090 l1012093; omega
      have e6 : v 6 = -2 := by clear * - j0 j2 j5 j6 j7 k6 p2 p3 p5 p6 p7 p9 g2 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012090 l1012093 w1012096 w1012097 l1012099 l1012100; omega
      have e7 : v 7 = 1 := by clear * - j0 j2 j5 j6 j7 k6 p2 p3 p5 p6 p7 p9 g2 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012090 l1012093 w1012096 w1012097 l1012099 l1012100; omega
      have e8 : v 8 = -1 := by clear * - j8 p3 p8 p9 g8 w1012006 l1012061 w1012097 l1012100; omega
      have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1011892 l1011995 w1012006 l1012061; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T22
    ·
      have l1012101 := L8 (0) (s 3 + q) (by clear * - hs1012098; omega) (by clear * - hs1012098; omega)
      have l1012102 := L8 (0) (s 3 + q - 1) (by clear * - hs1012098; omega) (by clear * - hs1012098; omega)
      have A1012103 := loc2t (s 8 + q)
      have w1012104 := Wc (s 8) (s 8 + q) (by ring)
      have w1012105 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1012106 : s 8 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012103 (by clear * - m7 hs1012086; omega) (by clear * - hs1012007 hs1012098; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1012096 l1012101 w1012104 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1012103
      rcases hs1012106 with hs1012106 | hs1012106
      ·
        have l1012107 := L2 (1) (s 8 + q) (by clear * - hs1012106; omega) (by clear * - hs1012007 hs1012098; omega)
        have l1012108 := L1 (1) (s 8 + q - 1) (by clear * - m7 hs1012086; omega) (by clear * - hs1012106; omega)
        have A1012109 := loc2u (s 2 - q)
        have w1012110 := Wc (s 2 - q) (s 2) (by ring)
        have w1012111 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
        have hs1012112 : s 2 - q = (s 8 - 1 * K) := by clear * - hs1012106; omega
        clear A1012109
        have l1012113 := L8 (-1) (s 2 - q) (by clear * - hs1012106; omega) (by clear * - hs1012007; omega)
        have l1012114 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hs1012106; omega) (by clear * - hs1012106; omega)
        have A1012115 := loc2u (s 4 - q)
        have w1012116 := Wc (s 4 - q) (s 4) (by ring)
        have w1012117 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
        have hs1012118 : s 4 - q = (s 1 + 0 * K) := by clear * - hs1012092; omega
        clear A1012115
        have l1012119 := L1 (0) (s 4 - q) (by clear * - hs1012092; omega) (by clear * - m7 hs1012080 hs1012092 hs1012106; omega)
        have l1012120 := L0 (0) (s 4 - q - 1) (by clear * - m3 hs1011893; omega) (by clear * - hs1012092; omega)
        have A1012121 := loc2u (s 5 - q)
        have w1012122 := Wc (s 5 - q) (s 5) (by ring)
        have w1012123 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
        have hs1012124 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by have hR := rU_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012121 (by clear * - m4 hs1012092; omega) (by clear * - m5 m6 m7 hs1012098; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p9 g4 g5 w1012006 l1012061 w1012096 l1012101 w1012122 hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w1012090 l1012093 w1012122 hR; omega)
        clear A1012121
        have l1012125 := L1 (0) (s 5 - q) (by clear * - hs1012124; omega) (by clear * - hs1012124; omega)
        have l1012126 := L1 (0) (s 5 - q - 1) (by clear * - hs1012124; omega) (by clear * - hs1012124; omega)
        have A1012127 := loc2t (s 2 + q)
        have w1012128 := Wc (s 2) (s 2 + q) (by ring)
        have w1012129 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
        have hs1012130 : s 2 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012127 (by clear * - hs1012124; omega) (by clear * - m5 m6 hs1012086 hs1012106 hs1012124; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j5 p2 p5 g2 g5 w1012090 l1012093 w1012128 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j7 j8 k8 p3 p7 p8 g2 g3 g7 w1011892 l1011995 w1012064 l1012067 w1012096 l1012101 w1012129 hR; omega); (next => clear * - j2 j7 p7 g2 g7 w1012128 w1012129 hR; omega); (next => clear * - hR; omega)
        clear A1012127
        rcases hs1012130 with hs1012130 | hs1012130
        ·
          have l1012131 := L6 (0) (s 2 + q) (by clear * - hs1012130; omega) (by clear * - m6 hs1012130; omega)
          have l1012132 := L5 (0) (s 2 + q - 1) (by clear * - hs1012124; omega) (by clear * - hs1012130; omega)
          have A1012133 := loc2u (s 6 - q)
          have w1012134 := Wc (s 6 - q) (s 6) (by ring)
          have w1012135 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
          have hs1012136 : s 6 - q = (s 2 + 0 * K) := by clear * - hs1012130; omega
          clear A1012133
          have l1012137 := L2 (0) (s 6 - q) (by clear * - hs1012130; omega) (by clear * - m6 m7 hs1012098; omega)
          have l1012138 := L1 (0) (s 6 - q - 1) (by clear * - m5 hs1012124; omega) (by clear * - hs1012130; omega)
          have A1012139 := loc2u (s 7 - q)
          have w1012140 := Wc (s 7 - q) (s 7) (by ring)
          have w1012141 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
          have hs1012142 : ((s 2 + 0 * K) < s 7 - q ∧ s 7 - q < (s 3 + 0 * K)) := by clear * - m0 m7 hs1012066 hs1012080 hs1012098 hs1012130; omega
          clear A1012139
          have l1012143 := L2 (0) (s 7 - q) (by clear * - hs1012142; omega) (by clear * - hs1012142; omega)
          have l1012144 := L2 (0) (s 7 - q - 1) (by clear * - hs1012142; omega) (by clear * - hs1012142; omega)
          have e0 : v 0 = -2 := by clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p9 g4 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012096 l1012101 w1012140 l1012143; omega
          have e1 : v 1 = 2 := by clear * - j0 j1 j2 j4 j5 j6 j7 k6 p1 p2 p4 p5 p6 p7 p9 g2 g4 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012078 l1012081 w1012096 l1012101 w1012140 l1012143; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1012078 l1012081 w1012140 l1012143; omega
          have e3 : v 3 = -1 := by clear * - j3 p3 p9 g3 w1012006 l1012061 w1012096 l1012101; omega
          have e4 : v 4 = 1 := by clear * - j4 j5 p4 p5 p9 g4 g5 w1011892 l1011995 w1012006 l1012061 w1012065 l1012068 w1012096 l1012101; omega
          have e5 : v 5 = 1 := by clear * - j4 j5 p4 p5 p9 g4 g5 w1011892 l1011995 w1012006 l1012061 w1012065 l1012068 w1012096 l1012101; omega
          have e6 : v 6 = -2 := by clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p9 g4 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012096 l1012101 w1012140 l1012143; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1012128 l1012131 w1012140 l1012143; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 p9 g8 w1012006 l1012061 w1012140 l1012143; omega
          have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1011892 l1011995 w1012006 l1012061; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T22
        ·
          have l1012145 := L7 (0) (s 2 + q) (by clear * - hs1012130; omega) (by clear * - hs1012130; omega)
          have l1012146 := L7 (0) (s 2 + q - 1) (by clear * - hs1012130; omega) (by clear * - hs1012130; omega)
          have e0 : v 0 = -2 := by clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p9 g4 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012096 l1012101 w1012128 l1012145; omega
          have e1 : v 1 = 2 := by clear * - j0 j1 j2 j4 j5 j6 j7 k6 p1 p2 p4 p5 p6 p7 p9 g2 g4 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012078 l1012081 w1012096 l1012101 w1012128 l1012145; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1012078 l1012081 w1012128 l1012145; omega
          have e3 : v 3 = -1 := by clear * - j3 p3 p9 g3 w1012006 l1012061 w1012096 l1012101; omega
          have e4 : v 4 = 1 := by clear * - j4 j5 p4 p5 p9 g4 g5 w1011892 l1011995 w1012006 l1012061 w1012065 l1012068 w1012096 l1012101; omega
          have e5 : v 5 = 1 := by clear * - j4 j5 p4 p5 p9 g4 g5 w1011892 l1011995 w1012006 l1012061 w1012065 l1012068 w1012096 l1012101; omega
          have e6 : v 6 = -2 := by clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p9 g4 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012096 l1012101 w1012128 l1012145; omega
          have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p9 g4 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012096 l1012101 w1012128 l1012145; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 p9 g8 w1012006 l1012061 w1012128 l1012145; omega
          have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1011892 l1011995 w1012006 l1012061; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T22
      ·
        have l1012147 := L2 (1) (s 8 + q) (by clear * - hs1012106; omega) (by clear * - hs1012106; omega)
        have l1012148 := L2 (1) (s 8 + q - 1) (by clear * - hs1012106; omega) (by clear * - hs1012106; omega)
        have e0 : v 0 = -2 := by clear * - j0 j2 j5 j6 j7 k6 p2 p5 p6 p7 p8 p9 g2 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012090 l1012093 w1012096 l1012101 w1012105 l1012148; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j5 j6 j7 k6 p1 p2 p5 p6 p7 p8 p9 g2 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012090 l1012093 w1012096 l1012101 w1012105 l1012148; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p8 g2 w1012078 l1012081 w1012105 l1012148; omega
        have e3 : v 3 = -1 := by clear * - j3 p3 p9 g3 w1012006 l1012061 w1012096 l1012101; omega
        have e4 : v 4 = 1 := by clear * - j4 j5 p4 p5 p9 g4 g5 w1011892 l1011995 w1012006 l1012061 w1012065 l1012068 w1012096 l1012101; omega
        have e5 : v 5 = 1 := by clear * - j2 j5 p2 p5 g2 g5 w1011892 l1011995 w1012065 l1012068 w1012090 l1012093; omega
        have e6 : v 6 = -2 := by clear * - j0 j2 j5 j6 j7 k6 p2 p5 p6 p7 p8 p9 g2 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012090 l1012093 w1012096 l1012101 w1012105 l1012148; omega
        have e7 : v 7 = 1 := by clear * - j0 j2 j5 j6 j7 k6 p2 p5 p6 p7 p8 p9 g2 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012061 w1012090 l1012093 w1012096 l1012101 w1012105 l1012148; omega
        have e8 : v 8 = -1 := by clear * - j8 p9 g8 w1012006 l1012061 w1012105 l1012148; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1011892 l1011995 w1012006 l1012061; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T22
  ·
    have l1012149 := L5 (0) (s 1 + q) (by clear * - hs1012092; omega) (by clear * - m5 hs1012092; omega)
    have l1012150 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs1012092; omega) (by clear * - hs1012092; omega)
    have A1012151 := loc2t (s 3 + q)
    have w1012152 := Wc (s 3) (s 3 + q) (by ring)
    have w1012153 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_15_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012151 (by clear * - hA m5 hs1011893 hs1012066 hs1012080 hs1012092; omega) (by clear * - m3 m4 m5 hs1012066; omega); rcases hR with hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1012078 l1012081 w1012152 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1012078 l1012081 w1012152 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k6 p1 p3 p4 p5 p6 p7 p9 g4 g5 g7 w1011892 l1011995 w1012006 l1012061 w1012091 l1012150 w1012152 w1012153 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k6 k8 p1 p4 p5 p6 p7 p8 p9 g4 g5 g7 w1011892 l1011995 w1012006 l1012061 w1012091 l1012150 w1012152 hR; omega); (next => clear * - j0 j4 p1 p4 p0 g0 g4 w1012091 l1012150 w1012152 hR; omega); (next => clear * - j0 j4 p1 p4 p0 g0 g4 w1012091 l1012150 w1012152 hR; omega))

theorem sub1012069 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1011893 : s 0 + q = (s 3 + 0 * K))
    (hs1012000 : s 3 - q = (s 0 + 0 * K))
    (hs1012007 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)))
    (hs1012066 : s 0 - q = (s 6 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1011891 := Wc (s 0) (s 0 + q) (by ring)
  have w1011892 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1011994 := L3 (0) (s 0 + q) (by clear * - hs1011893; omega) (by clear * - m3 hs1011893; omega)
  have l1011995 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1011893; omega) (by clear * - hs1011893; omega)
  have w1011998 := Wc (s 3 - q) (s 3) (by ring)
  have w1011999 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1012001 := L0 (0) (s 3 - q) (by clear * - hs1011893; omega) (by clear * - m0 hs1011893; omega)
  have l1012002 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1011893; omega) (by clear * - hs1011893; omega)
  have w1012005 := Wc (s 9) (s 9 + q) (by ring)
  have w1012006 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1012060 := L2 (1) (s 9 + q) (by clear * - hs1012007; omega) (by clear * - hs1012007; omega)
  have l1012061 := L2 (1) (s 9 + q - 1) (by clear * - hs1012007; omega) (by clear * - hs1012007; omega)
  have w1012064 := Wc (s 0 - q) (s 0) (by ring)
  have w1012065 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1012067 := L6 (-1) (s 0 - q) (by clear * - hs1012066; omega) (by clear * - m6 hs1012066; omega)
  have l1012068 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1012066; omega) (by clear * - hs1012066; omega)
  have A1012070 := loc2t (s 6 + q)
  have w1012071 := Wc (s 6) (s 6 + q) (by ring)
  have w1012072 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1012073 : s 6 + q = (s 0 + 1 * K) := by clear * - hs1012066; omega
  clear A1012070
  have l1012074 := L0 (1) (s 6 + q) (by clear * - hs1012066; omega) (by clear * - m0 hs1012066; omega)
  have l1012075 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1012066; omega) (by clear * - hs1012066; omega)
  exact sub1012076 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1011893 hs1012000 hs1012007 hs1012066 hs1012073

theorem sub1012062 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1011893 : s 0 + q = (s 3 + 0 * K))
    (hs1012000 : s 3 - q = (s 0 + 0 * K))
    (hs1012007 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1011891 := Wc (s 0) (s 0 + q) (by ring)
  have w1011892 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1011994 := L3 (0) (s 0 + q) (by clear * - hs1011893; omega) (by clear * - m3 hs1011893; omega)
  have l1011995 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1011893; omega) (by clear * - hs1011893; omega)
  have w1011998 := Wc (s 3 - q) (s 3) (by ring)
  have w1011999 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1012001 := L0 (0) (s 3 - q) (by clear * - hs1011893; omega) (by clear * - m0 hs1011893; omega)
  have l1012002 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1011893; omega) (by clear * - hs1011893; omega)
  have w1012005 := Wc (s 9) (s 9 + q) (by ring)
  have w1012006 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1012060 := L2 (1) (s 9 + q) (by clear * - hs1012007; omega) (by clear * - hs1012007; omega)
  have l1012061 := L2 (1) (s 9 + q - 1) (by clear * - hs1012007; omega) (by clear * - hs1012007; omega)
  have A1012063 := loc2u (s 0 - q)
  have w1012064 := Wc (s 0 - q) (s 0) (by ring)
  have w1012065 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs1012066 : s 0 - q = (s 6 - 1 * K) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012063 (by clear * - hq1 hs1011893; omega) (by clear * - m0 m1 hs1012007; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j9 p3 p0 g3 g9 w1012006 l1012061 w1012065 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w1012064 w1012065 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k8 p5 p6 p7 p8 p9 p0 g5 g7 g9 w1012064 w1012065 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1012064 w1012065 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1011891 l1011994 w1012064 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1012064 w1012065 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1012064 w1012065 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 g4 g5 g7 w1011891 l1011994 w1012064 w1012065 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1012065 hR; omega)
  clear A1012063
  rcases hs1012066 with hs1012066 | hs1012066
  ·
    have l1012067 := L6 (-1) (s 0 - q) (by clear * - hs1012066; omega) (by clear * - m6 hs1012066; omega)
    have l1012068 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1012066; omega) (by clear * - hs1012066; omega)
    exact sub1012069 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1011893 hs1012000 hs1012007 hs1012066
  ·
    have l1012154 := L8 (-1) (s 0 - q) (by clear * - hs1012066; omega) (by clear * - m0 m1 hs1012007; omega)
    have l1012155 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1012066; omega) (by clear * - hs1012066; omega)
    have A1012156 := loc2t (s 3 + q)
    have w1012157 := Wc (s 3) (s 3 + q) (by ring)
    have w1012158 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1012159 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012156 (by clear * - hA m0 m1 hs1011893 hs1012007 hs1012066; omega) (by clear * - m3 m4 m5 m6 m7 hs1012066; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p0 g4 g5 g7 w1011891 l1011994 w1012065 l1012155 w1012157 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p0 g4 g5 g7 w1011891 l1011994 w1012065 l1012155 w1012157 hR; omega)
    clear A1012156
    have l1012160 := L8 (0) (s 3 + q) (by clear * - hs1012159; omega) (by clear * - hs1012159; omega)
    have l1012161 := L8 (0) (s 3 + q - 1) (by clear * - hs1012159; omega) (by clear * - hs1012159; omega)
    have A1012162 := loc2t (s 6 + q)
    have w1012163 := Wc (s 6) (s 6 + q) (by ring)
    have w1012164 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1012165 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012162 (by clear * - m3 m4 m5 hs1012159; omega) (by clear * - m6 m7 hs1012066; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012157 l1012160 w1012164 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012157 l1012160 w1012164 hR; omega); (next => clear * - hR; omega)
    clear A1012162
    have l1012166 := L9 (0) (s 6 + q) (by clear * - hs1012165; omega) (by clear * - hs1012165; omega)
    have l1012167 := L9 (0) (s 6 + q - 1) (by clear * - hs1012165; omega) (by clear * - hs1012165; omega)
    have A1012168 := loc2t (s 1 + q)
    have w1012169 := Wc (s 1) (s 1 + q) (by ring)
    have w1012170 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012171 : s 1 + q = (s 4 + 0 * K) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012168 (by clear * - m0 hs1011893; omega) (by clear * - hq1 m1 hs1012007; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1012169 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j7 j8 k8 p1 p2 p3 p7 p8 p0 g2 g3 g7 w1012157 l1012160 w1012163 l1012166 w1012169 w1012170 hR; omega); (next => clear * - j0 j4 j7 j8 k8 p1 p4 p7 p8 p0 g4 g7 w1012157 l1012160 w1012163 l1012166 w1012170 hR; omega); (next => clear * - j0 j3 j4 j5 k3 p1 p3 p4 p5 g4 g5 w1011892 l1011995 w1012170 hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w1011891 l1011994 w1012170 hR; omega); (next => clear * - j0 j2 j3 j7 j8 k8 p1 p2 p3 p7 p8 g2 g3 g7 w1011892 l1011995 w1012157 l1012160 w1012169 w1012170 hR; omega); (next => clear * - j0 j4 j5 j7 j8 k8 p1 p4 p5 p6 p7 p8 p0 g4 g5 g7 w1012157 l1012160 w1012163 w1012164 l1012166 l1012167 w1012170 hR; omega); (next => clear * - j0 j7 p1 p7 p0 g0 g7 w1012163 l1012166 w1012170 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1012157 l1012160 w1012169 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1012157 l1012160 w1012169 hR; omega)
    clear A1012168
    have l1012172 := L4 (0) (s 1 + q) (by clear * - hs1012171; omega) (by clear * - m4 hs1012171; omega)
    have l1012173 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs1011893; omega) (by clear * - hs1012171; omega)
    have A1012174 := loc2t (s 7 + q)
    have w1012175 := Wc (s 7) (s 7 + q) (by ring)
    have w1012176 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1012177 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by clear * - m6 m7 hs1012066 hs1012165; omega
    clear A1012174
    have l1012178 := L9 (0) (s 7 + q) (by clear * - hs1012177; omega) (by clear * - hs1012177; omega)
    have l1012179 := L9 (0) (s 7 + q - 1) (by clear * - hs1012177; omega) (by clear * - hs1012177; omega)
    have A1012180 := loc2t (s 8 + q)
    have w1012181 := Wc (s 8) (s 8 + q) (by ring)
    have w1012182 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1012183 : s 8 + q = (s 0 + 1 * K) := by clear * - hs1012066; omega
    clear A1012180
    have l1012184 := L0 (1) (s 8 + q) (by clear * - hs1012066; omega) (by clear * - m0 hs1012066; omega)
    have l1012185 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1012183; omega) (by clear * - hs1012066; omega)
    have A1012186 := loc2u (s 1 - q)
    have w1012187 := Wc (s 1 - q) (s 1) (by ring)
    have w1012188 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (have hR := rU_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012186 (by clear * - m0 hs1012066; omega) (by clear * - m1 hs1012007; omega); clear * - j2 j3 p2 p3 g2 g3 w1012157 l1012160 w1012187 hR; omega)

theorem sub1012003 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1011893 : s 0 + q = (s 3 + 0 * K))
    (hs1012000 : s 3 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1011891 := Wc (s 0) (s 0 + q) (by ring)
  have w1011892 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1011994 := L3 (0) (s 0 + q) (by clear * - hs1011893; omega) (by clear * - m3 hs1011893; omega)
  have l1011995 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1011893; omega) (by clear * - hs1011893; omega)
  have w1011998 := Wc (s 3 - q) (s 3) (by ring)
  have w1011999 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1012001 := L0 (0) (s 3 - q) (by clear * - hs1011893; omega) (by clear * - m0 hs1011893; omega)
  have l1012002 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1011893; omega) (by clear * - hs1011893; omega)
  have A1012004 := loc2t (s 9 + q)
  have w1012005 := Wc (s 9) (s 9 + q) (by ring)
  have w1012006 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1012007 : s 9 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by have hR := rT_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012004 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs1011893; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1012006 hR; omega); (next => clear * - j9 g9 w1012006 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g9 w1011892 l1011995 w1012005 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j9 p2 p0 g2 g9 w1011892 l1011995 w1012006 hR; omega); (next => clear * - j2 j9 p2 p0 g2 g9 w1011892 l1011995 w1012006 hR; omega); (next => clear * - hR; omega)
  clear A1012004
  rcases hs1012007 with hs1012007 | hs1012007
  ·
    have l1012008 := L1 (1) (s 9 + q) (by clear * - hs1012007; omega) (by clear * - m1 hs1012007; omega)
    have l1012009 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1012007; omega) (by clear * - hs1012007; omega)
    have A1012010 := loc2u (s 1 - q)
    have w1012011 := Wc (s 1 - q) (s 1) (by ring)
    have w1012012 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1012013 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1012007; omega
    clear A1012010
    have l1012014 := L9 (-1) (s 1 - q) (by clear * - hs1012013; omega) (by clear * - m9 hlast hs1012007; omega)
    have l1012015 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1012007; omega) (by clear * - hs1012007; omega)
    have A1012016 := loc2u (s 2 - q)
    have w1012017 := Wc (s 2 - q) (s 2) (by ring)
    have w1012018 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1012019 : ((s 9 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by clear * - m1 m2 hs1011893 hs1012007; omega
    clear A1012016
    have l1012020 := L9 (-1) (s 2 - q) (by clear * - hs1012019; omega) (by clear * - hs1012019; omega)
    have l1012021 := L9 (-1) (s 2 - q - 1) (by clear * - hs1012019; omega) (by clear * - hs1012019; omega)
    have A1012022 := loc2u (s 0 - q)
    have w1012023 := Wc (s 0 - q) (s 0) (by ring)
    have w1012024 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1012025 : s 0 - q = (s 6 - 1 * K) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012022 (by clear * - hq1 hs1011893; omega) (by clear * - m0 hs1012013; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p0 g2 g3 w1012005 l1012008 w1012024 hR; omega); (next => clear * - j2 j3 p2 p3 p0 g2 g3 w1012005 l1012008 w1012024 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k8 p5 p6 p7 p8 p9 p0 g5 g7 g9 w1012023 w1012024 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1012023 w1012024 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1011891 l1011994 w1012023 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1012023 w1012024 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1012023 w1012024 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 g4 g5 g7 w1011891 l1011994 w1012023 w1012024 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1012024 hR; omega)
    clear A1012022
    rcases hs1012025 with hs1012025 | hs1012025
    ·
      have l1012026 := L6 (-1) (s 0 - q) (by clear * - hs1012025; omega) (by clear * - m6 hs1012025; omega)
      have l1012027 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1012025; omega) (by clear * - hs1012025; omega)
      have A1012028 := loc2t (s 6 + q)
      have w1012029 := Wc (s 6) (s 6 + q) (by ring)
      have w1012030 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1012031 : s 6 + q = (s 0 + 1 * K) := by clear * - hs1012025; omega
      clear A1012028
      have l1012032 := L0 (1) (s 6 + q) (by clear * - hs1012025; omega) (by clear * - m0 hs1012025; omega)
      have l1012033 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1012025; omega) (by clear * - hs1012025; omega)
      have A1012034 := loc2t (s 7 + q)
      have w1012035 := Wc (s 7) (s 7 + q) (by ring)
      have w1012036 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1012037 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m6 m7 m8 hs1012007 hs1012031; omega
      clear A1012034
      have l1012038 := L0 (1) (s 7 + q) (by clear * - hs1012037; omega) (by clear * - hs1012037; omega)
      have l1012039 := L0 (1) (s 7 + q - 1) (by clear * - hs1012037; omega) (by clear * - hs1012037; omega)
      have A1012040 := loc2t (s 1 + q)
      have w1012041 := Wc (s 1) (s 1 + q) (by ring)
      have w1012042 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1012043 : s 1 + q = (s 5 + 0 * K) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012040 (by clear * - m6 m7 m8 hs1011893 hs1012013 hs1012025; omega) (by clear * - hq1 hs1012013; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1012041 hR; omega); (next => clear * - j0 j2 j5 j6 j7 k6 p2 p5 p6 p7 g2 g5 g7 w1011892 l1011995 w1012035 l1012038 w1012041 hR; omega); (next => clear * - j0 j2 j5 j6 j7 k6 p2 p5 p6 p7 g2 g5 g7 w1011892 l1011995 w1012035 l1012038 w1012041 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w1011891 l1011994 w1012042 hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w1011891 l1011994 w1012042 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1012035 l1012038 w1012041 hR; omega); (next => clear * - j0 j2 j4 j5 j6 j7 k6 p2 p4 p5 p6 p7 g2 g4 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012035 l1012038 w1012041 hR; omega); (next => clear * - j0 j2 j4 j5 j6 j7 k6 p2 p4 p5 p6 p7 g2 g4 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012035 l1012038 w1012041 hR; omega); (next => clear * - j0 j2 j4 j5 j6 j7 k6 p2 p4 p5 p6 p7 p9 g2 g4 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012009 w1012035 l1012038 w1012041 hR; omega); (next => clear * - j0 j2 j4 j5 j6 j7 k6 p2 p4 p5 p6 p7 p9 g2 g4 g5 g7 w1011891 w1011892 l1011994 l1011995 w1012006 l1012009 w1012035 l1012038 w1012041 hR; omega)
      clear A1012040
      have l1012044 := L5 (0) (s 1 + q) (by clear * - hs1012043; omega) (by clear * - m5 hs1012043; omega)
      have l1012045 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs1012043; omega) (by clear * - hs1012043; omega)
      have A1012046 := loc2t (s 3 + q)
      have w1012047 := Wc (s 3) (s 3 + q) (by ring)
      have w1012048 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_19_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012046 (by clear * - hA m5 hs1011893 hs1012007 hs1012025 hs1012043; omega) (by clear * - m3 m4 m5 hs1012025; omega); rcases hR with hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1012005 l1012008 w1012047 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1012005 l1012008 w1012047 hR; omega))
    ·
      have l1012049 := L8 (-1) (s 0 - q) (by clear * - hs1012025; omega) (by clear * - m0 hs1012013; omega)
      have l1012050 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1012025; omega) (by clear * - hs1012025; omega)
      have A1012051 := loc2t (s 3 + q)
      have w1012052 := Wc (s 3) (s 3 + q) (by ring)
      have w1012053 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1012054 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012051 (by clear * - hA m3 m4 m5 m6 m7 hs1011893 hs1012025; omega) (by clear * - m3 m4 m5 m6 m7 hs1012025; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1012005 l1012008 w1012052 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1012005 l1012008 w1012052 hR; omega)
      clear A1012051
      have l1012055 := L8 (0) (s 3 + q) (by clear * - hs1012054; omega) (by clear * - hs1012054; omega)
      have l1012056 := L8 (0) (s 3 + q - 1) (by clear * - hs1012054; omega) (by clear * - hs1012054; omega)
      have A1012057 := loc2t (s 1 + q)
      have w1012058 := Wc (s 1) (s 1 + q) (by ring)
      have w1012059 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_17_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012057 (by clear * - hA hs1011893 hs1012013 hs1012025 hs1012054; omega) (by clear * - m1 m2 hs1012054; omega); rcases hR with hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1012052 l1012055 w1012058 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1012052 l1012055 w1012058 hR; omega))
  ·
    have l1012060 := L2 (1) (s 9 + q) (by clear * - hs1012007; omega) (by clear * - hs1012007; omega)
    have l1012061 := L2 (1) (s 9 + q - 1) (by clear * - hs1012007; omega) (by clear * - hs1012007; omega)
    exact sub1012062 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1011893 hs1012000 hs1012007

theorem sub1011996 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1011893 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1011891 := Wc (s 0) (s 0 + q) (by ring)
  have w1011892 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1011994 := L3 (0) (s 0 + q) (by clear * - hs1011893; omega) (by clear * - m3 hs1011893; omega)
  have l1011995 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1011893; omega) (by clear * - hs1011893; omega)
  have A1011997 := loc2u (s 3 - q)
  have w1011998 := Wc (s 3 - q) (s 3) (by ring)
  have w1011999 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs1012000 : s 3 - q = (s 0 + 0 * K) := by clear * - hs1011893; omega
  clear A1011997
  have l1012001 := L0 (0) (s 3 - q) (by clear * - hs1011893; omega) (by clear * - m0 hs1011893; omega)
  have l1012002 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1011893; omega) (by clear * - hs1011893; omega)
  exact sub1012003 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1011893 hs1012000

theorem sub1011889 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1011890 := loc2t (s 0 + q)
  have w1011891 := Wc (s 0) (s 0 + q) (by ring)
  have w1011892 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1011893 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1011890 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g7 g9 w1011892 hR; omega); (next => clear * - j1 p1 g1 w1011891 hR; omega); (next => clear * - j1 p1 g1 w1011891 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g9 w1011891 w1011892 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k6 k8 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g9 w1011891 w1011892 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w1011891 w1011892 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k8 p5 p6 p7 p8 p9 p0 g5 g7 g9 w1011891 w1011892 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1011891 w1011892 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w1011891 w1011892 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1011891 w1011892 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1011891 w1011892 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g7 w1011891 w1011892 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1011892 hR; omega); (next => clear * - j9 p9 p0 g9 w1011892 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g7 g9 w1011891 hR; omega)
  clear A1011890
  rcases hs1011893 with hs1011893 | hs1011893 | hs1011893 | hs1011893
  ·
    have l1011894 := L2 (0) (s 0 + q) (by clear * - hs1011893; omega) (by clear * - m2 hs1011893; omega)
    have l1011895 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1011893; omega) (by clear * - hs1011893; omega)
    exact sub1011896 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1011893
  ·
    have l1011994 := L3 (0) (s 0 + q) (by clear * - hs1011893; omega) (by clear * - m3 hs1011893; omega)
    have l1011995 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1011893; omega) (by clear * - hs1011893; omega)
    exact sub1011996 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1011893
  ·
    have l1012189 := L6 (0) (s 0 + q) (by clear * - hs1011893; omega) (by clear * - m6 hs1011893; omega)
    have l1012190 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1011893; omega) (by clear * - hs1011893; omega)
    have A1012191 := loc2u (s 0 - q)
    have w1012192 := Wc (s 0 - q) (s 0) (by ring)
    have w1012193 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1012194 : s 0 - q = (s 8 - 1 * K) := by have hR := rU_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012191 (by clear * - hq1 hs1011893; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1011891 l1012189 w1012193 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1012192 w1012193 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g7 w1012192 w1012193 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1012193 hR; omega); (next => clear * - j9 p9 p0 g9 w1012193 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g7 g9 w1012192 hR; omega)
    clear A1012191
    have l1012195 := L8 (-1) (s 0 - q) (by clear * - hs1012194; omega) (by clear * - m8 hs1012194; omega)
    have l1012196 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1012194; omega) (by clear * - hs1012194; omega)
    have A1012197 := loc2t (s 6 + q)
    have w1012198 := Wc (s 6) (s 6 + q) (by ring)
    have w1012199 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1012200 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012197 (by clear * - hA m0 m1 m2 m3 m4 m5 hs1011893 hs1012194; omega) (by clear * - m6 m7 hs1012194; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j9 k2 k3 p1 p2 p3 p4 p5 p6 p9 p0 g1 g4 g5 g9 w1011891 l1012189 w1012198 w1012199 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1011891 l1012189 w1012198 hR; omega)
    clear A1012197
    have l1012201 := L8 (0) (s 6 + q) (by clear * - hs1012200; omega) (by clear * - hs1012200; omega)
    have l1012202 := L8 (0) (s 6 + q - 1) (by clear * - hs1012200; omega) (by clear * - hs1012200; omega)
    have A1012203 := loc2t (s 3 + q)
    have w1012204 := Wc (s 3) (s 3 + q) (by ring)
    have w1012205 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012203 (by clear * - m0 m1 m2 hs1011893; omega) (by clear * - m3 m4 m5 hs1012200; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012198 w1012199 l1012201 l1012202 w1012204 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1011892 l1012190 w1012193 l1012196 w1012204 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1011892 l1012190 w1012193 l1012196 w1012204 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012199 l1012202 w1012204 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012199 l1012202 w1012204 hR; omega))
  ·
    have l1012206 := L8 (0) (s 0 + q) (by clear * - hs1011893; omega) (by clear * - m8 hs1011893; omega)
    have l1012207 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1011893; omega) (by clear * - hs1011893; omega)
    have A1012208 := loc2t (s 8 + q)
    have w1012209 := Wc (s 8) (s 8 + q) (by ring)
    have w1012210 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1012211 : ((s 8 + 0 * K) < s 8 + q ∧ s 8 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012208 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1011893; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1012209 hR; omega); (next => clear * - j9 p9 g9 w1012209 hR; omega)
    clear A1012208
    have l1012212 := L8 (0) (s 8 + q) (by clear * - hs1012211; omega) (by clear * - hs1012211; omega)
    have l1012213 := L8 (0) (s 8 + q - 1) (by clear * - hs1012211; omega) (by clear * - hs1012211; omega)
    have A1012214 := loc2t (s 1 + q)
    have w1012215 := Wc (s 1) (s 1 + q) (by ring)
    have w1012216 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012217 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hs1011893 hs1012211; omega
    clear A1012214
    have l1012218 := L8 (0) (s 1 + q) (by clear * - hs1012217; omega) (by clear * - hs1012217; omega)
    have l1012219 := L8 (0) (s 1 + q - 1) (by clear * - hs1012217; omega) (by clear * - hs1012217; omega)
    have A1012220 := loc2t (s 2 + q)
    have w1012221 := Wc (s 2) (s 2 + q) (by ring)
    have w1012222 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1012223 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 hs1012211 hs1012217; omega
    clear A1012220
    have l1012224 := L8 (0) (s 2 + q) (by clear * - hs1012223; omega) (by clear * - hs1012223; omega)
    have l1012225 := L8 (0) (s 2 + q - 1) (by clear * - hs1012223; omega) (by clear * - hs1012223; omega)
    have A1012226 := loc2t (s 3 + q)
    have w1012227 := Wc (s 3) (s 3 + q) (by ring)
    have w1012228 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012226 (by clear * - m1 m2 hs1012217; omega) (by clear * - m3 m4 m5 m6 m7 hs1012211; omega); clear * - j2 j3 p2 p3 g2 g3 w1012215 l1012218 w1012227 hR; omega)
theorem sub2006439 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2006440 := loc2t (s 0 + q)
  have w2006441 := Wc (s 0) (s 0 + q) (by ring)
  have w2006442 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2006443 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006440 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k6 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g7 g8 w2006442 hR; omega); (next => clear * - j1 p1 g1 w2006441 hR; omega); (next => clear * - j1 p1 g1 w2006441 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k6 k9 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g8 w2006441 w2006442 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k6 k9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g8 w2006441 w2006442 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w2006441 w2006442 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k9 p5 p6 p7 p8 p9 p0 g5 g7 g8 w2006441 w2006442 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2006441 w2006442 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w2006441 w2006442 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2006441 w2006442 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w2006441 w2006442 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g7 w2006441 w2006442 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g7 g8 w2006441 w2006442 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g7 g8 w2006441 w2006442 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 g8 w2006441 w2006442 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k6 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g7 g8 w2006441 hR; omega)
  clear A2006440
  rcases hs2006443 with hs2006443 | hs2006443 | hs2006443
  ·
    have l2006444 := L2 (0) (s 0 + q) (by clear * - hs2006443; omega) (by clear * - m2 hs2006443; omega)
    have l2006445 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2006443; omega) (by clear * - hs2006443; omega)
    have A2006446 := loc2u (s 0 - q)
    have w2006447 := Wc (s 0 - q) (s 0) (by ring)
    have w2006448 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2006449 : s 0 - q = (s 6 - 1 * K) := by have hR := rU_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006446 (by clear * - hq1 hs2006443; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k6 k9 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g8 w2006441 l2006444 w2006448 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k6 k9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g8 w2006441 l2006444 w2006447 w2006448 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2006441 l2006444 w2006448 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2006441 l2006444 w2006448 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k9 p5 p6 p7 p8 p9 p0 g5 g7 g8 w2006447 w2006448 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2006447 w2006448 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w2006447 w2006448 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2006447 w2006448 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w2006447 w2006448 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g7 w2006447 w2006448 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g7 g8 w2006447 w2006448 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 p3 p4 p5 p6 p7 p8 g4 g5 g7 g8 w2006441 l2006444 w2006447 w2006448 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 g8 w2006447 w2006448 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k6 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g7 g8 w2006447 hR; omega)
    clear A2006446
    have l2006450 := L6 (-1) (s 0 - q) (by clear * - hs2006449; omega) (by clear * - m6 hs2006449; omega)
    have l2006451 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2006449; omega) (by clear * - hs2006449; omega)
    have A2006452 := loc2t (s 3 + q)
    have w2006453 := Wc (s 3) (s 3 + q) (by ring)
    have w2006454 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2006455 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006452 (by clear * - hA m2 m6 m7 m8 m9 hlast hs2006443 hs2006449; omega) (by clear * - m3 m4 m5 hs2006449; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w2006441 l2006444 w2006447 l2006450 w2006453 hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w2006441 l2006444 w2006447 l2006450 w2006453 hR; omega); (next => clear * - j3 j7 j8 p3 p7 p8 g3 g7 g8 w2006441 l2006444 w2006447 l2006450 w2006453 hR; omega); (next => clear * - j3 j7 j8 p3 p7 p8 g3 g7 g8 w2006441 l2006444 w2006447 l2006450 w2006453 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w2006441 l2006444 w2006453 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w2006441 l2006444 w2006453 hR; omega)
    clear A2006452
    have l2006456 := L6 (0) (s 3 + q) (by clear * - hs2006455; omega) (by clear * - hs2006455; omega)
    have l2006457 := L6 (0) (s 3 + q - 1) (by clear * - hs2006455; omega) (by clear * - hs2006455; omega)
    have A2006458 := loc2t (s 2 + q)
    have w2006459 := Wc (s 2) (s 2 + q) (by ring)
    have w2006460 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006458 (by clear * - hA m7 m8 m9 hlast hs2006443 hs2006449 hs2006455; omega) (by clear * - m2 hs2006455; omega); clear * - j1 j3 p1 p2 p3 g1 g3 w2006441 l2006444 w2006453 l2006456 w2006460 hR; omega)
  ·
    have l2006461 := L3 (0) (s 0 + q) (by clear * - hs2006443; omega) (by clear * - m3 hs2006443; omega)
    have l2006462 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2006443; omega) (by clear * - hs2006443; omega)
    have A2006463 := loc2u (s 0 - q)
    have w2006464 := Wc (s 0 - q) (s 0) (by ring)
    have w2006465 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2006466 : s 0 - q = (s 6 - 1 * K) := by have hR := rU_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006463 (by clear * - hq1 hs2006443; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 j6 j7 j8 j9 k6 k9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g8 w2006441 l2006461 w2006465 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w2006464 w2006465 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k9 p5 p6 p7 p8 p9 p0 g5 g7 g8 w2006464 w2006465 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006441 l2006461 w2006464 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006441 l2006461 w2006464 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2006464 w2006465 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 g4 g5 g7 w2006441 l2006461 w2006464 w2006465 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 g4 g5 g7 w2006441 l2006461 w2006464 w2006465 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 g4 g5 g7 g8 w2006441 l2006461 w2006464 w2006465 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 g4 g5 g7 g8 w2006441 l2006461 w2006464 w2006465 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 p0 g4 g5 g7 g8 w2006441 l2006461 w2006464 w2006465 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k6 k9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g8 w2006441 l2006461 w2006464 hR; omega)
    clear A2006463
    have l2006467 := L6 (-1) (s 0 - q) (by clear * - hs2006466; omega) (by clear * - m6 hs2006466; omega)
    have l2006468 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2006466; omega) (by clear * - hs2006466; omega)
    have A2006469 := loc2t (s 3 + q)
    have w2006470 := Wc (s 3) (s 3 + q) (by ring)
    have w2006471 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2006472 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006469 (by clear * - hA m0 m1 m2 hs2006443 hs2006466; omega) (by clear * - m3 m4 m5 hs2006466; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j7 p7 g3 g7 w2006470 w2006471 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k6 p3 p4 p5 p6 p7 g4 g5 g7 w2006441 w2006442 l2006461 l2006462 w2006470 w2006471 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2006441 l2006461 w2006464 l2006467 w2006470 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2006441 l2006461 w2006464 l2006467 w2006470 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w2006465 l2006468 w2006470 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w2006465 l2006468 w2006470 hR; omega)
    clear A2006469
    have l2006473 := L6 (0) (s 3 + q) (by clear * - hs2006472; omega) (by clear * - hs2006472; omega)
    have l2006474 := L6 (0) (s 3 + q - 1) (by clear * - hs2006472; omega) (by clear * - hs2006472; omega)
    have A2006475 := loc2t (s 1 + q)
    have w2006476 := Wc (s 1) (s 1 + q) (by ring)
    have w2006477 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2006478 : s 1 + q = (s 4 + 0 * K) := by have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006475 (by clear * - m0 hs2006443; omega) (by clear * - m1 m2 hs2006472; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w2006476 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j5 j6 k6 p1 p2 p3 p5 p6 g2 g3 g5 w2006442 l2006462 w2006470 l2006473 w2006476 w2006477 hR; omega); (next => clear * - j0 j4 j5 j6 k6 p1 p3 p4 p5 p6 g4 g5 w2006442 l2006462 w2006470 w2006471 l2006473 l2006474 w2006477 hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w2006441 l2006461 w2006477 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2006470 l2006473 w2006476 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2006470 l2006473 w2006476 hR; omega)
    clear A2006475
    have l2006479 := L4 (0) (s 1 + q) (by clear * - hs2006478; omega) (by clear * - m4 hs2006478; omega)
    have l2006480 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs2006443; omega) (by clear * - hs2006478; omega)
    have A2006481 := loc2t (s 6 + q)
    have w2006482 := Wc (s 6) (s 6 + q) (by ring)
    have w2006483 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2006484 : s 6 + q = (s 0 + 1 * K) := by clear * - hs2006466; omega
    clear A2006481
    have l2006485 := L0 (1) (s 6 + q) (by clear * - hs2006466; omega) (by clear * - m0 hs2006484; omega)
    have l2006486 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs2006466; omega) (by clear * - hs2006484; omega)
    have A2006487 := loc2t (s 7 + q)
    have w2006488 := Wc (s 7) (s 7 + q) (by ring)
    have w2006489 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2006490 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006487 (by clear * - hA m4 m5 hs2006443 hs2006466 hs2006472 hs2006478; omega) (by clear * - m7 m8 m9 hlast hs2006443; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 p7 g2 g3 w2006470 l2006473 w2006489 hR; omega); (next => clear * - j2 j3 p2 p3 p7 g2 g3 w2006470 l2006473 w2006489 hR; omega); (next => clear * - hR; omega)
    clear A2006487
    have l2006491 := L2 (1) (s 7 + q) (by clear * - hs2006490; omega) (by clear * - hs2006490; omega)
    have l2006492 := L2 (1) (s 7 + q - 1) (by clear * - hs2006490; omega) (by clear * - hs2006490; omega)
    have A2006493 := loc2t (s 8 + q)
    have w2006494 := Wc (s 8) (s 8 + q) (by ring)
    have w2006495 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_26_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006493 (by clear * - m7 hs2006490; omega) (by clear * - m8 m9 hlast hs2006443; omega); clear * - j7 j8 p3 p7 p8 g7 g8 w2006471 l2006474 w2006494 hR; omega)
  ·
    have l2006496 := L6 (0) (s 0 + q) (by clear * - hs2006443; omega) (by clear * - m6 hs2006443; omega)
    have l2006497 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs2006443; omega) (by clear * - hs2006443; omega)
    have A2006498 := loc2t (s 6 + q)
    have w2006499 := Wc (s 6) (s 6 + q) (by ring)
    have w2006500 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2006501 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006498 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2006443; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j7 p7 g7 w2006499 hR; omega); (next => clear * - j7 p7 g7 w2006499 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j8 k2 k3 p1 p2 p3 p4 p5 p6 p8 g1 g4 g5 g8 w2006441 w2006442 l2006496 l2006497 w2006499 w2006500 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2006499 hR; omega); (next => clear * - j7 j8 p6 p7 p8 p0 g7 g8 w2006442 l2006497 w2006499 w2006500 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2006441 l2006496 w2006499 hR; omega)
    clear A2006498
    have l2006502 := L6 (0) (s 6 + q) (by clear * - hs2006501; omega) (by clear * - hs2006501; omega)
    have l2006503 := L6 (0) (s 6 + q - 1) (by clear * - hs2006501; omega) (by clear * - hs2006501; omega)
    have A2006504 := loc2t (s 1 + q)
    have w2006505 := Wc (s 1) (s 1 + q) (by ring)
    have w2006506 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2006507 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs2006443 hs2006501; omega
    clear A2006504
    have l2006508 := L6 (0) (s 1 + q) (by clear * - hs2006507; omega) (by clear * - hs2006507; omega)
    have l2006509 := L6 (0) (s 1 + q - 1) (by clear * - hs2006507; omega) (by clear * - hs2006507; omega)
    have A2006510 := loc2t (s 2 + q)
    have w2006511 := Wc (s 2) (s 2 + q) (by ring)
    have w2006512 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2006513 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs2006443 hs2006501; omega
    clear A2006510
    have l2006514 := L6 (0) (s 2 + q) (by clear * - hs2006513; omega) (by clear * - hs2006513; omega)
    have l2006515 := L6 (0) (s 2 + q - 1) (by clear * - hs2006513; omega) (by clear * - hs2006513; omega)
    have A2006516 := loc2t (s 3 + q)
    have w2006517 := Wc (s 3) (s 3 + q) (by ring)
    have w2006518 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006516 (by clear * - m1 m2 hs2006507; omega) (by clear * - m3 m4 m5 hs2006501; omega); clear * - j2 j3 p2 p3 g2 g3 w2006505 l2006508 w2006517 hR; omega)
theorem sub3005560 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3005561 := loc2t (s 0 + q)
  have w3005562 := Wc (s 0) (s 0 + q) (by ring)
  have w3005563 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3005564 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005561 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g7 g8 g9 w3005563 hR; omega); (next => clear * - j1 p1 g1 w3005562 hR; omega); (next => clear * - j1 p1 g1 w3005562 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k6 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g8 g9 w3005562 w3005563 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k6 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g8 g9 w3005562 w3005563 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w3005562 w3005563 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 p5 p6 p7 p8 p9 p0 g5 g7 g8 g9 w3005562 w3005563 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3005562 w3005563 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w3005562 w3005563 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3005563 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3005562 w3005563 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g7 w3005562 w3005563 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g7 g8 w3005562 w3005563 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g7 g8 w3005562 w3005563 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 g8 w3005562 w3005563 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g7 g8 g9 w3005562 hR; omega)
  clear A3005561
  rcases hs3005564 with hs3005564 | hs3005564 | hs3005564
  ·
    have l3005565 := L2 (0) (s 0 + q) (by clear * - hs3005564; omega) (by clear * - m2 hs3005564; omega)
    have l3005566 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005564; omega) (by clear * - hs3005564; omega)
    have A3005567 := loc2t (s 7 + q)
    have w3005568 := Wc (s 7) (s 7 + q) (by ring)
    have w3005569 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3005570 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005567 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3005564; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3005569 hR; omega); (next => clear * - j7 g7 w3005569 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3005569 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3005569 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3005568 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w3005568 w3005569 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3005563 l3005566 w3005568 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3005563 l3005566 w3005568 hR; omega)
    clear A3005567
    have l3005571 := L0 (1) (s 7 + q) (by clear * - hs3005570; omega) (by clear * - hs3005570; omega)
    have l3005572 := L0 (1) (s 7 + q - 1) (by clear * - hs3005570; omega) (by clear * - hs3005570; omega)
    have A3005573 := loc2t (s 2 + q)
    have w3005574 := Wc (s 2) (s 2 + q) (by ring)
    have w3005575 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3005576 : s 2 + q = (s 6 + 0 * K) := by have hR := rT_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005573 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3005564; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 j9 p2 p8 p9 p0 g7 g8 g9 w3005562 w3005563 l3005565 l3005566 w3005569 l3005572 w3005575 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k6 p2 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g8 g9 w3005562 w3005563 l3005565 l3005566 w3005574 w3005575 hR; omega); (next => clear * - j1 j3 p1 p2 p3 g1 g3 w3005562 l3005565 w3005575 hR; omega); (next => clear * - j1 j3 p1 p2 p3 g1 g3 w3005562 l3005565 w3005575 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 p2 p5 p6 p7 p8 p9 p0 g5 g7 g8 g9 w3005562 w3005563 l3005565 l3005566 w3005574 w3005575 hR; omega); (next => clear * - j1 j5 p1 p2 p5 g1 g5 w3005562 l3005565 w3005574 w3005575 hR; omega); (next => clear * - j7 j8 j9 p2 p8 p9 p0 g7 g8 g9 w3005562 w3005563 l3005565 l3005566 w3005569 l3005572 w3005574 w3005575 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w3005568 l3005571 w3005575 hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w3005568 l3005571 w3005575 hR; omega); (next => clear * - j8 j9 p2 p8 p9 p0 g8 g9 w3005563 l3005566 w3005575 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3005562 l3005565 w3005569 l3005572 w3005574 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3005562 l3005565 w3005569 l3005572 w3005574 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 k6 p3 p4 p5 p6 p7 p0 g4 g5 g7 w3005562 l3005565 w3005568 l3005571 w3005574 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 k6 p3 p4 p5 p6 p7 p0 g4 g5 g7 w3005562 l3005565 w3005568 l3005571 w3005574 hR; omega)
    clear A3005573
    have l3005577 := L6 (0) (s 2 + q) (by clear * - hs3005576; omega) (by clear * - m6 hs3005576; omega)
    have l3005578 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs3005576; omega) (by clear * - hs3005576; omega)
    have A3005579 := loc2t (s 6 + q)
    have w3005580 := Wc (s 6) (s 6 + q) (by ring)
    have w3005581 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005579 (by clear * - hA m6 m7 m8 m9 hlast hs3005564 hs3005576; omega) (by clear * - m6 hs3005570; omega); clear * - j7 j8 j9 p2 p6 p8 p9 p0 g7 g8 g9 w3005563 l3005566 w3005569 l3005572 w3005575 l3005578 w3005581 hR; omega)
  ·
    have l3005582 := L3 (0) (s 0 + q) (by clear * - hs3005564; omega) (by clear * - m3 hs3005564; omega)
    have l3005583 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3005564; omega) (by clear * - hs3005564; omega)
    have A3005584 := loc2t (s 3 + q)
    have w3005585 := Wc (s 3) (s 3 + q) (by ring)
    have w3005586 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3005587 : s 3 + q = (s 6 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005584 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3005564; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 j6 j7 j8 j9 k6 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g8 g9 w3005562 w3005563 l3005582 l3005583 w3005586 hR; omega); (next => clear * - j4 p4 g4 w3005585 hR; omega); (next => clear * - j4 p4 g4 w3005585 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w3005585 w3005586 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w3005585 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p3 p7 p8 p9 p0 g7 g8 g9 w3005563 l3005583 w3005586 hR; omega); (next => clear * - j3 j7 p7 g3 g7 w3005585 w3005586 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k6 p3 p4 p5 p6 p7 g4 g5 g7 w3005562 w3005563 l3005582 l3005583 w3005585 w3005586 hR; omega); (next => clear * - j3 j8 p8 g3 g8 w3005585 w3005586 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k6 p3 p4 p5 p6 p7 p8 g4 g5 g7 g8 w3005562 w3005563 l3005582 l3005583 w3005585 w3005586 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k6 p3 p4 p5 p6 p7 p8 p0 g4 g5 g7 g8 w3005562 w3005563 l3005582 l3005583 w3005585 w3005586 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k6 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g8 g9 w3005562 l3005582 w3005585 hR; omega)
    clear A3005584
    have l3005588 := L6 (0) (s 3 + q) (by clear * - hs3005587; omega) (by clear * - m6 hs3005587; omega)
    have l3005589 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs3005587; omega) (by clear * - hs3005587; omega)
    have A3005590 := loc2t (s 1 + q)
    have w3005591 := Wc (s 1) (s 1 + q) (by ring)
    have w3005592 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3005593 : s 1 + q = (s 5 + 0 * K) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005590 (by clear * - m0 hs3005564; omega) (by clear * - m1 m2 hs3005587; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w3005591 hR; omega); (next => clear * - j2 j5 p2 p3 p5 g2 g5 w3005586 l3005589 w3005591 hR; omega); (next => clear * - j2 j5 p2 p3 p5 g2 g5 w3005586 l3005589 w3005591 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w3005562 l3005582 w3005592 hR; omega)
    clear A3005590
    have l3005594 := L5 (0) (s 1 + q) (by clear * - hs3005593; omega) (by clear * - m1 m2 hs3005587; omega)
    have l3005595 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs3005593; omega) (by clear * - hs3005593; omega)
    have A3005596 := loc2t (s 2 + q)
    have w3005597 := Wc (s 2) (s 2 + q) (by ring)
    have w3005598 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3005599 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m1 m2 hs3005587 hs3005593; omega
    clear A3005596
    have l3005600 := L5 (0) (s 2 + q) (by clear * - hs3005599; omega) (by clear * - hs3005599; omega)
    have l3005601 := L5 (0) (s 2 + q - 1) (by clear * - hs3005599; omega) (by clear * - hs3005599; omega)
    have A3005602 := loc2t (s 5 + q)
    have w3005603 := Wc (s 5) (s 5 + q) (by ring)
    have w3005604 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3005605 : s 5 + q = (s 8 + 0 * K) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005602 (by clear * - m3 m4 hs3005587; omega) (by clear * - hq1 hs3005593; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w3005585 l3005588 w3005603 hR; omega); (next => clear * - j2 j8 j9 p2 p8 p9 p0 g2 g8 g9 w3005563 l3005583 w3005591 l3005594 w3005603 hR; omega); (next => clear * - j2 j8 j9 p2 p8 p9 p0 g2 g8 g9 w3005563 l3005583 w3005591 l3005594 w3005603 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j6 j7 j8 k6 p1 p2 p5 p6 p7 p8 g2 g7 g8 w3005563 l3005583 w3005591 w3005592 l3005594 l3005595 w3005604 hR; omega); (next => clear * - j0 j2 j6 j7 j8 k6 p1 p2 p5 p6 p7 p8 g2 g7 g8 w3005563 l3005583 w3005591 w3005592 l3005594 l3005595 w3005604 hR; omega); (next => clear * - j0 j3 j4 j5 k3 p1 p4 p0 g4 g5 w3005586 l3005589 w3005592 l3005595 w3005604 hR; omega); (next => clear * - j0 j5 p0 g0 g5 w3005603 w3005604 hR; omega); (next => clear * - j0 j3 j4 j5 k3 p3 p4 p5 g4 g5 w3005563 l3005583 w3005603 hR; omega)
    clear A3005602
    have l3005606 := L8 (0) (s 5 + q) (by clear * - hs3005605; omega) (by clear * - m8 hs3005605; omega)
    have l3005607 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs3005605; omega) (by clear * - hs3005605; omega)
    have A3005608 := loc2t (s 6 + q)
    have w3005609 := Wc (s 6) (s 6 + q) (by ring)
    have w3005610 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005608 (by clear * - hA m8 m9 hlast hs3005564 hs3005587 hs3005593 hs3005605; omega) (by clear * - m6 m7 m8 m9 hlast hs3005564; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w3005585 l3005588 w3005609 hR; omega); (next => clear * - j4 j5 p3 p4 p5 g4 g5 w3005585 w3005586 l3005588 l3005589 w3005609 hR; omega); (next => clear * - j4 j5 p3 p4 p5 g4 g5 w3005585 w3005586 l3005588 l3005589 w3005609 hR; omega))
  ·
    have l3005611 := L6 (0) (s 0 + q) (by clear * - hs3005564; omega) (by clear * - m6 hs3005564; omega)
    have l3005612 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3005564; omega) (by clear * - hs3005564; omega)
    have A3005613 := loc2t (s 6 + q)
    have w3005614 := Wc (s 6) (s 6 + q) (by ring)
    have w3005615 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005613 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3005564; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 j9 p6 p7 p8 p9 p0 g7 g8 g9 w3005563 l3005612 w3005615 hR; omega); (next => clear * - j7 p7 g7 w3005614 hR; omega); (next => clear * - j7 p7 g7 w3005614 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j8 k2 k3 p1 p2 p3 p4 p5 p6 p8 g1 g4 g5 g8 w3005562 w3005563 l3005611 l3005612 w3005614 w3005615 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w3005614 hR; omega); (next => clear * - j7 j8 p6 p7 p8 p0 g7 g8 w3005563 l3005612 w3005614 w3005615 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w3005614 hR; omega))
theorem sub2724 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2725 := loc2t (s 6 + q)
  have w2726 := Wc (s 6) (s 6 + q) (by ring)
  have w2727 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs2728 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) := by have hR := rT_14_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2725 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w2727 hR; omega); (next => clear * - j6 g6 w2727 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w2726 w2727 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2726 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w2726 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w2726 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 p0 g1 g4 g5 g6 w2726 w2727 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g7 g8 g9 w2726 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j6 p2 g2 g6 w2726 w2727 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2726 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2727 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2727 hR; omega); (next => clear * - j5 p5 p6 g5 w2727 hR; omega); (next => clear * - j5 p5 p6 g5 w2727 hR; omega); (next => clear * - j6 p6 g6 w2726 hR; omega)
  clear A2725
  rcases hs2728 with hs2728 | hs2728 | hs2728 | hs2728
  ·
    have l2729 := L7 (0) (s 6 + q) (by clear * - hs2728; omega) (by clear * - hs2728; omega)
    have l2730 := L7 (0) (s 6 + q - 1) (by clear * - hs2728; omega) (by clear * - hs2728; omega)
    have A2731 := loc2t (s 3 + q)
    have w2732 := Wc (s 3) (s 3 + q) (by ring)
    have w2733 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2734 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2731 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 hs2728; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 p4 g4 w2732 hR; omega); (next => clear * - j4 p4 g4 w2732 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2732 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2732 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2726 w2727 l2729 l2730 w2732 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2726 w2727 l2729 l2730 w2732 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2727 l2730 w2732 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2727 l2730 w2732 hR; omega)
    clear A2731
    have l2735 := L3 (0) (s 3 + q) (by clear * - hs2734; omega) (by clear * - hs2734; omega)
    have l2736 := L3 (0) (s 3 + q - 1) (by clear * - hs2734; omega) (by clear * - hs2734; omega)
    have A2737 := loc2t (s 0 + q)
    have w2738 := Wc (s 0) (s 0 + q) (by ring)
    have w2739 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2740 : ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) := by clear * - hA m0 m1 m2 m4 m5 m8 m9 hlast hs2728 hs2734; omega
    clear A2737
    have l2741 := L3 (0) (s 0 + q) (by clear * - hs2740; omega) (by clear * - hs2740; omega)
    have l2742 := L3 (0) (s 0 + q - 1) (by clear * - hs2740; omega) (by clear * - hs2740; omega)
    have A2743 := loc2t (s 1 + q)
    have w2744 := Wc (s 1) (s 1 + q) (by ring)
    have w2745 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2743 (by clear * - hA m0 m4 m5 m8 m9 hlast hs2728 hs2734; omega) (by clear * - m1 m2 hs2734; omega); clear * - j2 j3 p2 p3 g2 g3 w2744 hR; omega)
  ·
    have l2746 := L1 (1) (s 6 + q) (by clear * - hs2728; omega) (by clear * - m1 hs2728; omega)
    have l2747 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs2728; omega) (by clear * - hs2728; omega)
    have A2748 := loc2t (s 0 + q)
    have w2749 := Wc (s 0) (s 0 + q) (by ring)
    have w2750 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_4_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2748 (by clear * - m6 m7 m8 m9 hlast hs2728; omega) (by clear * - hq1 m0 hs2728; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w2749 hR; omega); (next => clear * - j0 j2 j7 j8 j9 k2 p2 p7 p8 p9 p0 g7 g8 g9 w2726 l2746 w2749 hR; omega); (next => clear * - j0 j3 j4 j5 k3 p3 p4 p5 p6 g4 g5 w2727 l2747 w2750 hR; omega); (next => clear * - j0 j3 j4 j5 k3 p3 p4 p5 p6 g4 g5 w2727 l2747 w2750 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 w2727 l2747 w2750 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w2749 w2750 hR; omega); (next => clear * - j0 j5 p5 p6 g0 g5 w2727 l2747 w2750 hR; omega); (next => clear * - j0 j5 p5 p6 g0 g5 w2727 l2747 w2750 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 w2727 l2747 w2750 hR; omega))
  ·
    have l2751 := L1 (1) (s 6 + q) (by clear * - hs2728; omega) (by clear * - hs2728; omega)
    have l2752 := L1 (1) (s 6 + q - 1) (by clear * - hs2728; omega) (by clear * - hs2728; omega)
    have A2753 := loc2t (s 0 + q)
    have w2754 := Wc (s 0) (s 0 + q) (by ring)
    have w2755 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2756 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_4_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2753 (by clear * - m6 m7 m8 m9 hlast hs2728; omega) (by clear * - hq1 m0 hs2728; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w2754 hR; omega); (next => clear * - j0 j2 j7 j8 j9 k2 p2 p7 p8 p9 p0 g7 g8 g9 w2726 l2751 w2754 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 k2 k3 p2 p3 p4 p5 p6 g4 g5 g6 w2726 l2751 w2754 w2755 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 k2 k3 p2 p3 p4 p5 p6 g4 g5 g6 w2726 l2751 w2754 w2755 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w2754 w2755 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 k2 k3 p2 p3 p4 p5 p6 g4 g5 g6 w2726 l2751 w2754 w2755 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2754 w2755 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w2754 w2755 hR; omega)
    clear A2753
    have l2757 := L3 (0) (s 0 + q) (by clear * - hs2756; omega) (by clear * - m3 hs2756; omega)
    have l2758 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2756; omega) (by clear * - hs2756; omega)
    have A2759 := loc2t (s 1 + q)
    have w2760 := Wc (s 1) (s 1 + q) (by ring)
    have w2761 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2762 : s 1 + q = (s 5 + 0 * K) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2759 (by clear * - m0 hs2756; omega) (by clear * - hq1 hs2728; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w2760 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2726 l2751 w2760 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2726 l2751 w2760 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w2754 l2757 w2761 hR; omega)
    clear A2759
    have l2763 := L5 (0) (s 1 + q) (by clear * - hs2762; omega) (by clear * - hq1 hs2728; omega)
    have l2764 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs2762; omega) (by clear * - hs2762; omega)
    have A2765 := loc2t (s 2 + q)
    have w2766 := Wc (s 2) (s 2 + q) (by ring)
    have w2767 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2765 (by clear * - hs2728 hs2762; omega) (by clear * - hq1 m2 hs2756; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j7 j8 j9 k3 p3 p6 p7 p8 p9 p0 g7 g8 g9 w2726 w2727 l2751 l2752 w2754 l2757 w2766 hR; omega); (next => clear * - j2 j6 p2 g2 g6 w2727 l2752 w2766 hR; omega); (next => clear * - j2 j6 p2 g2 g6 w2727 l2752 w2766 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p3 p8 p9 p0 g8 g9 w2754 l2757 w2766 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p3 p8 p9 p0 g8 g9 w2754 l2757 w2766 hR; omega); (next => clear * - j0 j3 j4 j9 k3 p1 p3 p4 p9 p0 g4 g9 w2761 l2764 w2766 hR; omega); (next => clear * - j7 j8 p2 p7 p8 g7 g8 w2726 l2751 w2767 hR; omega); (next => clear * - j7 j8 p2 p7 p8 g7 g8 w2726 l2751 w2767 hR; omega); (next => clear * - j7 j8 j9 p2 p7 p8 p9 g7 g8 g9 w2726 l2751 w2767 hR; omega))
  ·
    have l2768 := L2 (1) (s 6 + q) (by clear * - hs2728; omega) (by clear * - hs2728; omega)
    have l2769 := L2 (1) (s 6 + q - 1) (by clear * - hs2728; omega) (by clear * - hs2728; omega)
    have A2770 := loc2t (s 0 + q)
    have w2771 := Wc (s 0) (s 0 + q) (by ring)
    have w2772 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2770 (by clear * - m6 m7 m8 m9 hlast hs2728; omega) (by clear * - hq1 m0 m1 hs2728; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 k3 p3 p4 p5 p6 g4 g5 w2727 l2769 w2771 w2772 hR; omega); (next => clear * - j0 j3 j7 j8 j9 k3 p3 p7 p8 p9 p0 g7 g8 g9 w2726 l2768 w2771 hR; omega); (next => clear * - j0 j3 j4 j5 k3 p3 p4 p5 p6 g4 g5 w2727 l2769 w2771 w2772 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w2771 w2772 hR; omega); (next => clear * - j0 j3 j4 j5 k3 p3 p4 p5 p6 g4 g5 w2727 l2769 w2771 w2772 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2771 w2772 hR; omega); (next => clear * - j0 j3 j4 j5 k3 p3 p4 p5 p6 g4 g5 w2727 l2769 w2771 w2772 hR; omega))
theorem sub1012257 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012233 : s 0 + q = (s 2 + 0 * K))
    (hs1012240 : s 2 - q = (s 0 + 0 * K))
    (hs1012247 : s 9 + q = (s 1 + 1 * K))
    (hs1012254 : s 1 - q = (s 9 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012231 := Wc (s 0) (s 0 + q) (by ring)
  have w1012232 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1012234 := L2 (0) (s 0 + q) (by clear * - hs1012233; omega) (by clear * - m2 hs1012233; omega)
  have l1012235 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1012233; omega) (by clear * - hs1012233; omega)
  have w1012238 := Wc (s 2 - q) (s 2) (by ring)
  have w1012239 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1012241 := L0 (0) (s 2 - q) (by clear * - hs1012233; omega) (by clear * - m0 hs1012233; omega)
  have l1012242 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1012233; omega) (by clear * - hs1012233; omega)
  have w1012245 := Wc (s 9) (s 9 + q) (by ring)
  have w1012246 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1012248 := L1 (1) (s 9 + q) (by clear * - hs1012247; omega) (by clear * - m1 hs1012247; omega)
  have l1012249 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1012247; omega) (by clear * - hs1012247; omega)
  have w1012252 := Wc (s 1 - q) (s 1) (by ring)
  have w1012253 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l1012255 := L9 (-1) (s 1 - q) (by clear * - hs1012247; omega) (by clear * - m9 hlast hs1012247; omega)
  have l1012256 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1012247; omega) (by clear * - hs1012254; omega)
  have A1012258 := loc2u (s 0 - q)
  have w1012259 := Wc (s 0 - q) (s 0) (by ring)
  have w1012260 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs1012261 : s 0 - q = (s 7 - 1 * K) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_6_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012258 (by clear * - hq1 hs1012233; omega) (by clear * - m0 hs1012247; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k7 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g9 w1012231 l1012234 w1012260 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k7 k8 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g9 w1012231 l1012234 w1012259 w1012260 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1012231 w1012232 l1012234 l1012235 w1012260 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1012231 l1012234 w1012260 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 k8 p5 p6 p7 p8 p9 p0 g5 g6 g9 w1012259 w1012260 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1012259 w1012260 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w1012259 w1012260 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p3 p4 p5 p6 g4 g5 g6 w1012231 l1012234 w1012259 w1012260 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p3 p4 p5 p6 g4 g5 g6 w1012231 l1012234 w1012259 w1012260 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 w1012259 w1012260 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1012260 hR; omega)
  clear A1012258
  rcases hs1012261 with hs1012261 | hs1012261
  ·
    have l1012262 := L7 (-1) (s 0 - q) (by clear * - hs1012261; omega) (by clear * - m7 hs1012261; omega)
    have l1012263 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1012261; omega) (by clear * - hs1012261; omega)
    have A1012264 := loc2t (s 4 + q)
    have w1012265 := Wc (s 4) (s 4 + q) (by ring)
    have w1012266 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1012267 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012264 (by clear * - hA m1 m2 m3 m7 m8 hs1012233 hs1012254 hs1012261; omega) (by clear * - m4 m5 m6 hs1012261; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j8 p3 p4 p8 p9 g3 g8 w1012231 l1012234 w1012246 l1012249 w1012266 hR; omega); (next => clear * - j3 j8 p3 p4 p8 p9 g3 g8 w1012231 l1012234 w1012246 l1012249 w1012266 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w1012260 l1012263 w1012265 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w1012231 l1012234 w1012266 hR; omega)
    clear A1012264
    have l1012268 := L8 (0) (s 4 + q) (by clear * - hs1012267; omega) (by clear * - hs1012267; omega)
    have l1012269 := L8 (0) (s 4 + q - 1) (by clear * - hs1012267; omega) (by clear * - hs1012267; omega)
    have A1012270 := loc2t (s 1 + q)
    have w1012271 := Wc (s 1) (s 1 + q) (by ring)
    have w1012272 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012273 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012270 (by clear * - hA m2 m3 hs1012233 hs1012247 hs1012261 hs1012267; omega) (by clear * - m1 m2 m3 hs1012267; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1012231 l1012234 w1012266 l1012269 w1012271 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1012231 l1012234 w1012266 l1012269 w1012271 hR; omega)
    clear A1012270
    have l1012274 := L7 (0) (s 1 + q) (by clear * - hs1012273; omega) (by clear * - hs1012273; omega)
    have l1012275 := L7 (0) (s 1 + q - 1) (by clear * - hs1012273; omega) (by clear * - hs1012273; omega)
    have A1012276 := loc2t (s 5 + q)
    have w1012277 := Wc (s 5) (s 5 + q) (by ring)
    have w1012278 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1012279 : s 5 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012276 (by clear * - m4 hs1012267; omega) (by clear * - m5 m6 hs1012261; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p5 g4 g5 w1012266 l1012269 w1012277 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p6 p0 g5 g6 w1012260 l1012263 w1012278 hR; omega)
    clear A1012276
    have l1012280 := L9 (0) (s 5 + q) (by clear * - hs1012279; omega) (by clear * - m5 m6 hs1012261; omega)
    have l1012281 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs1012267; omega) (by clear * - hs1012279; omega)
    have A1012282 := loc2t (s 6 + q)
    have w1012283 := Wc (s 6) (s 6 + q) (by ring)
    have w1012284 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1012285 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - m5 m6 hs1012261 hs1012279; omega
    clear A1012282
    have l1012286 := L9 (0) (s 6 + q) (by clear * - hs1012285; omega) (by clear * - hs1012285; omega)
    have l1012287 := L9 (0) (s 6 + q - 1) (by clear * - hs1012285; omega) (by clear * - hs1012285; omega)
    have A1012288 := loc2t (s 7 + q)
    have w1012289 := Wc (s 7) (s 7 + q) (by ring)
    have w1012290 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1012291 : s 7 + q = (s 0 + 1 * K) := by clear * - hs1012261; omega
    clear A1012288
    have l1012292 := L0 (1) (s 7 + q) (by clear * - hs1012261; omega) (by clear * - hs1012247 hs1012267 hs1012273; omega)
    have l1012293 := L9 (0) (s 7 + q - 1) (by clear * - m6 hs1012285; omega) (by clear * - hs1012291; omega)
    have A1012294 := loc2t (s 8 + q)
    have w1012295 := Wc (s 8) (s 8 + q) (by ring)
    have w1012296 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1012297 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by clear * - m7 hs1012247 hs1012261 hs1012267; omega
    clear A1012294
    have l1012298 := L0 (1) (s 8 + q) (by clear * - hs1012297; omega) (by clear * - hs1012297; omega)
    have l1012299 := L0 (1) (s 8 + q - 1) (by clear * - hs1012297; omega) (by clear * - hs1012297; omega)
    have A1012300 := loc2u (s 3 - q)
    have w1012301 := Wc (s 3 - q) (s 3) (by ring)
    have w1012302 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1012303 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - m2 m3 m4 m5 m6 hs1012233 hs1012273; omega
    clear A1012300
    have l1012304 := L0 (0) (s 3 - q) (by clear * - hs1012303; omega) (by clear * - hs1012303; omega)
    have l1012305 := L0 (0) (s 3 - q - 1) (by clear * - hs1012303; omega) (by clear * - hs1012303; omega)
    have A1012306 := loc2u (s 4 - q)
    have w1012307 := Wc (s 4 - q) (s 4) (by ring)
    have w1012308 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs1012309 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by clear * - m3 m4 m5 m6 hs1012273 hs1012303; omega
    clear A1012306
    have l1012310 := L0 (0) (s 4 - q) (by clear * - hs1012309; omega) (by clear * - hs1012309; omega)
    have l1012311 := L0 (0) (s 4 - q - 1) (by clear * - hs1012309; omega) (by clear * - hs1012309; omega)
    have A1012312 := loc2u (s 5 - q)
    have w1012313 := Wc (s 5 - q) (s 5) (by ring)
    have w1012314 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012312 (by clear * - m3 m4 hs1012303; omega) (by clear * - hA m3 m5 m6 hs1012247 hs1012261 hs1012267 hs1012303; omega); clear * - j4 j5 p5 p9 g4 g5 w1012246 l1012249 w1012266 l1012269 w1012313 hR; omega)
  ·
    have l1012315 := L8 (-1) (s 0 - q) (by clear * - hs1012261; omega) (by clear * - m0 hs1012247; omega)
    have l1012316 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1012261; omega) (by clear * - hs1012261; omega)
    have A1012317 := loc2t (s 2 + q)
    have w1012318 := Wc (s 2) (s 2 + q) (by ring)
    have w1012319 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1012320 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012317 (by clear * - hA m2 m3 m4 m5 m6 m7 hs1012233 hs1012261; omega) (by clear * - hq1 hs1012233; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p2 p9 g1 g9 w1012231 l1012234 w1012318 w1012319 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k7 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g9 w1012231 l1012234 w1012318 hR; omega)
    clear A1012317
    have l1012321 := L8 (0) (s 2 + q) (by clear * - hs1012320; omega) (by clear * - hs1012320; omega)
    have l1012322 := L8 (0) (s 2 + q - 1) (by clear * - hs1012320; omega) (by clear * - hs1012320; omega)
    have A1012323 := loc2t (s 1 + q)
    have w1012324 := Wc (s 1) (s 1 + q) (by ring)
    have w1012325 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012326 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by have hR := rT_17_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012323 (by clear * - hA hs1012233 hs1012247 hs1012261 hs1012320; omega) (by clear * - m1 hs1012320; omega); rcases hR with hR | hR; (next => clear * - j0 j1 j3 j4 j5 j6 j7 k3 k7 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 w1012260 l1012316 w1012318 w1012319 l1012321 l1012322 w1012325 hR; omega); (next => clear * - hR; omega)
    clear A1012323
    have l1012327 := L8 (0) (s 1 + q) (by clear * - hs1012326; omega) (by clear * - hs1012326; omega)
    have l1012328 := L8 (0) (s 1 + q - 1) (by clear * - hs1012326; omega) (by clear * - hs1012326; omega)
    have A1012329 := loc2t (s 3 + q)
    have w1012330 := Wc (s 3) (s 3 + q) (by ring)
    have w1012331 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012329 (by clear * - m1 m2 hs1012326; omega) (by clear * - m3 m4 m5 m6 m7 hs1012261; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 p2 p3 g1 g3 w1012231 l1012234 w1012319 l1012322 w1012330 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w1012231 l1012234 w1012330 hR; omega); (next => clear * - j1 j3 p1 p3 p0 g1 g3 w1012231 w1012232 l1012234 l1012235 w1012330 hR; omega))

theorem sub1012250 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012233 : s 0 + q = (s 2 + 0 * K))
    (hs1012240 : s 2 - q = (s 0 + 0 * K))
    (hs1012247 : s 9 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012231 := Wc (s 0) (s 0 + q) (by ring)
  have w1012232 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1012234 := L2 (0) (s 0 + q) (by clear * - hs1012233; omega) (by clear * - m2 hs1012233; omega)
  have l1012235 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1012233; omega) (by clear * - hs1012233; omega)
  have w1012238 := Wc (s 2 - q) (s 2) (by ring)
  have w1012239 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1012241 := L0 (0) (s 2 - q) (by clear * - hs1012233; omega) (by clear * - m0 hs1012233; omega)
  have l1012242 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1012233; omega) (by clear * - hs1012233; omega)
  have w1012245 := Wc (s 9) (s 9 + q) (by ring)
  have w1012246 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1012248 := L1 (1) (s 9 + q) (by clear * - hs1012247; omega) (by clear * - m1 hs1012247; omega)
  have l1012249 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1012247; omega) (by clear * - hs1012247; omega)
  have A1012251 := loc2u (s 1 - q)
  have w1012252 := Wc (s 1 - q) (s 1) (by ring)
  have w1012253 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs1012254 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1012247; omega
  clear A1012251
  have l1012255 := L9 (-1) (s 1 - q) (by clear * - hs1012247; omega) (by clear * - m9 hlast hs1012247; omega)
  have l1012256 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1012247; omega) (by clear * - hs1012254; omega)
  exact sub1012257 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012233 hs1012240 hs1012247 hs1012254

theorem sub1012243 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012233 : s 0 + q = (s 2 + 0 * K))
    (hs1012240 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012231 := Wc (s 0) (s 0 + q) (by ring)
  have w1012232 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1012234 := L2 (0) (s 0 + q) (by clear * - hs1012233; omega) (by clear * - m2 hs1012233; omega)
  have l1012235 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1012233; omega) (by clear * - hs1012233; omega)
  have w1012238 := Wc (s 2 - q) (s 2) (by ring)
  have w1012239 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1012241 := L0 (0) (s 2 - q) (by clear * - hs1012233; omega) (by clear * - m0 hs1012233; omega)
  have l1012242 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1012233; omega) (by clear * - hs1012233; omega)
  have A1012244 := loc2t (s 9 + q)
  have w1012245 := Wc (s 9) (s 9 + q) (by ring)
  have w1012246 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1012247 : s 9 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012244 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs1012233; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1012246 hR; omega); (next => clear * - j9 g9 w1012246 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g9 w1012245 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1012244
  rcases hs1012247 with hs1012247 | hs1012247
  ·
    have l1012248 := L1 (1) (s 9 + q) (by clear * - hs1012247; omega) (by clear * - m1 hs1012247; omega)
    have l1012249 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1012247; omega) (by clear * - hs1012247; omega)
    exact sub1012250 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012233 hs1012240 hs1012247
  ·
    have l1012332 := L1 (1) (s 9 + q) (by clear * - hs1012247; omega) (by clear * - hs1012247; omega)
    have l1012333 := L1 (1) (s 9 + q - 1) (by clear * - hs1012247; omega) (by clear * - hs1012247; omega)
    have A1012334 := loc2u (s 0 - q)
    have w1012335 := Wc (s 0 - q) (s 0) (by ring)
    have w1012336 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1012337 : s 0 - q = (s 8 - 1 * K) := by have hR := rU_6_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012334 (by clear * - hq1 hs1012233; omega) (by clear * - m0 hs1012247; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j9 p1 p0 g1 g9 w1012231 l1012234 w1012246 l1012333 w1012336 hR; omega); (next => clear * - j1 j9 p1 p0 g1 g9 w1012231 l1012234 w1012246 l1012333 w1012336 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1012231 w1012232 l1012234 l1012235 w1012336 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1012231 l1012234 w1012336 hR; omega); (next => clear * - j1 j9 p1 p0 g1 g9 w1012246 l1012333 w1012335 w1012336 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1012335 w1012336 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w1012335 w1012336 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p3 p4 p5 p6 g4 g5 g6 w1012231 l1012234 w1012335 w1012336 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p3 p4 p5 p6 g4 g5 g6 w1012231 l1012234 w1012335 w1012336 hR; omega); (next => clear * - j1 j8 p1 p8 p9 g1 g8 w1012246 l1012333 w1012335 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 w1012335 w1012336 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1012336 hR; omega)
    clear A1012334
    have l1012338 := L8 (-1) (s 0 - q) (by clear * - hs1012337; omega) (by clear * - m0 hs1012247; omega)
    have l1012339 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1012337; omega) (by clear * - hs1012337; omega)
    have A1012340 := loc2t (s 2 + q)
    have w1012341 := Wc (s 2) (s 2 + q) (by ring)
    have w1012342 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1012343 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012340 (by clear * - hA m2 m3 m4 m5 m6 m7 hs1012233 hs1012337; omega) (by clear * - hq1 hs1012233; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1012231 l1012234 w1012246 l1012333 w1012341 hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1012231 l1012234 w1012246 l1012333 w1012341 hR; omega)
    clear A1012340
    have l1012344 := L8 (0) (s 2 + q) (by clear * - hs1012343; omega) (by clear * - hs1012343; omega)
    have l1012345 := L8 (0) (s 2 + q - 1) (by clear * - hs1012343; omega) (by clear * - hs1012343; omega)
    have A1012346 := loc2t (s 3 + q)
    have w1012347 := Wc (s 3) (s 3 + q) (by ring)
    have w1012348 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012346 (by clear * - m2 hs1012343; omega) (by clear * - m3 m4 m5 m6 m7 hs1012337; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 p3 p9 g1 g3 w1012231 l1012234 w1012246 l1012333 w1012347 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w1012231 l1012234 w1012347 hR; omega); (next => clear * - j1 j3 p1 p3 p0 g1 g3 w1012231 w1012232 l1012234 l1012235 w1012347 hR; omega))

theorem sub1012236 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012233 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012231 := Wc (s 0) (s 0 + q) (by ring)
  have w1012232 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1012234 := L2 (0) (s 0 + q) (by clear * - hs1012233; omega) (by clear * - m2 hs1012233; omega)
  have l1012235 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1012233; omega) (by clear * - hs1012233; omega)
  have A1012237 := loc2u (s 2 - q)
  have w1012238 := Wc (s 2 - q) (s 2) (by ring)
  have w1012239 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs1012240 : s 2 - q = (s 0 + 0 * K) := by clear * - hs1012233; omega
  clear A1012237
  have l1012241 := L0 (0) (s 2 - q) (by clear * - hs1012233; omega) (by clear * - m0 hs1012233; omega)
  have l1012242 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1012233; omega) (by clear * - hs1012233; omega)
  exact sub1012243 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012233 hs1012240

theorem sub1012351 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012233 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012231 := Wc (s 0) (s 0 + q) (by ring)
  have w1012232 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1012349 := L3 (0) (s 0 + q) (by clear * - hs1012233; omega) (by clear * - m3 hs1012233; omega)
  have l1012350 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1012233; omega) (by clear * - hs1012233; omega)
  have A1012352 := loc2u (s 3 - q)
  have w1012353 := Wc (s 3 - q) (s 3) (by ring)
  have w1012354 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs1012355 : s 3 - q = (s 0 + 0 * K) := by clear * - hs1012233; omega
  clear A1012352
  have l1012356 := L0 (0) (s 3 - q) (by clear * - hs1012233; omega) (by clear * - m0 hs1012233; omega)
  have l1012357 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1012233; omega) (by clear * - hs1012233; omega)
  have A1012358 := loc2t (s 9 + q)
  have w1012359 := Wc (s 9) (s 9 + q) (by ring)
  have w1012360 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1012361 : s 9 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by have hR := rT_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012358 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs1012233; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1012360 hR; omega); (next => clear * - j9 g9 w1012360 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k7 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g9 w1012232 l1012350 w1012359 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j9 p2 p0 g2 g9 w1012232 l1012350 w1012360 hR; omega); (next => clear * - j2 j9 p2 p0 g2 g9 w1012232 l1012350 w1012360 hR; omega); (next => clear * - hR; omega)
  clear A1012358
  rcases hs1012361 with hs1012361 | hs1012361
  ·
    have l1012362 := L1 (1) (s 9 + q) (by clear * - hs1012361; omega) (by clear * - m1 hs1012361; omega)
    have l1012363 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1012361; omega) (by clear * - hs1012361; omega)
    have A1012364 := loc2u (s 1 - q)
    have w1012365 := Wc (s 1 - q) (s 1) (by ring)
    have w1012366 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1012367 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1012361; omega
    clear A1012364
    have l1012368 := L9 (-1) (s 1 - q) (by clear * - hs1012361; omega) (by clear * - m9 hlast hs1012361; omega)
    have l1012369 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1012361; omega) (by clear * - hs1012361; omega)
    have A1012370 := loc2u (s 2 - q)
    have w1012371 := Wc (s 2 - q) (s 2) (by ring)
    have w1012372 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1012373 : ((s 9 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by clear * - m1 m2 hs1012233 hs1012361; omega
    clear A1012370
    have l1012374 := L9 (-1) (s 2 - q) (by clear * - hs1012373; omega) (by clear * - hs1012373; omega)
    have l1012375 := L9 (-1) (s 2 - q - 1) (by clear * - hs1012373; omega) (by clear * - hs1012373; omega)
    have A1012376 := loc2t (s 1 + q)
    have w1012377 := Wc (s 1) (s 1 + q) (by ring)
    have w1012378 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012379 : s 1 + q = (s 4 + 0 * K) ∨ s 1 + q = (s 5 + 0 * K) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012376 (by clear * - m0 hs1012233; omega) (by clear * - hq1 hs1012361; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1012377 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j5 j6 j7 j8 j9 k7 k8 p1 p2 p5 p6 p7 p8 p9 p0 g2 g5 g6 g9 w1012232 l1012350 w1012377 w1012378 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w1012231 l1012349 w1012378 hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w1012231 l1012349 w1012378 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 g4 g5 g6 w1012231 l1012349 w1012378 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 g4 g5 g6 w1012231 l1012349 w1012378 hR; omega); (next => clear * - j0 j2 j4 j5 j6 j7 k7 p1 p2 p4 p5 p6 p7 g2 g4 g5 g6 w1012231 w1012232 l1012349 l1012350 w1012377 w1012378 hR; omega); (next => clear * - j0 j2 j4 j5 j6 j7 k7 p1 p2 p4 p5 p6 p7 p9 g2 g4 g5 g6 w1012231 w1012232 l1012349 l1012350 w1012360 l1012363 w1012377 w1012378 hR; omega); (next => clear * - j2 j9 p2 p9 p0 g2 g9 w1012232 l1012350 w1012377 hR; omega)
    clear A1012376
    rcases hs1012379 with hs1012379 | hs1012379
    ·
      have l1012380 := L4 (0) (s 1 + q) (by clear * - hs1012379; omega) (by clear * - m4 hs1012379; omega)
      have l1012381 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs1012233; omega) (by clear * - hs1012379; omega)
      have A1012382 := loc2t (s 4 + q)
      have w1012383 := Wc (s 4) (s 4 + q) (by ring)
      have w1012384 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012382 (by clear * - hA m4 m5 m6 m7 m8 hs1012361 hs1012379; omega) (by clear * - m4 m5 m6 m7 m8 hs1012361; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1012359 l1012362 w1012384 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1012359 l1012362 w1012384 hR; omega); (next => clear * - j0 j2 j5 j6 j7 j8 j9 k7 k8 p2 p5 p6 p7 p8 p9 p0 g2 g5 g6 g9 w1012232 l1012350 w1012377 l1012380 w1012383 hR; omega))
    ·
      have l1012385 := L5 (0) (s 1 + q) (by clear * - hs1012379; omega) (by clear * - m5 hs1012379; omega)
      have l1012386 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs1012379; omega) (by clear * - hs1012379; omega)
      have A1012387 := loc2t (s 3 + q)
      have w1012388 := Wc (s 3) (s 3 + q) (by ring)
      have w1012389 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1012390 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012387 (by clear * - m1 m2 hs1012379; omega) (by clear * - hq1 hs1012233; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1012377 l1012385 w1012388 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012388 hR; omega); (next => clear * - j2 j3 j6 p2 p3 p6 g2 g3 g6 w1012377 l1012385 w1012388 hR; omega); (next => clear * - j2 j6 p2 p3 p6 g2 g6 w1012377 l1012385 w1012389 hR; omega); (next => clear * - j0 j2 j4 j6 j7 k7 p1 p2 p4 p6 p7 g2 g4 g6 w1012232 l1012350 w1012377 w1012378 l1012385 l1012386 w1012388 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k7 k8 p1 p3 p4 p5 p6 p7 p8 g4 g5 g6 w1012232 l1012350 w1012378 l1012386 w1012388 w1012389 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1012359 l1012362 w1012388 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1012359 l1012362 w1012388 hR; omega)
      clear A1012387
      have l1012391 := L8 (0) (s 3 + q) (by clear * - hs1012390; omega) (by clear * - m8 hs1012390; omega)
      have l1012392 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs1012390; omega) (by clear * - hs1012390; omega)
      have A1012393 := loc2t (s 5 + q)
      have w1012394 := Wc (s 5) (s 5 + q) (by ring)
      have w1012395 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      exfalso; (have hR := rT_21_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012393 (by clear * - hA m8 hs1012233 hs1012367 hs1012379 hs1012390; omega) (by clear * - m5 m6 m7 m8 hs1012367; omega); rcases hR with hR | hR; (next => clear * - j1 j5 p1 g1 g5 w1012359 l1012362 w1012394 w1012395 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1012231 l1012349 w1012394 hR; omega))
  ·
    have l1012396 := L2 (1) (s 9 + q) (by clear * - hs1012361; omega) (by clear * - hs1012361; omega)
    have l1012397 := L2 (1) (s 9 + q - 1) (by clear * - hs1012361; omega) (by clear * - hs1012361; omega)
    have A1012398 := loc2u (s 0 - q)
    have w1012399 := Wc (s 0 - q) (s 0) (by ring)
    have w1012400 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1012401 : s 0 - q = (s 8 - 1 * K) := by have hR := rU_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012398 (by clear * - hq1 hs1012233; omega) (by clear * - m0 m1 hs1012361; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j9 p3 p0 g3 g9 w1012360 l1012397 w1012400 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w1012399 w1012400 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 k8 p5 p6 p7 p8 p9 p0 g5 g6 g9 w1012399 w1012400 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1012231 l1012349 w1012399 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1012231 l1012349 w1012399 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012231 l1012349 w1012399 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012231 l1012349 w1012399 hR; omega); (next => clear * - j4 j5 j6 j8 p4 p5 p6 p8 p9 g4 g5 g6 g8 w1012231 w1012232 l1012349 l1012350 w1012360 l1012397 w1012399 w1012400 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k7 p4 p5 p6 p7 g4 g5 g6 w1012231 l1012349 w1012399 w1012400 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1012400 hR; omega)
    clear A1012398
    have l1012402 := L8 (-1) (s 0 - q) (by clear * - hs1012401; omega) (by clear * - m0 m1 hs1012361; omega)
    have l1012403 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1012401; omega) (by clear * - hs1012401; omega)
    have A1012404 := loc2t (s 3 + q)
    have w1012405 := Wc (s 3) (s 3 + q) (by ring)
    have w1012406 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1012407 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012404 (by clear * - hA m3 m4 m5 m6 m7 hs1012233 hs1012401; omega) (by clear * - hq1 hs1012233; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 k7 p4 p5 p6 p7 p0 g4 g5 g6 w1012231 l1012349 w1012400 l1012403 w1012405 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k7 p4 p5 p6 p7 p0 g4 g5 g6 w1012231 l1012349 w1012400 l1012403 w1012405 hR; omega)
    clear A1012404
    have l1012408 := L8 (0) (s 3 + q) (by clear * - hs1012407; omega) (by clear * - hs1012407; omega)
    have l1012409 := L8 (0) (s 3 + q - 1) (by clear * - hs1012407; omega) (by clear * - hs1012407; omega)
    have A1012410 := loc2t (s 1 + q)
    have w1012411 := Wc (s 1) (s 1 + q) (by ring)
    have w1012412 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012413 : s 1 + q = (s 4 + 0 * K) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012410 (by clear * - m0 hs1012233; omega) (by clear * - hq1 m1 hs1012361; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1012411 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j5 j6 j7 j8 k7 k8 p1 p2 p3 p5 p6 p7 p8 g2 g3 g5 g6 w1012232 l1012350 w1012405 l1012408 w1012411 w1012412 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k7 k8 p1 p4 p5 p6 p7 p8 p9 g4 g5 g6 w1012232 l1012350 w1012360 l1012397 w1012405 l1012408 w1012412 hR; omega); (next => clear * - j0 j3 j4 j5 k3 p1 p3 p4 p5 g4 g5 w1012232 l1012350 w1012412 hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w1012231 l1012349 w1012412 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p1 p3 p4 p5 p6 g4 g5 g6 w1012232 l1012350 w1012412 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 g4 g5 g6 w1012231 l1012349 w1012412 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 k7 p1 p3 p4 p5 p6 p7 g4 g5 g6 w1012232 l1012350 w1012400 l1012403 w1012412 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1012405 l1012408 w1012411 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1012405 l1012408 w1012411 hR; omega)
    clear A1012410
    have l1012414 := L4 (0) (s 1 + q) (by clear * - hs1012413; omega) (by clear * - m4 hs1012413; omega)
    have l1012415 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs1012233; omega) (by clear * - hs1012413; omega)
    have A1012416 := loc2t (s 6 + q)
    have w1012417 := Wc (s 6) (s 6 + q) (by ring)
    have w1012418 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012416 (by clear * - m3 m4 m5 hs1012407; omega) (by clear * - m6 m7 hs1012401; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 j5 p2 p3 p5 p6 g2 g3 g5 w1012405 l1012408 w1012411 l1012414 w1012418 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p5 p6 g2 g3 g5 w1012405 l1012408 w1012411 l1012414 w1012418 hR; omega); (next => clear * - j2 j5 j6 p2 p5 p6 p0 g2 g5 g6 w1012232 l1012350 w1012411 l1012414 w1012417 hR; omega))

theorem sub1012229 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1012230 := loc2t (s 0 + q)
  have w1012231 := Wc (s 0) (s 0 + q) (by ring)
  have w1012232 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1012233 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012230 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g9 w1012232 hR; omega); (next => clear * - j1 p1 g1 w1012231 hR; omega); (next => clear * - j1 p1 g1 w1012231 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k7 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g9 w1012231 w1012232 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k7 k8 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g9 w1012231 w1012232 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w1012231 w1012232 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 k8 p5 p6 p7 p8 p9 p0 g5 g6 g9 w1012231 w1012232 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1012231 w1012232 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w1012231 w1012232 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w1012231 w1012232 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w1012231 w1012232 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 w1012231 w1012232 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1012232 hR; omega); (next => clear * - j9 p9 p0 g9 w1012232 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g9 w1012231 hR; omega)
  clear A1012230
  rcases hs1012233 with hs1012233 | hs1012233 | hs1012233 | hs1012233
  ·
    have l1012234 := L2 (0) (s 0 + q) (by clear * - hs1012233; omega) (by clear * - m2 hs1012233; omega)
    have l1012235 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1012233; omega) (by clear * - hs1012233; omega)
    exact sub1012236 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012233
  ·
    have l1012349 := L3 (0) (s 0 + q) (by clear * - hs1012233; omega) (by clear * - m3 hs1012233; omega)
    have l1012350 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1012233; omega) (by clear * - hs1012233; omega)
    exact sub1012351 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012233
  ·
    have l1012419 := L7 (0) (s 0 + q) (by clear * - hs1012233; omega) (by clear * - m7 hs1012233; omega)
    have l1012420 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs1012233; omega) (by clear * - hs1012233; omega)
    have A1012421 := loc2u (s 0 - q)
    have w1012422 := Wc (s 0 - q) (s 0) (by ring)
    have w1012423 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012421 (by clear * - hq1 hs1012233; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w1012231 w1012232 l1012419 l1012420 w1012423 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w1012231 w1012232 l1012419 l1012420 w1012423 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w1012232 l1012420 w1012422 w1012423 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 p0 g1 g4 g5 g6 w1012232 l1012420 w1012422 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 p0 g1 g4 g5 g6 w1012232 l1012420 w1012422 hR; omega))
  ·
    have l1012424 := L8 (0) (s 0 + q) (by clear * - hs1012233; omega) (by clear * - m8 hs1012233; omega)
    have l1012425 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1012233; omega) (by clear * - hs1012233; omega)
    have A1012426 := loc2t (s 7 + q)
    have w1012427 := Wc (s 7) (s 7 + q) (by ring)
    have w1012428 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1012429 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012426 (by clear * - m0 m1 m2 m3 m4 m5 m6 hs1012233; omega) (by clear * - hq1 m7 hs1012233; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 g7 w1012231 w1012232 l1012424 l1012425 w1012428 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 g7 w1012231 w1012232 l1012424 l1012425 w1012428 hR; omega); (next => clear * - hR; omega)
    clear A1012426
    have l1012430 := L9 (0) (s 7 + q) (by clear * - hs1012429; omega) (by clear * - hs1012429; omega)
    have l1012431 := L9 (0) (s 7 + q - 1) (by clear * - hs1012429; omega) (by clear * - hs1012429; omega)
    have A1012432 := loc2t (s 3 + q)
    have w1012433 := Wc (s 3) (s 3 + q) (by ring)
    have w1012434 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1012435 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012432 (by clear * - m0 m1 m2 hs1012233; omega) (by clear * - m3 m4 m5 m6 hs1012429; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012428 l1012431 w1012433 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012428 l1012431 w1012433 hR; omega)
    clear A1012432
    have l1012436 := L8 (0) (s 3 + q) (by clear * - hs1012435; omega) (by clear * - hs1012435; omega)
    have l1012437 := L8 (0) (s 3 + q - 1) (by clear * - hs1012435; omega) (by clear * - hs1012435; omega)
    have A1012438 := loc2t (s 1 + q)
    have w1012439 := Wc (s 1) (s 1 + q) (by ring)
    have w1012440 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012438 (by clear * - m0 hs1012233; omega) (by clear * - m1 m2 hs1012435; omega); clear * - j2 j3 p2 p3 g2 g3 w1012433 l1012436 w1012439 hR; omega)
theorem sub2006519 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2006520 := loc2t (s 0 + q)
  have w2006521 := Wc (s 0) (s 0 + q) (by ring)
  have w2006522 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2006523 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006520 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g8 w2006522 hR; omega); (next => clear * - j1 p1 g1 w2006521 hR; omega); (next => clear * - j1 p1 g1 w2006521 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k7 k9 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 w2006521 w2006522 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k7 k9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 w2006521 w2006522 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w2006521 w2006522 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 k9 p5 p6 p7 p8 p9 p0 g5 g6 g8 w2006521 w2006522 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2006521 w2006522 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w2006521 w2006522 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w2006521 w2006522 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w2006521 w2006522 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 w2006521 w2006522 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g6 g8 w2006521 w2006522 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g6 g8 w2006521 w2006522 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g8 w2006521 w2006522 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g8 w2006521 hR; omega)
  clear A2006520
  rcases hs2006523 with hs2006523 | hs2006523 | hs2006523
  ·
    have l2006524 := L2 (0) (s 0 + q) (by clear * - hs2006523; omega) (by clear * - m2 hs2006523; omega)
    have l2006525 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2006523; omega) (by clear * - hs2006523; omega)
    have A2006526 := loc2u (s 0 - q)
    have w2006527 := Wc (s 0 - q) (s 0) (by ring)
    have w2006528 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2006529 : s 0 - q = (s 7 - 1 * K) := by have hR := rU_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006526 (by clear * - hq1 hs2006523; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k7 k9 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 w2006521 l2006524 w2006528 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k7 k9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 w2006521 l2006524 w2006527 w2006528 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2006521 l2006524 w2006528 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2006521 l2006524 w2006528 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 k9 p5 p6 p7 p8 p9 p0 g5 g6 g8 w2006527 w2006528 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2006527 w2006528 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w2006527 w2006528 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w2006527 w2006528 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p3 p4 p5 p6 g4 g5 g6 w2006521 l2006524 w2006527 w2006528 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 w2006527 w2006528 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k3 k7 p3 p4 p5 p6 p7 p8 g4 g5 g6 g8 w2006521 l2006524 w2006527 w2006528 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k3 k7 p3 p4 p5 p6 p7 p8 g4 g5 g6 g8 w2006521 l2006524 w2006527 w2006528 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g8 w2006527 w2006528 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g8 w2006527 hR; omega)
    clear A2006526
    have l2006530 := L7 (-1) (s 0 - q) (by clear * - hs2006529; omega) (by clear * - m7 hs2006529; omega)
    have l2006531 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs2006529; omega) (by clear * - hs2006529; omega)
    have A2006532 := loc2t (s 2 + q)
    have w2006533 := Wc (s 2) (s 2 + q) (by ring)
    have w2006534 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2006535 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006532 (by clear * - hA m2 m3 m4 m5 m6 hs2006523 hs2006529; omega) (by clear * - m2 m3 m4 m5 m6 hs2006529; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j8 p8 g2 g8 w2006533 w2006534 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k7 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 g9 w2006521 l2006524 w2006533 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p3 p4 p5 p6 p0 g4 g5 g6 w2006521 l2006524 w2006528 l2006531 w2006533 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p3 p4 p5 p6 p0 g4 g5 g6 w2006521 l2006524 w2006528 l2006531 w2006533 hR; omega)
    clear A2006532
    have l2006536 := L7 (0) (s 2 + q) (by clear * - hs2006535; omega) (by clear * - hs2006535; omega)
    have l2006537 := L7 (0) (s 2 + q - 1) (by clear * - hs2006535; omega) (by clear * - hs2006535; omega)
    have A2006538 := loc2t (s 3 + q)
    have w2006539 := Wc (s 3) (s 3 + q) (by ring)
    have w2006540 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006538 (by clear * - m2 hs2006535; omega) (by clear * - m3 m4 m5 m6 hs2006529; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j3 p1 p2 p3 g1 g3 w2006521 l2006524 w2006534 l2006537 w2006539 hR; omega); (next => clear * - j1 j3 j8 p1 p2 p3 p8 g1 g3 g8 w2006521 l2006524 w2006534 l2006537 w2006539 hR; omega); (next => clear * - j1 j3 j8 p1 p2 p3 p8 g1 g3 g8 w2006521 l2006524 w2006534 l2006537 w2006539 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w2006521 l2006524 w2006539 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w2006521 l2006524 w2006539 hR; omega))
  ·
    have l2006541 := L3 (0) (s 0 + q) (by clear * - hs2006523; omega) (by clear * - m3 hs2006523; omega)
    have l2006542 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2006523; omega) (by clear * - hs2006523; omega)
    have A2006543 := loc2u (s 0 - q)
    have w2006544 := Wc (s 0 - q) (s 0) (by ring)
    have w2006545 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2006546 : s 0 - q = (s 7 - 1 * K) := by have hR := rU_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006543 (by clear * - hq1 hs2006523; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 j6 j7 j8 j9 k7 k9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 w2006521 l2006541 w2006545 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w2006544 w2006545 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 k9 p5 p6 p7 p8 p9 p0 g5 g6 g8 w2006544 w2006545 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006521 l2006541 w2006544 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006521 l2006541 w2006544 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006521 l2006541 w2006544 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006521 l2006541 w2006544 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 k7 p4 p5 p6 p7 g4 g5 g6 w2006521 l2006541 w2006544 w2006545 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 g4 g5 g6 g8 w2006521 l2006541 w2006544 w2006545 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 g4 g5 g6 g8 w2006521 l2006541 w2006544 w2006545 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 p0 g4 g5 g6 g8 w2006521 l2006541 w2006544 w2006545 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k7 k9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 w2006521 l2006541 w2006544 hR; omega)
    clear A2006543
    have l2006547 := L7 (-1) (s 0 - q) (by clear * - hs2006546; omega) (by clear * - m7 hs2006546; omega)
    have l2006548 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs2006546; omega) (by clear * - hs2006546; omega)
    have A2006549 := loc2t (s 3 + q)
    have w2006550 := Wc (s 3) (s 3 + q) (by ring)
    have w2006551 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006549 (by clear * - hA m0 m1 m2 hs2006523 hs2006546; omega) (by clear * - m3 m4 m5 m6 hs2006546; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w2006522 l2006542 w2006545 l2006548 w2006550 w2006551 hR; omega); (next => clear * - j3 j8 p8 g3 g8 w2006550 w2006551 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w2006522 l2006542 w2006545 l2006548 w2006550 w2006551 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w2006545 l2006548 w2006550 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w2006545 l2006548 w2006550 hR; omega))
  ·
    have l2006552 := L7 (0) (s 0 + q) (by clear * - hs2006523; omega) (by clear * - m7 hs2006523; omega)
    have l2006553 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs2006523; omega) (by clear * - hs2006523; omega)
    have A2006554 := loc2t (s 3 + q)
    have w2006555 := Wc (s 3) (s 3 + q) (by ring)
    have w2006556 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2006557 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006554 (by clear * - m0 m1 m2 hs2006523; omega) (by clear * - hq1 m3 m4 m5 m6 hs2006523; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j8 p8 g3 g8 w2006555 w2006556 hR; omega); (next => clear * - j4 j5 j6 j9 p4 p5 p6 p9 p0 g4 g5 g6 g9 w2006522 l2006553 w2006555 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w2006522 l2006553 w2006555 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w2006522 l2006553 w2006555 hR; omega)
    clear A2006554
    have l2006558 := L7 (0) (s 3 + q) (by clear * - hs2006557; omega) (by clear * - hs2006557; omega)
    have l2006559 := L7 (0) (s 3 + q - 1) (by clear * - hs2006557; omega) (by clear * - hs2006557; omega)
    have A2006560 := loc2t (s 1 + q)
    have w2006561 := Wc (s 1) (s 1 + q) (by ring)
    have w2006562 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006560 (by clear * - m0 hs2006523; omega) (by clear * - m1 m2 hs2006557; omega); clear * - j2 j3 p2 p3 g2 g3 w2006555 l2006558 w2006561 hR; omega)
theorem sub3005616 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3005617 := loc2t (s 0 + q)
  have w3005618 := Wc (s 0) (s 0 + q) (by ring)
  have w3005619 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3005620 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005617 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g8 g9 w3005619 hR; omega); (next => clear * - j1 p1 g1 w3005618 hR; omega); (next => clear * - j1 p1 g1 w3005618 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k7 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 g9 w3005618 w3005619 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k7 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 g9 w3005618 w3005619 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w3005618 w3005619 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 p5 p6 p7 p8 p9 p0 g5 g6 g8 g9 w3005618 w3005619 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3005618 w3005619 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w3005618 w3005619 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w3005618 w3005619 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w3005618 w3005619 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 w3005618 w3005619 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g6 g8 w3005618 w3005619 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g6 g8 w3005618 w3005619 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g8 w3005618 w3005619 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g8 g9 w3005618 hR; omega)
  clear A3005617
  rcases hs3005620 with hs3005620 | hs3005620 | hs3005620
  ·
    have l3005621 := L2 (0) (s 0 + q) (by clear * - hs3005620; omega) (by clear * - m2 hs3005620; omega)
    have l3005622 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005620; omega) (by clear * - hs3005620; omega)
    have A3005623 := loc2u (s 0 - q)
    have w3005624 := Wc (s 0 - q) (s 0) (by ring)
    have w3005625 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3005626 : s 0 - q = (s 7 - 1 * K) := by have hR := rU_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005623 (by clear * - hq1 hs3005620; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k7 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 g9 w3005618 l3005621 w3005625 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k7 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 g9 w3005618 l3005621 w3005624 w3005625 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w3005618 l3005621 w3005625 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w3005618 l3005621 w3005625 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 p5 p6 p7 p8 p9 p0 g5 g6 g8 g9 w3005624 w3005625 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3005624 w3005625 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w3005624 w3005625 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w3005624 w3005625 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p3 p4 p5 p6 g4 g5 g6 w3005618 l3005621 w3005624 w3005625 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 w3005624 w3005625 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k3 k7 p3 p4 p5 p6 p7 p8 g4 g5 g6 g8 w3005618 l3005621 w3005624 w3005625 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k3 k7 p3 p4 p5 p6 p7 p8 g4 g5 g6 g8 w3005618 l3005621 w3005624 w3005625 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g8 w3005624 w3005625 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k7 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 g9 w3005618 l3005621 w3005624 hR; omega)
    clear A3005623
    have l3005627 := L7 (-1) (s 0 - q) (by clear * - hs3005626; omega) (by clear * - m7 hs3005626; omega)
    have l3005628 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3005626; omega) (by clear * - hs3005626; omega)
    have A3005629 := loc2t (s 2 + q)
    have w3005630 := Wc (s 2) (s 2 + q) (by ring)
    have w3005631 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3005632 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005629 (by clear * - hA m2 m3 m4 m5 m6 hs3005620 hs3005626; omega) (by clear * - hq1 hs3005620; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p2 p8 p9 p0 g8 g9 w3005619 l3005622 w3005631 hR; omega); (next => clear * - j2 j8 p8 g2 g8 w3005630 w3005631 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p3 p4 p5 p6 p0 g4 g5 g6 w3005618 l3005621 w3005625 l3005628 w3005630 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p3 p4 p5 p6 p0 g4 g5 g6 w3005618 l3005621 w3005625 l3005628 w3005630 hR; omega)
    clear A3005629
    have l3005633 := L8 (0) (s 2 + q) (by clear * - hs3005632; omega) (by clear * - hs3005632; omega)
    have l3005634 := L8 (0) (s 2 + q - 1) (by clear * - hs3005632; omega) (by clear * - hs3005632; omega)
    have A3005635 := loc2t (s 3 + q)
    have w3005636 := Wc (s 3) (s 3 + q) (by ring)
    have w3005637 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005635 (by clear * - m2 hs3005632; omega) (by clear * - m3 m4 m5 m6 hs3005626; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 p2 p3 g1 g3 w3005618 l3005621 w3005631 l3005634 w3005636 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w3005618 l3005621 w3005636 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w3005618 l3005621 w3005636 hR; omega))
  ·
    have l3005638 := L3 (0) (s 0 + q) (by clear * - hs3005620; omega) (by clear * - m3 hs3005620; omega)
    have l3005639 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3005620; omega) (by clear * - hs3005620; omega)
    have A3005640 := loc2t (s 3 + q)
    have w3005641 := Wc (s 3) (s 3 + q) (by ring)
    have w3005642 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3005643 : s 3 + q = (s 7 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005640 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3005620; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 j6 j7 j8 j9 k7 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 g9 w3005618 w3005619 l3005638 l3005639 w3005642 hR; omega); (next => clear * - j4 p4 g4 w3005641 hR; omega); (next => clear * - j4 p4 g4 w3005641 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w3005641 w3005642 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w3005641 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005641 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005641 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 k7 p3 p4 p5 p6 p7 g4 g5 g6 w3005618 w3005619 l3005638 l3005639 w3005641 w3005642 hR; omega); (next => clear * - j3 j8 p8 g3 g8 w3005641 w3005642 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k7 p3 p4 p5 p6 p7 p8 g4 g5 g6 g8 w3005618 w3005619 l3005638 l3005639 w3005641 w3005642 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g8 w3005618 w3005619 l3005638 l3005639 w3005641 w3005642 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k7 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g8 g9 w3005618 l3005638 w3005641 hR; omega)
    clear A3005640
    have l3005644 := L7 (0) (s 3 + q) (by clear * - hs3005643; omega) (by clear * - m7 hs3005643; omega)
    have l3005645 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs3005643; omega) (by clear * - hs3005643; omega)
    have A3005646 := loc2t (s 1 + q)
    have w3005647 := Wc (s 1) (s 1 + q) (by ring)
    have w3005648 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005646 (by clear * - m0 hs3005620; omega) (by clear * - m1 m2 hs3005643; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w3005647 hR; omega); (next => clear * - j2 j5 j6 p2 p3 p5 p6 g2 g5 g6 w3005642 l3005645 w3005647 hR; omega); (next => clear * - j2 j5 j6 p2 p3 p5 p6 g2 g5 g6 w3005642 l3005645 w3005647 hR; omega); (next => clear * - j2 j6 p2 p3 p6 g2 g6 w3005642 l3005645 w3005647 hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w3005618 l3005638 w3005648 hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w3005618 l3005638 w3005648 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 g4 g5 g6 w3005618 l3005638 w3005648 hR; omega))
  ·
    have l3005649 := L7 (0) (s 0 + q) (by clear * - hs3005620; omega) (by clear * - m7 hs3005620; omega)
    have l3005650 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3005620; omega) (by clear * - hs3005620; omega)
    have A3005651 := loc2t (s 7 + q)
    have w3005652 := Wc (s 7) (s 7 + q) (by ring)
    have w3005653 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005651 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3005620; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p7 p8 p9 p0 g8 g9 w3005619 l3005650 w3005653 hR; omega); (next => clear * - j8 p8 g8 w3005652 hR; omega); (next => clear * - j8 p8 g8 w3005652 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 p0 g1 g4 g5 g6 w3005618 w3005619 l3005649 l3005650 w3005652 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 p0 g1 g4 g5 g6 w3005618 w3005619 l3005649 l3005650 w3005652 hR; omega))
theorem sub2773 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2774 := loc2t (s 0 + q)
  have w2775 := Wc (s 0) (s 0 + q) (by ring)
  have w2776 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2777 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2774 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k8 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g7 w2776 hR; omega); (next => clear * - j1 p1 g1 w2775 hR; omega); (next => clear * - j1 p1 g1 w2775 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k8 k9 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 w2775 w2776 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k8 k9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 w2775 w2776 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w2775 w2776 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k8 k9 p5 p6 p7 p8 p9 p0 g5 g6 g7 w2775 w2776 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2775 w2776 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w2775 w2776 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w2775 w2776 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w2775 w2776 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 g7 w2775 w2776 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 g7 w2775 w2776 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j9 k2 k3 p1 p2 p3 p4 p5 p6 p7 p9 p0 g1 g4 g5 g6 g7 g9 w2775 w2776 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k8 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g6 g7 w2775 w2776 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g7 w2775 w2776 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k8 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g7 w2775 hR; omega)
  clear A2774
  rcases hs2777 with hs2777 | hs2777
  ·
    have l2778 := L2 (0) (s 0 + q) (by clear * - hs2777; omega) (by clear * - m2 hs2777; omega)
    have l2779 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2777; omega) (by clear * - hs2777; omega)
    have A2780 := loc2t (s 7 + q)
    have w2781 := Wc (s 7) (s 7 + q) (by ring)
    have w2782 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2783 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2780 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs2777; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w2782 hR; omega); (next => clear * - j7 g7 w2782 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w2781 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w2781 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 p3 p4 p5 p6 p7 p0 g4 g5 g6 g7 w2775 l2778 w2781 w2782 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 g9 w2775 l2778 w2781 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p2 p8 p9 p0 g8 g9 w2775 l2778 w2781 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p2 p8 p9 p0 g8 g9 w2775 l2778 w2781 hR; omega)
    clear A2780
    have l2784 := L8 (0) (s 7 + q) (by clear * - hs2783; omega) (by clear * - hs2783; omega)
    have l2785 := L8 (0) (s 7 + q - 1) (by clear * - hs2783; omega) (by clear * - hs2783; omega)
    have A2786 := loc2t (s 2 + q)
    have w2787 := Wc (s 2) (s 2 + q) (by ring)
    have w2788 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2786 (by clear * - hA m0 m1 m9 hlast hs2777 hs2783; omega) (by clear * - m2 m3 m4 m5 m6 hs2783; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 k3 p2 p3 p4 p5 p6 p7 g4 g5 g6 g7 w2775 w2776 l2778 l2779 w2787 w2788 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j9 k3 p3 p4 p5 p6 p7 p9 p0 g4 g5 g6 g7 g9 w2775 l2778 w2781 l2784 w2787 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 p2 p3 p4 p5 p6 p7 g4 g5 g6 g7 w2775 w2776 l2778 l2779 w2781 l2784 w2787 w2788 hR; omega))
  ·
    have l2789 := L3 (0) (s 0 + q) (by clear * - hs2777; omega) (by clear * - m3 hs2777; omega)
    have l2790 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2777; omega) (by clear * - hs2777; omega)
    have A2791 := loc2t (s 3 + q)
    have w2792 := Wc (s 3) (s 3 + q) (by ring)
    have w2793 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2794 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2791 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2777; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 p4 g4 w2792 hR; omega); (next => clear * - j4 p4 g4 w2792 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w2792 w2793 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2792 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2792 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2792 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2792 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2792 hR; omega); (next => clear * - j4 j5 j6 j7 j9 p3 p4 p5 p6 p7 p9 p0 g4 g5 g6 g7 g9 w2776 l2790 w2792 w2793 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k8 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2775 w2776 l2789 l2790 w2792 w2793 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 w2775 w2776 l2789 l2790 w2792 w2793 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k8 k9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 w2775 l2789 w2792 hR; omega)
    clear A2791
    have l2795 := L3 (0) (s 3 + q) (by clear * - hs2794; omega) (by clear * - hs2794; omega)
    have l2796 := L3 (0) (s 3 + q - 1) (by clear * - hs2794; omega) (by clear * - hs2794; omega)
    have A2797 := loc2t (s 1 + q)
    have w2798 := Wc (s 1) (s 1 + q) (by ring)
    have w2799 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2797 (by clear * - m0 hs2777; omega) (by clear * - m1 m2 hs2794; omega); clear * - j2 j3 p2 p3 g2 g3 w2798 hR; omega)
theorem sub1012441 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1012442 := loc2t (s 0 + q)
  have w1012443 := Wc (s 0) (s 0 + q) (by ring)
  have w1012444 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1012445 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012442 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g7 g9 w1012444 hR; omega); (next => clear * - j1 p1 g1 w1012443 hR; omega); (next => clear * - j1 p1 g1 w1012443 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g9 w1012443 w1012444 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k8 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g9 w1012443 w1012444 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w1012443 w1012444 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k8 p5 p6 p7 p8 p9 p0 g5 g6 g7 g9 w1012443 w1012444 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1012443 w1012444 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w1012443 w1012444 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w1012443 w1012444 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w1012443 w1012444 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 g7 w1012443 w1012444 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 g7 w1012443 w1012444 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k8 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g6 g7 w1012443 w1012444 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g7 w1012443 w1012444 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g7 g9 w1012443 hR; omega)
  clear A1012442
  rcases hs1012445 with hs1012445 | hs1012445 | hs1012445
  ·
    have l1012446 := L2 (0) (s 0 + q) (by clear * - hs1012445; omega) (by clear * - m2 hs1012445; omega)
    have l1012447 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1012445; omega) (by clear * - hs1012445; omega)
    have A1012448 := loc2u (s 0 - q)
    have w1012449 := Wc (s 0 - q) (s 0) (by ring)
    have w1012450 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1012451 : s 0 - q = (s 8 - 1 * K) := by have hR := rU_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012448 (by clear * - hq1 hs1012445; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g9 w1012443 l1012446 w1012450 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k8 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g9 w1012443 l1012446 w1012449 w1012450 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1012443 l1012446 w1012450 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1012443 l1012446 w1012450 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k8 p5 p6 p7 p8 p9 p0 g5 g6 g7 g9 w1012449 w1012450 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1012449 w1012450 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w1012449 w1012450 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w1012449 w1012450 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p3 p4 p5 p6 g4 g5 g6 w1012443 l1012446 w1012449 w1012450 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 p3 p4 p5 p6 p7 g4 g5 g6 g7 w1012443 l1012446 w1012449 w1012450 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 p3 p4 p5 p6 p7 g4 g5 g6 g7 w1012443 l1012446 w1012449 w1012450 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k3 k8 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 w1012443 l1012446 w1012449 w1012450 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g7 w1012449 w1012450 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g9 w1012443 l1012446 w1012449 hR; omega)
    clear A1012448
    have l1012452 := L8 (-1) (s 0 - q) (by clear * - hs1012451; omega) (by clear * - m8 hs1012451; omega)
    have l1012453 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1012451; omega) (by clear * - hs1012451; omega)
    have A1012454 := loc2t (s 2 + q)
    have w1012455 := Wc (s 2) (s 2 + q) (by ring)
    have w1012456 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1012457 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012454 (by clear * - hA m2 m3 m4 m5 m6 m7 hs1012445 hs1012451; omega) (by clear * - m2 m3 m4 m5 m6 m7 hs1012451; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 p3 p4 p5 p6 p7 p0 g4 g5 g6 g7 w1012443 l1012446 w1012450 l1012453 w1012455 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 p3 p4 p5 p6 p7 p0 g4 g5 g6 g7 w1012443 l1012446 w1012450 l1012453 w1012455 hR; omega)
    clear A1012454
    have l1012458 := L8 (0) (s 2 + q) (by clear * - hs1012457; omega) (by clear * - hs1012457; omega)
    have l1012459 := L8 (0) (s 2 + q - 1) (by clear * - hs1012457; omega) (by clear * - hs1012457; omega)
    have A1012460 := loc2t (s 3 + q)
    have w1012461 := Wc (s 3) (s 3 + q) (by ring)
    have w1012462 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012460 (by clear * - m2 hs1012457; omega) (by clear * - m3 m4 m5 m6 m7 hs1012451; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 p2 p3 g1 g3 w1012443 l1012446 w1012456 l1012459 w1012461 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w1012443 l1012446 w1012461 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w1012443 l1012446 w1012461 hR; omega))
  ·
    have l1012463 := L3 (0) (s 0 + q) (by clear * - hs1012445; omega) (by clear * - m3 hs1012445; omega)
    have l1012464 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1012445; omega) (by clear * - hs1012445; omega)
    have A1012465 := loc2t (s 3 + q)
    have w1012466 := Wc (s 3) (s 3 + q) (by ring)
    have w1012467 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1012468 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012465 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012445; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 j6 j7 j8 j9 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g9 w1012443 w1012444 l1012463 l1012464 w1012467 hR; omega); (next => clear * - j4 p4 g4 w1012466 hR; omega); (next => clear * - j4 p4 g4 w1012466 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w1012466 w1012467 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1012466 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012466 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012466 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w1012466 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w1012466 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k8 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 w1012443 w1012444 l1012463 l1012464 w1012466 w1012467 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 w1012443 w1012444 l1012463 l1012464 w1012466 w1012467 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k8 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g9 w1012443 l1012463 w1012466 hR; omega)
    clear A1012465
    have l1012469 := L8 (0) (s 3 + q) (by clear * - hs1012468; omega) (by clear * - m8 hs1012468; omega)
    have l1012470 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs1012468; omega) (by clear * - hs1012468; omega)
    have A1012471 := loc2t (s 1 + q)
    have w1012472 := Wc (s 1) (s 1 + q) (by ring)
    have w1012473 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012471 (by clear * - m0 hs1012445; omega) (by clear * - m1 m2 hs1012468; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1012472 hR; omega); (next => clear * - j2 j5 j6 j7 p2 p3 p5 p6 p7 g2 g5 g6 g7 w1012467 l1012470 w1012472 hR; omega); (next => clear * - j2 j5 j6 j7 p2 p3 p5 p6 p7 g2 g5 g6 g7 w1012467 l1012470 w1012472 hR; omega); (next => clear * - j2 j6 j7 p2 p3 p6 p7 g2 g6 g7 w1012467 l1012470 w1012472 hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w1012443 l1012463 w1012473 hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w1012443 l1012463 w1012473 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 g4 g5 g6 w1012443 l1012463 w1012473 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 g4 g5 g6 w1012443 l1012463 w1012473 hR; omega); (next => clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 g4 g5 g6 g7 w1012443 l1012463 w1012473 hR; omega))
  ·
    have l1012474 := L8 (0) (s 0 + q) (by clear * - hs1012445; omega) (by clear * - m8 hs1012445; omega)
    have l1012475 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1012445; omega) (by clear * - hs1012445; omega)
    have A1012476 := loc2t (s 3 + q)
    have w1012477 := Wc (s 3) (s 3 + q) (by ring)
    have w1012478 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1012479 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012476 (by clear * - m0 m1 m2 hs1012445; omega) (by clear * - hq1 m3 m4 m5 m6 m7 hs1012445; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p0 g4 g5 g6 g7 w1012444 l1012475 w1012477 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p0 g4 g5 g6 g7 w1012444 l1012475 w1012477 hR; omega)
    clear A1012476
    have l1012480 := L8 (0) (s 3 + q) (by clear * - hs1012479; omega) (by clear * - hs1012479; omega)
    have l1012481 := L8 (0) (s 3 + q - 1) (by clear * - hs1012479; omega) (by clear * - hs1012479; omega)
    have A1012482 := loc2t (s 1 + q)
    have w1012483 := Wc (s 1) (s 1 + q) (by ring)
    have w1012484 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012482 (by clear * - m0 hs1012445; omega) (by clear * - m1 m2 hs1012479; omega); clear * - j2 j3 p2 p3 g2 g3 w1012477 l1012480 w1012483 hR; omega)
theorem sub2006563 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2006564 := loc2t (s 0 + q)
  have w2006565 := Wc (s 0) (s 0 + q) (by ring)
  have w2006566 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2006567 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006564 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g7 g8 w2006566 hR; omega); (next => clear * - j1 p1 g1 w2006565 hR; omega); (next => clear * - j1 p1 g1 w2006565 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k9 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 w2006565 w2006566 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 w2006565 w2006566 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w2006565 w2006566 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 w2006565 w2006566 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2006565 w2006566 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w2006565 w2006566 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w2006565 w2006566 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w2006565 w2006566 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 g7 w2006565 w2006566 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 g7 w2006565 w2006566 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g6 g7 g8 w2006565 w2006566 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g6 g7 g8 w2006565 w2006566 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g7 g8 w2006565 w2006566 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g7 g8 w2006565 hR; omega)
  clear A2006564
  rcases hs2006567 with hs2006567 | hs2006567
  ·
    have l2006568 := L2 (0) (s 0 + q) (by clear * - hs2006567; omega) (by clear * - m2 hs2006567; omega)
    have l2006569 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2006567; omega) (by clear * - hs2006567; omega)
    have A2006570 := loc2u (s 0 - q)
    have w2006571 := Wc (s 0 - q) (s 0) (by ring)
    have w2006572 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006570 (by clear * - hq1 hs2006567; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k9 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 w2006565 l2006568 w2006572 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 w2006565 l2006568 w2006571 w2006572 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2006565 l2006568 w2006572 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2006565 l2006568 w2006572 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 w2006571 w2006572 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2006571 w2006572 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w2006571 w2006572 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w2006571 w2006572 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p3 p4 p5 p6 g4 g5 g6 w2006565 l2006568 w2006571 w2006572 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 p3 p4 p5 p6 p7 g4 g5 g6 g7 w2006565 l2006568 w2006571 w2006572 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 p3 p4 p5 p6 p7 g4 g5 g6 g7 w2006565 l2006568 w2006571 w2006572 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k3 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w2006565 l2006568 w2006571 w2006572 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k3 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w2006565 l2006568 w2006571 w2006572 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k3 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w2006565 l2006568 w2006571 w2006572 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k9 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 w2006565 l2006568 w2006571 hR; omega))
  ·
    have l2006573 := L3 (0) (s 0 + q) (by clear * - hs2006567; omega) (by clear * - m3 hs2006567; omega)
    have l2006574 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2006567; omega) (by clear * - hs2006567; omega)
    have A2006575 := loc2t (s 3 + q)
    have w2006576 := Wc (s 3) (s 3 + q) (by ring)
    have w2006577 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006575 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2006567; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 j6 j7 j8 j9 k9 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 w2006565 w2006566 l2006573 l2006574 w2006577 hR; omega); (next => clear * - j4 p4 g4 w2006576 hR; omega); (next => clear * - j4 p4 g4 w2006576 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w2006576 w2006577 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006576 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006576 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006576 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2006576 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2006576 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w2006576 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w2006576 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w2006566 l2006574 w2006576 w2006577 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 w2006565 l2006573 w2006576 hR; omega))
theorem sub3005654 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3005655 := loc2t (s 0 + q)
  have w3005656 := Wc (s 0) (s 0 + q) (by ring)
  have w3005657 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3005658 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005655 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g7 g8 g9 w3005657 hR; omega); (next => clear * - j1 p1 g1 w3005656 hR; omega); (next => clear * - j1 p1 g1 w3005656 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 g9 w3005656 w3005657 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 j7 j8 j9 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 g9 w3005657 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w3005656 w3005657 hR; omega); (next => clear * - j5 j6 j7 j8 j9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 g9 w3005657 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3005656 w3005657 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 g1 g4 g5 w3005656 w3005657 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w3005656 w3005657 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w3005656 w3005657 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 g7 w3005656 w3005657 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 p1 p2 p3 p4 p5 p6 p7 g1 g4 g5 g6 g7 w3005656 w3005657 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g6 g7 g8 w3005656 w3005657 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 p1 p2 p3 p4 p5 p6 p7 p8 g1 g4 g5 g6 g7 g8 w3005656 w3005657 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g7 g8 w3005656 w3005657 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g7 g8 g9 w3005656 hR; omega)
  clear A3005655
  rcases hs3005658 with hs3005658 | hs3005658
  ·
    have l3005659 := L2 (0) (s 0 + q) (by clear * - hs3005658; omega) (by clear * - m2 hs3005658; omega)
    have l3005660 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005658; omega) (by clear * - hs3005658; omega)
    have A3005661 := loc2t (s 2 + q)
    have w3005662 := Wc (s 2) (s 2 + q) (by ring)
    have w3005663 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005661 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3005658; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 g9 w3005656 w3005657 l3005659 l3005660 w3005663 hR; omega); (next => clear * - j4 j5 j6 j7 j8 j9 p2 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 g9 w3005657 l3005660 w3005662 w3005663 hR; omega); (next => clear * - j1 j3 p1 p2 p3 g1 g3 w3005656 l3005659 w3005663 hR; omega); (next => clear * - j1 j3 p1 p2 p3 g1 g3 w3005656 l3005659 w3005663 hR; omega); (next => clear * - j5 j6 j7 j8 j9 p2 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 g9 w3005657 l3005660 w3005663 hR; omega); (next => clear * - j0 j3 j4 j5 k3 p2 p3 p4 p5 g4 g5 w3005656 w3005657 l3005659 l3005660 w3005662 w3005663 hR; omega); (next => clear * - j6 j7 j8 j9 p2 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3005657 l3005660 w3005663 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p2 p3 p4 p5 p6 g4 g5 g6 w3005656 w3005657 l3005659 l3005660 w3005662 w3005663 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k3 p2 p3 p4 p5 p6 g4 g5 g6 w3005656 w3005657 l3005659 l3005660 w3005662 w3005663 hR; omega); (next => clear * - j2 j7 p7 g2 g7 w3005662 w3005663 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 p2 p3 p4 p5 p6 p7 g4 g5 g6 g7 w3005656 w3005657 l3005659 l3005660 w3005662 w3005663 hR; omega); (next => clear * - j2 j8 p8 g2 g8 w3005662 w3005663 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k3 p2 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w3005656 w3005657 l3005659 l3005660 w3005662 w3005663 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k3 p2 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w3005656 w3005657 l3005659 l3005660 w3005662 w3005663 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 p3 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 g9 w3005656 l3005659 w3005662 hR; omega))
  ·
    have l3005664 := L3 (0) (s 0 + q) (by clear * - hs3005658; omega) (by clear * - m3 hs3005658; omega)
    have l3005665 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3005658; omega) (by clear * - hs3005658; omega)
    have A3005666 := loc2t (s 1 + q)
    have w3005667 := Wc (s 1) (s 1 + q) (by ring)
    have w3005668 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005666 (by clear * - m0 hs3005658; omega) (by clear * - hq1 m1 m2 hs3005658; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w3005667 hR; omega); (next => clear * - j2 j5 j6 j7 j8 j9 p2 p5 p6 p7 p8 p9 p0 g2 g5 g6 g7 g8 g9 w3005657 l3005665 w3005667 hR; omega); (next => clear * - j2 j5 j6 j7 j8 j9 p2 p5 p6 p7 p8 p9 p0 g2 g5 g6 g7 g8 g9 w3005657 l3005665 w3005667 hR; omega); (next => clear * - j2 j6 j7 j8 j9 p2 p6 p7 p8 p9 p0 g2 g6 g7 g8 g9 w3005657 l3005665 w3005667 hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w3005656 l3005664 w3005668 hR; omega); (next => clear * - j4 j5 p1 p4 p5 g4 g5 w3005656 l3005664 w3005668 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 g4 g5 g6 w3005656 l3005664 w3005668 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 g4 g5 g6 w3005656 l3005664 w3005668 hR; omega); (next => clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 g4 g5 g6 g7 w3005656 l3005664 w3005668 hR; omega); (next => clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 g4 g5 g6 g7 w3005656 l3005664 w3005668 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p1 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w3005656 l3005664 w3005668 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p1 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w3005656 l3005664 w3005668 hR; omega); (next => clear * - j4 j5 j6 j7 j8 j9 p1 p4 p5 p6 p7 p8 p9 g4 g5 g6 g7 g8 g9 w3005656 l3005664 w3005668 hR; omega))
theorem sub2800 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2801 := loc2t (s 1 + q)
  have w2802 := Wc (s 1) (s 1 + q) (by ring)
  have w2803 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs2804 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by have hR := rT_4_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2801 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2803 hR; omega); (next => clear * - j1 g1 w2803 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j4 j5 j6 j7 j8 j9 k2 p1 p2 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g8 g9 w2802 w2803 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g5 g6 g7 g8 g9 w2803 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2802 w2803 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 p1 p5 p6 p7 p8 p9 p0 g0 g5 g6 g7 g8 g9 w2803 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2802 w2803 hR; omega); (next => clear * - j0 j6 j7 j8 j9 p1 p6 p7 p8 p9 p0 g0 g6 g7 g8 g9 w2803 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2802 w2803 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g8 g9 w2803 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2802 w2803 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2803 hR; omega); (next => clear * - j1 j8 p8 g1 g8 w2802 w2803 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2803 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2803 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w2802 hR; omega); (next => clear * - j1 p1 g1 w2802 hR; omega)
  clear A2801
  rcases hs2804 with hs2804 | hs2804
  ·
    have l2805 := L2 (0) (s 1 + q) (by clear * - hs2804; omega) (by clear * - hs2804; omega)
    have l2806 := L2 (0) (s 1 + q - 1) (by clear * - hs2804; omega) (by clear * - hs2804; omega)
    have A2807 := loc2t (s 3 + q)
    have w2808 := Wc (s 3) (s 3 + q) (by ring)
    have w2809 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_8_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2807 (by clear * - hq1 hq2; omega) (by clear * - m0 m3 m4 m5 m6 m7 m8 m9 hlast hs2804; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2809 hR; omega); (next => clear * - j3 g3 w2809 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 p1 p3 p5 p6 p7 p8 p9 p0 g0 g5 g6 g7 g8 g9 w2803 l2806 w2809 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w2808 w2809 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2808 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2808 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2808 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2808 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2808 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w2808 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w2808 hR; omega); (next => clear * - j4 j5 j6 j7 j8 j9 p4 p5 p6 p7 p8 p9 g4 g5 g6 g7 g8 g9 w2808 hR; omega); (next => clear * - j4 j5 j6 j7 j8 j9 p4 p5 p6 p7 p8 p9 g4 g5 g6 g7 g8 g9 w2808 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w2808 w2809 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2802 l2805 w2808 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 p1 p4 p5 p6 p7 p8 p9 p0 g0 g4 g5 g6 g7 g8 g9 w2802 w2803 l2805 l2806 w2808 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 p1 p4 p5 p6 p7 p8 p9 p0 g0 g4 g5 g6 g7 g8 g9 w2802 w2803 l2805 l2806 w2808 hR; omega); (next => clear * - j3 p3 g3 w2808 hR; omega); (next => clear * - j3 p3 g3 w2808 hR; omega))
  ·
    have l2810 := L9 (0) (s 1 + q) (by clear * - hs2804; omega) (by clear * - hs2804; omega)
    have l2811 := L9 (0) (s 1 + q - 1) (by clear * - hs2804; omega) (by clear * - hs2804; omega)
    have A2812 := loc2t (s 3 + q)
    have w2813 := Wc (s 3) (s 3 + q) (by ring)
    have w2814 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2812 (by clear * - m1 m2 hs2804; omega) (by clear * - hq1 m3 m4 m5 m6 m7 m8 hs2804; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 j6 j7 j8 j9 p4 p5 p6 p7 p8 p9 g4 g5 g6 g7 g8 g9 w2813 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w2813 w2814 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p2 p3 p0 g1 g3 w2803 l2811 w2813 hR; omega))
theorem sub1012485 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1012486 := loc2t (s 3 + q)
  have w1012487 := Wc (s 3) (s 3 + q) (by ring)
  have w1012488 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1012489 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 3 + q ∧ s 3 + q < (s 1 + 1 * K)) ∨ s 3 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by have hR := rT_8_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012486 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w1012488 hR; omega); (next => clear * - j3 g3 w1012488 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 p5 g3 g5 w1012487 w1012488 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1012487 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012487 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012487 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w1012487 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w1012487 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w1012487 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w1012487 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 p0 g0 g3 w1012487 w1012488 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w1012487 hR; omega); (next => clear * - j3 p3 g3 w1012487 hR; omega)
  clear A1012486
  rcases hs1012489 with hs1012489 | hs1012489 | hs1012489 | hs1012489 | hs1012489 | hs1012489
  ·
    have l1012490 := L4 (0) (s 3 + q) (by clear * - hs1012489; omega) (by clear * - hs1012489; omega)
    have l1012491 := L4 (0) (s 3 + q - 1) (by clear * - hs1012489; omega) (by clear * - hs1012489; omega)
    have A1012492 := loc2u (s 9 - q)
    have w1012493 := Wc (s 9 - q) (s 9) (by ring)
    have w1012494 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs1012495 : ((s 7 + 0 * K) < s 9 - q ∧ s 9 - q < (s 8 + 0 * K)) := by have hR := rU_28_38 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012492 (by clear * - m5 m6 m7 m8 hs1012489; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j5 j6 j7 j8 p5 p6 p7 p8 p9 g3 g5 g6 g7 g8 w1012488 l1012491 w1012494 hR; omega); (next => clear * - j3 j5 j6 j7 j8 p5 p6 p7 p8 p9 g3 g5 g6 g7 g8 w1012488 l1012491 w1012494 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 p9 g5 g6 g7 g8 w1012494 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 p9 g5 g6 g7 g8 w1012494 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1012494 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1012494 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012494 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1012494 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1012493 hR; omega); (next => clear * - j9 p9 g9 w1012493 hR; omega)
    clear A1012492
    have l1012496 := L7 (0) (s 9 - q) (by clear * - hs1012495; omega) (by clear * - hs1012495; omega)
    have l1012497 := L7 (0) (s 9 - q - 1) (by clear * - hs1012495; omega) (by clear * - hs1012495; omega)
    have A1012498 := loc2t (s 0 + q)
    have w1012499 := Wc (s 0) (s 0 + q) (by ring)
    have w1012500 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012498 (by clear * - hA m0 m1 m2 m5 m6 m9 hlast hs1012489 hs1012495; omega) (by clear * - m0 m1 m2 hs1012489; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1012499 w1012500 hR; omega); (next => clear * - j0 j5 j6 j7 p5 p6 p7 p0 g0 g5 g6 g7 w1012493 l1012496 w1012499 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p0 g5 g6 g7 w1012493 l1012496 w1012500 hR; omega))
  ·
    have l1012501 := L9 (0) (s 3 + q) (by clear * - hs1012489; omega) (by clear * - m9 hlast hs1012489; omega)
    have l1012502 := L8 (0) (s 3 + q - 1) (by clear * - m8 hs1012489; omega) (by clear * - hs1012489; omega)
    have A1012503 := loc2t (s 9 + q)
    have w1012504 := Wc (s 9) (s 9 + q) (by ring)
    have w1012505 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1012506 : s 9 + q = (s 1 + 1 * K) := by have hR := rT_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012503 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012489; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 j7 j8 p4 p5 p6 p7 p8 p9 g4 g5 g6 g7 g8 w1012487 l1012501 w1012505 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p4 p5 p6 p7 p8 p9 g4 g5 g6 g7 g8 w1012487 l1012501 w1012505 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p4 p5 p6 p7 p8 p9 g4 g5 g6 g7 g8 w1012487 l1012501 w1012504 w1012505 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 j7 j8 p4 p5 p6 p7 p8 p9 g4 g5 g6 g7 g8 w1012487 l1012501 w1012504 w1012505 hR; omega); (next => clear * - j2 j4 j5 j6 j7 j8 p2 p4 p5 p6 p7 p8 p9 g2 g4 g5 g6 g7 g8 w1012487 l1012501 w1012504 w1012505 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w1012487 w1012488 l1012501 l1012502 w1012504 hR; omega)
    clear A1012503
    have l1012507 := L1 (1) (s 9 + q) (by clear * - hs1012506; omega) (by clear * - m1 hs1012506; omega)
    have l1012508 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1012506; omega) (by clear * - hs1012506; omega)
    have A1012509 := loc2t (s 0 + q)
    have w1012510 := Wc (s 0) (s 0 + q) (by ring)
    have w1012511 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1012512 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012509 (by clear * - m9 hlast hs1012506; omega) (by clear * - m0 m1 m2 hs1012489; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1012510 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 j7 j8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w1012487 w1012488 l1012501 l1012502 w1012511 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1012510 w1012511 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1012487 l1012501 w1012510 hR; omega); (next => clear * - j0 j2 j5 j6 j7 j8 k2 p2 p3 p5 p6 p7 p8 p0 g5 g6 g7 g8 w1012488 l1012502 w1012504 l1012507 w1012510 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 p9 g5 g6 g7 g8 w1012505 l1012508 w1012510 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1012505 l1012508 w1012510 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w1012487 l1012501 w1012511 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w1012487 l1012501 w1012511 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w1012487 l1012501 w1012511 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w1012487 l1012501 w1012511 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p0 g4 g5 g6 g7 w1012487 l1012501 w1012511 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p0 g4 g5 g6 g7 w1012487 l1012501 w1012511 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w1012487 l1012501 w1012511 hR; omega)
    clear A1012509
    have l1012513 := L2 (0) (s 0 + q) (by clear * - hs1012512; omega) (by clear * - m2 hs1012512; omega)
    have l1012514 := L1 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1012506; omega) (by clear * - hs1012512; omega)
    have A1012515 := loc2t (s 1 + q)
    have w1012516 := Wc (s 1) (s 1 + q) (by ring)
    have w1012517 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012515 (by clear * - hA m3 m4 m5 m6 m7 m8 hs1012489 hs1012506; omega) (by clear * - hq1 hs1012506; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1012487 l1012501 w1012517 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1012487 l1012501 w1012517 hR; omega); (next => clear * - j5 j6 j7 j8 p1 p5 p6 p7 p8 p9 g5 g6 g7 g8 w1012505 l1012508 w1012517 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1012516 w1012517 hR; omega); (next => clear * - j6 j7 j8 p1 p6 p7 p8 p9 g6 g7 g8 w1012505 l1012508 w1012517 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012487 l1012501 w1012504 l1012507 w1012516 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012487 l1012501 w1012504 l1012507 w1012516 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w1012487 l1012501 w1012504 l1012507 w1012516 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w1012487 l1012501 w1012504 l1012507 w1012516 hR; omega); (next => clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 p9 g4 g5 g6 g7 w1012487 l1012501 w1012504 w1012505 l1012507 l1012508 w1012516 w1012517 hR; omega); (next => clear * - j4 j5 j6 j7 j8 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w1012487 l1012501 w1012504 l1012507 w1012516 hR; omega))
  ·
    have l1012518 := L9 (0) (s 3 + q) (by clear * - hs1012489; omega) (by clear * - hs1012489; omega)
    have l1012519 := L9 (0) (s 3 + q - 1) (by clear * - hs1012489; omega) (by clear * - hs1012489; omega)
    have A1012520 := loc2t (s 6 + q)
    have w1012521 := Wc (s 6) (s 6 + q) (by ring)
    have w1012522 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1012523 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012520 (by clear * - m3 m4 m5 hs1012489; omega) (by clear * - hq1 m6 m7 m8 hs1012489; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012487 l1012518 w1012522 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012487 l1012518 w1012522 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1012521 w1012522 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012487 w1012488 l1012518 l1012519 w1012522 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012487 w1012488 l1012518 l1012519 w1012522 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012487 w1012488 l1012518 l1012519 w1012521 hR; omega)
    clear A1012520
    have l1012524 := L0 (1) (s 6 + q) (by clear * - hs1012523; omega) (by clear * - hs1012523; omega)
    have l1012525 := L0 (1) (s 6 + q - 1) (by clear * - hs1012523; omega) (by clear * - hs1012523; omega)
    have A1012526 := loc2t (s 0 + q)
    have w1012527 := Wc (s 0) (s 0 + q) (by ring)
    have w1012528 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1012529 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_2_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012526 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012523; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w1012487 l1012518 w1012521 l1012524 w1012528 hR; omega); (next => clear * - j1 p1 g1 w1012527 hR; omega); (next => clear * - j1 p1 g1 w1012527 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012487 w1012488 l1012518 l1012519 w1012521 l1012524 w1012527 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012487 w1012488 l1012518 l1012519 w1012521 l1012524 w1012527 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1012487 l1012518 w1012527 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1012487 l1012518 w1012527 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1012521 l1012524 w1012527 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1012521 l1012524 w1012527 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w1012487 l1012518 w1012528 hR; omega)
    clear A1012526
    have l1012530 := L5 (0) (s 0 + q) (by clear * - hs1012529; omega) (by clear * - hq1 hs1012523; omega)
    have l1012531 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1012529; omega) (by clear * - hs1012529; omega)
    have A1012532 := loc2t (s 1 + q)
    have w1012533 := Wc (s 1) (s 1 + q) (by ring)
    have w1012534 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012532 (by clear * - hs1012523 hs1012529; omega) (by clear * - m1 m2 hs1012489; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1012487 w1012488 l1012518 l1012519 w1012533 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 g2 g4 g5 g6 w1012487 w1012488 l1012518 l1012519 w1012533 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 g2 g4 g5 g6 w1012487 w1012488 l1012518 l1012519 w1012533 hR; omega); (next => clear * - j2 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 g7 w1012487 w1012488 l1012518 l1012519 w1012533 hR; omega); (next => clear * - j2 j4 j5 j6 p1 p2 p3 p4 p5 p6 g2 g4 g5 g6 w1012487 w1012488 l1012518 l1012519 w1012521 l1012524 w1012533 w1012534 hR; omega); (next => clear * - j6 j7 p1 p7 g6 g7 w1012522 l1012525 w1012534 hR; omega); (next => clear * - j2 j4 j5 j6 p1 p2 p3 p4 p5 p6 g2 g4 g5 g6 w1012487 w1012488 l1012518 l1012519 w1012521 l1012524 w1012533 w1012534 hR; omega); (next => clear * - j7 j8 p1 p7 p8 g7 g8 w1012521 l1012524 w1012534 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 g4 g5 g6 w1012487 l1012518 w1012521 l1012524 w1012534 hR; omega))
  ·
    have l1012535 := L0 (1) (s 3 + q) (by clear * - hs1012489; omega) (by clear * - hs1012489; omega)
    have l1012536 := L0 (1) (s 3 + q - 1) (by clear * - hs1012489; omega) (by clear * - hs1012489; omega)
    have A1012537 := loc2t (s 0 + q)
    have w1012538 := Wc (s 0) (s 0 + q) (by ring)
    have w1012539 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1012540 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_2_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012537 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012489; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1012487 l1012535 w1012539 hR; omega); (next => clear * - j1 p1 g1 w1012538 hR; omega); (next => clear * - j1 p1 g1 w1012538 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1012487 l1012535 w1012539 hR; omega)
    clear A1012537
    have l1012541 := L2 (0) (s 0 + q) (by clear * - hs1012540; omega) (by clear * - hq1 hs1012489; omega)
    have l1012542 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1012540; omega) (by clear * - hs1012540; omega)
    have A1012543 := loc2t (s 2 + q)
    have w1012544 := Wc (s 2) (s 2 + q) (by ring)
    have w1012545 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1012546 : s 2 + q = (s 4 + 0 * K) := by have hR := rT_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012543 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012540; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 p1 p2 p3 g1 g3 w1012487 l1012535 w1012545 hR; omega); (next => clear * - j1 j3 p1 p2 p3 g1 g3 w1012487 l1012535 w1012545 hR; omega); (next => clear * - j3 p3 g3 w1012544 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p2 p3 g1 g3 w1012487 l1012535 w1012544 w1012545 hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w1012487 l1012535 w1012545 hR; omega); (next => clear * - j1 j3 p1 p2 p3 g1 g3 w1012487 l1012535 w1012544 w1012545 hR; omega); (next => clear * - j1 j4 j5 p1 p2 p4 p5 g1 g4 g5 w1012487 l1012535 w1012545 hR; omega); (next => clear * - j1 j3 p1 p2 p3 g1 g3 w1012487 l1012535 w1012544 w1012545 hR; omega); (next => clear * - j1 j4 j5 j6 p1 p2 p4 p5 p6 g1 g4 g5 g6 w1012487 l1012535 w1012545 hR; omega); (next => clear * - j1 j3 p1 p2 p3 g1 g3 w1012487 l1012535 w1012544 w1012545 hR; omega); (next => clear * - j1 j4 j5 j6 j7 p1 p2 p4 p5 p6 p7 g1 g4 g5 g6 g7 w1012487 l1012535 w1012545 hR; omega); (next => clear * - j1 j3 p1 p2 p3 g1 g3 w1012487 l1012535 w1012544 w1012545 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w1012487 l1012535 w1012544 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w1012487 l1012535 w1012544 hR; omega)
    clear A1012543
    have l1012547 := L4 (0) (s 2 + q) (by clear * - hs1012546; omega) (by clear * - m4 hs1012546; omega)
    have l1012548 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs1012546; omega) (by clear * - hs1012546; omega)
    have A1012549 := loc2t (s 4 + q)
    have w1012550 := Wc (s 4) (s 4 + q) (by ring)
    have w1012551 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1012552 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012549 (by clear * - m3 hs1012489; omega) (by clear * - m4 m5 m6 m7 m8 m9 hlast hs1012540; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1012487 l1012535 w1012544 l1012547 w1012550 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1012487 l1012535 w1012544 l1012547 w1012550 hR; omega)
    clear A1012549
    have l1012553 := L0 (1) (s 4 + q) (by clear * - hs1012552; omega) (by clear * - hs1012552; omega)
    have l1012554 := L0 (1) (s 4 + q - 1) (by clear * - hs1012552; omega) (by clear * - hs1012552; omega)
    have A1012555 := loc2t (s 5 + q)
    have w1012556 := Wc (s 5) (s 5 + q) (by ring)
    have w1012557 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012555 (by clear * - m3 m4 hs1012489; omega) (by clear * - m5 m6 m7 m8 m9 hlast hs1012540; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j5 p3 p5 g3 g5 w1012487 l1012535 w1012544 l1012547 w1012556 hR; omega); (next => clear * - j1 j3 j5 p1 p3 p5 g1 g3 g5 w1012487 l1012535 w1012544 l1012547 w1012556 hR; omega); (next => clear * - j1 j3 p1 p3 p5 g1 g3 w1012487 l1012535 w1012544 l1012547 w1012557 hR; omega))
  ·
    have l1012558 := L1 (1) (s 3 + q) (by clear * - hs1012489; omega) (by clear * - m1 hs1012489; omega)
    have l1012559 := L0 (1) (s 3 + q - 1) (by clear * - m0 hs1012489; omega) (by clear * - hs1012489; omega)
    have A1012560 := loc2t (s 1 + q)
    have w1012561 := Wc (s 1) (s 1 + q) (by ring)
    have w1012562 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012563 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012560 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012489; omega); rcases hR with hR | hR | hR; (next => clear * - j1 g1 w1012562 hR; omega); (next => clear * - j1 g1 w1012562 hR; omega); (next => clear * - hR; omega)
    clear A1012560
    have l1012564 := L2 (0) (s 1 + q) (by clear * - hs1012563; omega) (by clear * - hs1012563; omega)
    have l1012565 := L2 (0) (s 1 + q - 1) (by clear * - hs1012563; omega) (by clear * - hs1012563; omega)
    have A1012566 := loc2t (s 6 + q)
    have w1012567 := Wc (s 6) (s 6 + q) (by ring)
    have w1012568 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012566 (by clear * - m3 m4 m5 hs1012489; omega) (by clear * - hq1 m0 m6 m7 m8 m9 hlast hs1012489; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012487 l1012558 w1012568 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012487 l1012558 w1012568 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012487 l1012558 w1012561 l1012564 w1012567 hR; omega))
  ·
    have l1012569 := L1 (1) (s 3 + q) (by clear * - hs1012489; omega) (by clear * - hs1012489; omega)
    have l1012570 := L1 (1) (s 3 + q - 1) (by clear * - hs1012489; omega) (by clear * - hs1012489; omega)
    have A1012571 := loc2t (s 1 + q)
    have w1012572 := Wc (s 1) (s 1 + q) (by ring)
    have w1012573 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012574 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012571 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012489; omega); rcases hR with hR | hR | hR; (next => clear * - j1 g1 w1012573 hR; omega); (next => clear * - j1 g1 w1012573 hR; omega); (next => clear * - hR; omega)
    clear A1012571
    have l1012575 := L2 (0) (s 1 + q) (by clear * - hs1012574; omega) (by clear * - hs1012574; omega)
    have l1012576 := L2 (0) (s 1 + q - 1) (by clear * - hs1012574; omega) (by clear * - hs1012574; omega)
    have A1012577 := loc2t (s 6 + q)
    have w1012578 := Wc (s 6) (s 6 + q) (by ring)
    have w1012579 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012577 (by clear * - m3 m4 m5 hs1012489; omega) (by clear * - hq1 m0 m6 m7 m8 m9 hlast hs1012489; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012487 l1012569 w1012579 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012487 l1012569 w1012579 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012487 w1012488 l1012569 l1012570 w1012578 hR; omega))
theorem sub2006578 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2006579 := loc2t (s 8 + q)
  have w2006580 := Wc (s 8) (s 8 + q) (by ring)
  have w2006581 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs2006582 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) ∨ s 8 + q = (s 3 + 1 * K) ∨ ((s 6 + 1 * K) < s 8 + q ∧ s 8 + q < (s 7 + 1 * K)) := by have hR := rT_18_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006579 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2006581 hR; omega); (next => clear * - j8 g8 w2006581 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p0 g0 g8 w2006580 w2006581 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2006580 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j8 p2 g2 g8 w2006580 w2006581 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006581 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006581 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2006581 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2006581 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2006581 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2006581 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w2006580 hR; omega); (next => clear * - j8 p8 g8 w2006580 hR; omega)
  clear A2006579
  rcases hs2006582 with hs2006582 | hs2006582 | hs2006582 | hs2006582 | hs2006582 | hs2006582
  ·
    have l2006583 := L9 (0) (s 8 + q) (by clear * - hs2006582; omega) (by clear * - hs2006582; omega)
    have l2006584 := L9 (0) (s 8 + q - 1) (by clear * - hs2006582; omega) (by clear * - hs2006582; omega)
    have A2006585 := loc2t (s 3 + q)
    have w2006586 := Wc (s 3) (s 3 + q) (by ring)
    have w2006587 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2006588 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006585 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 m6 m7 hs2006582; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2006587 hR; omega); (next => clear * - j3 g3 w2006587 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 p5 g3 g5 w2006586 w2006587 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006586 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006586 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006586 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2006586 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2006586 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006580 w2006581 l2006583 l2006584 w2006586 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006580 w2006581 l2006583 l2006584 w2006586 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006581 l2006584 w2006586 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006581 l2006584 w2006586 hR; omega)
    clear A2006585
    have l2006589 := L4 (0) (s 3 + q) (by clear * - hs2006588; omega) (by clear * - hs2006588; omega)
    have l2006590 := L4 (0) (s 3 + q - 1) (by clear * - hs2006588; omega) (by clear * - hs2006588; omega)
    have A2006591 := loc2t (s 0 + q)
    have w2006592 := Wc (s 0) (s 0 + q) (by ring)
    have w2006593 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006591 (by clear * - hA m0 m1 m2 m5 m6 m7 hs2006582 hs2006588; omega) (by clear * - m0 m1 m2 hs2006588; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2006592 w2006593 hR; omega); (next => clear * - j0 j5 j6 j7 p5 p6 p7 p8 p0 g0 g5 g6 g7 w2006581 l2006584 w2006592 hR; omega); (next => clear * - j0 j5 j6 j7 p5 p6 p7 p8 p0 g0 g5 g6 g7 w2006581 l2006584 w2006592 hR; omega))
  ·
    have l2006594 := L1 (1) (s 8 + q) (by clear * - hs2006582; omega) (by clear * - m1 hs2006582; omega)
    have l2006595 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs2006582; omega) (by clear * - hs2006582; omega)
    have A2006596 := loc2u (s 1 - q)
    have w2006597 := Wc (s 1 - q) (s 1) (by ring)
    have w2006598 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2006599 : s 1 - q = (s 8 - 1 * K) := by clear * - hs2006582; omega
    clear A2006596
    have l2006600 := L8 (-1) (s 1 - q) (by clear * - hs2006582; omega) (by clear * - m8 hs2006582; omega)
    have l2006601 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs2006582; omega) (by clear * - hs2006582; omega)
    have A2006602 := loc2t (s 1 + q)
    have w2006603 := Wc (s 1) (s 1 + q) (by ring)
    have w2006604 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2006605 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 3 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006602 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2006599; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2006604 hR; omega); (next => clear * - j1 g1 w2006604 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006581 l2006595 w2006604 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2006603 w2006604 hR; omega); (next => clear * - j5 j6 j7 p1 p5 p6 p7 p8 g5 g6 g7 w2006581 l2006595 w2006604 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2006603 w2006604 hR; omega); (next => clear * - j6 j7 p1 p6 p7 p8 g6 g7 w2006581 l2006595 w2006604 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2006603 w2006604 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2006603 w2006604 hR; omega); (next => clear * - hR; omega)
    clear A2006602
    rcases hs2006605 with hs2006605 | hs2006605 | hs2006605 | hs2006605
    ·
      have l2006606 := L2 (0) (s 1 + q) (by clear * - hs2006605; omega) (by clear * - hs2006605; omega)
      have l2006607 := L2 (0) (s 1 + q - 1) (by clear * - hs2006605; omega) (by clear * - hs2006605; omega)
      have A2006608 := loc2t (s 3 + q)
      have w2006609 := Wc (s 3) (s 3 + q) (by ring)
      have w2006610 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006608 (by clear * - hA m3 m4 m5 m6 m7 hs2006599 hs2006605; omega) (by clear * - m3 m4 m5 m6 m7 hs2006599; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006580 w2006581 l2006594 l2006595 w2006603 w2006604 l2006606 l2006607 w2006609 hR; omega); (next => clear * - j4 j5 j6 j7 j9 p1 p4 p5 p6 p7 p8 p9 g4 g5 g6 g7 g9 w2006580 w2006581 l2006594 l2006595 w2006603 w2006604 l2006606 l2006607 w2006609 hR; omega); (next => clear * - j4 j5 j6 j7 p1 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006581 l2006595 w2006604 l2006607 w2006609 w2006610 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2006603 l2006606 w2006609 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2006603 l2006606 w2006609 hR; omega))
    ·
      have l2006611 := L3 (0) (s 1 + q) (by clear * - hs2006605; omega) (by clear * - m3 hs2006605; omega)
      have l2006612 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs2006605; omega) (by clear * - hs2006605; omega)
      have A2006613 := loc2t (s 0 + q)
      have w2006614 := Wc (s 0) (s 0 + q) (by ring)
      have w2006615 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2006616 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006613 (by clear * - m8 m9 hlast hs2006582; omega) (by clear * - m0 hs2006605; omega); rcases hR with hR | hR | hR; (next => clear * - j1 p1 g1 w2006614 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j4 j5 j6 j7 k2 p1 p2 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006581 l2006595 w2006603 w2006604 l2006611 l2006612 w2006615 hR; omega)
      clear A2006613
      have l2006617 := L2 (0) (s 0 + q) (by clear * - hs2006616; omega) (by clear * - m0 hs2006605; omega)
      have l2006618 := L1 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs2006582; omega) (by clear * - hs2006616; omega)
      have A2006619 := loc2t (s 2 + q)
      have w2006620 := Wc (s 2) (s 2 + q) (by ring)
      have w2006621 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006619 (by clear * - m1 hs2006605; omega) (by clear * - hq1 hs2006616; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 p3 g3 w2006620 hR; omega); (next => clear * - j5 j6 j7 p1 p5 p6 p7 p8 g5 g6 g7 w2006581 l2006595 w2006604 l2006612 w2006620 hR; omega); (next => clear * - j5 j6 j7 p1 p5 p6 p7 p8 g5 g6 g7 w2006581 l2006595 w2006604 l2006612 w2006620 hR; omega); (next => clear * - j6 j7 p1 p6 p7 p8 g6 g7 w2006581 l2006595 w2006604 l2006612 w2006620 hR; omega); (next => clear * - j4 j5 p2 p4 p5 g4 g5 w2006603 l2006611 w2006621 hR; omega); (next => clear * - j4 j5 p2 p4 p5 g4 g5 w2006603 l2006611 w2006621 hR; omega); (next => clear * - j4 j5 j6 p2 p4 p5 p6 g4 g5 g6 w2006603 l2006611 w2006621 hR; omega); (next => clear * - j4 j5 j6 p2 p4 p5 p6 g4 g5 g6 w2006603 l2006611 w2006621 hR; omega); (next => clear * - j4 j5 j6 j7 p2 p4 p5 p6 p7 g4 g5 g6 g7 w2006603 l2006611 w2006621 hR; omega); (next => clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006580 w2006581 l2006594 l2006595 w2006603 w2006604 l2006611 l2006612 w2006620 hR; omega); (next => clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006580 w2006581 l2006594 l2006595 w2006603 w2006604 l2006611 l2006612 w2006620 hR; omega); (next => clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 w2006581 l2006595 w2006603 w2006604 l2006611 l2006612 w2006615 l2006618 w2006620 hR; omega); (next => clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 w2006581 l2006595 w2006603 w2006604 l2006611 l2006612 w2006615 l2006618 w2006620 hR; omega))
    ·
      have l2006622 := L6 (0) (s 1 + q) (by clear * - hs2006605; omega) (by clear * - hs2006605; omega)
      have l2006623 := L6 (0) (s 1 + q - 1) (by clear * - hs2006605; omega) (by clear * - hs2006605; omega)
      have A2006624 := loc2t (s 3 + q)
      have w2006625 := Wc (s 3) (s 3 + q) (by ring)
      have w2006626 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006624 (by clear * - m1 m2 hs2006605; omega) (by clear * - m3 m4 m5 m7 hs2006599 hs2006605; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006625 hR; omega); (next => clear * - j1 j4 j5 j6 p1 p4 p5 p6 p8 g1 g4 g5 g6 w2006581 l2006595 w2006603 l2006622 w2006625 hR; omega); (next => clear * - j1 j4 j5 j6 p1 p4 p5 p6 p8 g1 g4 g5 g6 w2006581 l2006595 w2006603 l2006622 w2006625 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006580 l2006594 w2006603 l2006622 w2006625 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006580 l2006594 w2006603 l2006622 w2006625 hR; omega); (next => clear * - j3 j9 p9 g3 g9 w2006625 w2006626 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 g2 g4 g5 g6 w2006603 l2006622 w2006625 w2006626 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2006625 w2006626 hR; omega); (next => clear * - j1 j4 j5 j6 p1 p4 p5 p6 g1 g4 g5 g6 w2006603 l2006622 w2006625 hR; omega))
    ·
      have l2006627 := L7 (0) (s 1 + q) (by clear * - hs2006605; omega) (by clear * - hs2006605; omega)
      have l2006628 := L7 (0) (s 1 + q - 1) (by clear * - hs2006605; omega) (by clear * - hs2006605; omega)
      have A2006629 := loc2t (s 3 + q)
      have w2006630 := Wc (s 3) (s 3 + q) (by ring)
      have w2006631 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006629 (by clear * - m1 m2 hs2006605; omega) (by clear * - hq1 m3 m4 m5 m6 hs2006605; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2006630 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2006580 l2006594 w2006603 l2006627 w2006630 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2006580 l2006594 w2006603 l2006627 w2006630 hR; omega); (next => clear * - j2 j8 p2 p3 p8 g2 g8 w2006603 l2006627 w2006631 hR; omega); (next => clear * - j2 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 g7 w2006603 l2006627 w2006630 w2006631 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w2006630 w2006631 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006581 l2006595 w2006630 hR; omega))
  ·
    have l2006632 := L1 (1) (s 8 + q) (by clear * - hs2006582; omega) (by clear * - hs2006582; omega)
    have l2006633 := L1 (1) (s 8 + q - 1) (by clear * - hs2006582; omega) (by clear * - hs2006582; omega)
    have A2006634 := loc2t (s 3 + q)
    have w2006635 := Wc (s 3) (s 3 + q) (by ring)
    have w2006636 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_8_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006634 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 m6 m7 hs2006582; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2006636 hR; omega); (next => clear * - j3 g3 w2006636 hR; omega); (next => clear * - j2 j5 j6 j7 p2 p3 p5 p6 p7 p8 g2 g5 g6 g7 w2006581 l2006633 w2006636 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w2006635 w2006636 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006635 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006635 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006635 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2006635 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2006635 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006580 w2006581 l2006632 l2006633 w2006635 hR; omega); (next => clear * - j2 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 p8 g2 g4 g5 g6 g7 w2006581 l2006633 w2006635 w2006636 hR; omega); (next => clear * - j2 j8 p2 p3 g2 g8 w2006581 l2006633 w2006636 hR; omega); (next => clear * - j2 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 p8 g2 g4 g5 g6 g7 w2006581 l2006633 w2006635 w2006636 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w2006635 w2006636 hR; omega); (next => clear * - j1 j4 j5 j6 j7 p1 p4 p5 p6 p7 p8 g1 g4 g5 g6 g7 w2006581 l2006633 w2006635 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006581 l2006633 w2006635 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w2006581 l2006633 w2006635 hR; omega))
  ·
    have l2006637 := L2 (1) (s 8 + q) (by clear * - hs2006582; omega) (by clear * - hs2006582; omega)
    have l2006638 := L2 (1) (s 8 + q - 1) (by clear * - hs2006582; omega) (by clear * - hs2006582; omega)
    have A2006639 := loc2t (s 1 + q)
    have w2006640 := Wc (s 1) (s 1 + q) (by ring)
    have w2006641 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006639 (by clear * - m0 m8 m9 hlast hs2006582; omega) (by clear * - hq1 m1 hs2006582; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2006580 l2006637 w2006641 hR; omega); (next => clear * - j0 j2 j4 j5 j6 j7 j9 k2 p1 p2 p4 p5 p6 p7 p8 p9 p0 g4 g5 g6 g7 g9 w2006580 w2006581 l2006637 l2006638 w2006640 w2006641 hR; omega); (next => clear * - j0 j1 j2 j4 j5 j6 j7 j9 k2 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g7 g9 w2006580 w2006581 l2006637 l2006638 w2006641 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2006640 w2006641 hR; omega); (next => clear * - j0 j1 j2 j5 j6 j7 j9 k2 p1 p2 p5 p6 p7 p8 p9 p0 g1 g5 g6 g7 g9 w2006580 w2006581 l2006637 l2006638 w2006641 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2006640 w2006641 hR; omega); (next => clear * - j0 j1 j2 j6 j7 j9 k2 p1 p2 p6 p7 p8 p9 p0 g1 g6 g7 g9 w2006580 w2006581 l2006637 l2006638 w2006641 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2006640 w2006641 hR; omega); (next => clear * - j0 j7 j9 p1 p7 p8 p9 p0 g0 g7 g9 w2006580 w2006581 l2006637 l2006638 w2006641 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2006640 w2006641 hR; omega); (next => clear * - j2 j8 p2 p8 g2 g8 w2006580 l2006637 w2006640 hR; omega))
  ·
    have l2006642 := L3 (1) (s 8 + q) (by clear * - hs2006582; omega) (by clear * - m3 hs2006582; omega)
    have l2006643 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs2006582; omega) (by clear * - hs2006582; omega)
    have A2006644 := loc2t (s 3 + q)
    have w2006645 := Wc (s 3) (s 3 + q) (by ring)
    have w2006646 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006644 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2006582; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2006646 hR; omega); (next => clear * - j3 g3 w2006646 hR; omega); (next => clear * - j5 j6 j7 p3 p5 p6 p7 p8 g5 g6 g7 w2006581 l2006643 w2006646 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006645 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2006645 hR; omega); (next => clear * - j3 j6 p6 g3 g6 w2006645 w2006646 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2006645 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p8 g4 g5 g6 w2006581 l2006643 w2006645 w2006646 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w2006645 hR; omega))
  ·
    have l2006647 := L6 (1) (s 8 + q) (by clear * - hs2006582; omega) (by clear * - hs2006582; omega)
    have l2006648 := L6 (1) (s 8 + q - 1) (by clear * - hs2006582; omega) (by clear * - hs2006582; omega)
    have A2006649 := loc2t (s 1 + q)
    have w2006650 := Wc (s 1) (s 1 + q) (by ring)
    have w2006651 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2006652 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006649 (by clear * - m0 m8 m9 hlast hs2006582; omega) (by clear * - hq1 m1 m2 m3 m4 m5 hs2006582; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2006580 l2006647 w2006651 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2006650 w2006651 hR; omega); (next => clear * - hR; omega)
    clear A2006649
    have l2006653 := L7 (0) (s 1 + q) (by clear * - hs2006652; omega) (by clear * - hs2006652; omega)
    have l2006654 := L7 (0) (s 1 + q - 1) (by clear * - hs2006652; omega) (by clear * - hs2006652; omega)
    have A2006655 := loc2t (s 2 + q)
    have w2006656 := Wc (s 2) (s 2 + q) (by ring)
    have w2006657 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2006658 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 hs2006582 hs2006652; omega
    clear A2006655
    have l2006659 := L7 (0) (s 2 + q) (by clear * - hs2006658; omega) (by clear * - hs2006658; omega)
    have l2006660 := L7 (0) (s 2 + q - 1) (by clear * - hs2006658; omega) (by clear * - hs2006658; omega)
    have A2006661 := loc2t (s 3 + q)
    have w2006662 := Wc (s 3) (s 3 + q) (by ring)
    have w2006663 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2006661 (by clear * - m1 m2 hs2006652; omega) (by clear * - hq1 m3 m4 m5 hs2006582; omega); clear * - j4 j5 j6 p4 p5 p6 p8 g4 g5 g6 w2006581 l2006648 w2006662 hR; omega)
theorem sub3005669 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3005670 := loc2t (s 8 + q)
  have w3005671 := Wc (s 8) (s 8 + q) (by ring)
  have w3005672 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs3005673 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) ∨ s 8 + q = (s 3 + 1 * K) ∨ ((s 6 + 1 * K) < s 8 + q ∧ s 8 + q < (s 7 + 1 * K)) := by have hR := rT_18_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005670 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w3005672 hR; omega); (next => clear * - j8 g8 w3005672 hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3005672 hR; omega); (next => clear * - j0 j8 p0 g0 g8 w3005671 w3005672 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j8 p2 g2 g8 w3005671 w3005672 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3005672 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3005672 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3005672 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3005672 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w3005671 hR; omega); (next => clear * - j8 p8 g8 w3005671 hR; omega)
  clear A3005670
  rcases hs3005673 with hs3005673 | hs3005673 | hs3005673 | hs3005673 | hs3005673 | hs3005673
  ·
    have l3005674 := L0 (1) (s 8 + q) (by clear * - hs3005673; omega) (by clear * - hs3005673; omega)
    have l3005675 := L0 (1) (s 8 + q - 1) (by clear * - hs3005673; omega) (by clear * - hs3005673; omega)
    have A3005676 := loc2u (s 1 - q)
    have w3005677 := Wc (s 1 - q) (s 1) (by ring)
    have w3005678 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3005679 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)) ∨ s 1 - q = (s 9 - 1 * K) := by have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005676 (by clear * - hs3005673; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p1 p9 g8 g9 w3005672 l3005675 w3005678 hR; omega); (next => clear * - j1 p1 g1 w3005677 hR; omega); (next => clear * - j1 p1 g1 w3005677 hR; omega)
    clear A3005676
    rcases hs3005679 with hs3005679 | hs3005679
    ·
      have l3005680 := L8 (-1) (s 1 - q) (by clear * - hs3005673; omega) (by clear * - hs3005679; omega)
      have l3005681 := L8 (-1) (s 1 - q - 1) (by clear * - hs3005673; omega) (by clear * - hs3005679; omega)
      have A3005682 := loc2t (s 3 + q)
      have w3005683 := Wc (s 3) (s 3 + q) (by ring)
      have w3005684 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3005685 : s 3 + q = (s 9 + 0 * K) := by have hR := rT_8_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005682 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 m6 m7 hs3005673; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w3005684 hR; omega); (next => clear * - j3 g3 w3005684 hR; omega); (next => clear * - j2 j5 j6 j7 p2 p3 p5 p6 p7 p8 g2 g5 g6 g7 w3005671 w3005672 l3005674 l3005675 w3005677 l3005680 w3005684 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w3005683 w3005684 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w3005683 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005683 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005683 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w3005683 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w3005683 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005671 w3005672 l3005674 l3005675 w3005683 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005671 w3005672 l3005674 l3005675 w3005683 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 p8 g2 g4 g5 g6 g7 w3005671 w3005672 l3005674 l3005675 w3005677 l3005680 w3005683 w3005684 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w3005683 w3005684 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 l3005675 w3005683 hR; omega)
      clear A3005682
      have l3005686 := L9 (0) (s 3 + q) (by clear * - hs3005685; omega) (by clear * - m9 hlast hs3005685; omega)
      have l3005687 := L8 (0) (s 3 + q - 1) (by clear * - hs3005679 hs3005685; omega) (by clear * - hs3005685; omega)
      have A3005688 := loc2t (s 0 + q)
      have w3005689 := Wc (s 0) (s 0 + q) (by ring)
      have w3005690 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      exfalso; (have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005688 (by clear * - m9 hlast hs3005679; omega) (by clear * - hq1 hs3005673; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w3005689 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 w3005671 w3005672 l3005674 l3005675 w3005677 l3005680 w3005683 l3005686 w3005690 hR; omega); (next => clear * - j4 j5 j6 j7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 w3005671 w3005672 l3005674 l3005675 w3005683 w3005684 l3005686 l3005687 w3005690 hR; omega); (next => clear * - j1 j3 p1 g1 g3 w3005677 l3005680 w3005684 l3005687 w3005689 hR; omega); (next => clear * - j1 j3 p1 g1 g3 w3005677 l3005680 w3005684 l3005687 w3005689 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3005672 l3005675 w3005689 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3005672 l3005675 w3005689 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3005672 l3005675 w3005689 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w3005683 l3005686 w3005690 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w3005683 l3005686 w3005690 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w3005683 l3005686 w3005690 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w3005683 l3005686 w3005690 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p0 g4 g5 g6 g7 w3005683 l3005686 w3005690 hR; omega))
    ·
      have l3005691 := L9 (-1) (s 1 - q) (by clear * - hs3005679; omega) (by clear * - m9 hlast hs3005679; omega)
      have l3005692 := L8 (-1) (s 1 - q - 1) (by clear * - hs3005673; omega) (by clear * - hs3005679; omega)
      have A3005693 := loc2t (s 9 + q)
      have w3005694 := Wc (s 9) (s 9 + q) (by ring)
      have w3005695 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      have hs3005696 : s 9 + q = (s 1 + 1 * K) := by clear * - hs3005679; omega
      clear A3005693
      have l3005697 := L1 (1) (s 9 + q) (by clear * - hs3005679; omega) (by clear * - m1 hs3005679; omega)
      have l3005698 := L0 (1) (s 9 + q - 1) (by clear * - m8 hs3005673; omega) (by clear * - hs3005696; omega)
      have A3005699 := loc2t (s 0 + q)
      have w3005700 := Wc (s 0) (s 0 + q) (by ring)
      have w3005701 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs3005702 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005699 (by clear * - m9 hlast hs3005679; omega) (by clear * - hq1 hs3005673; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w3005700 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3005672 l3005675 w3005700 w3005701 hR; omega); (next => clear * - j1 j3 p1 p3 p0 g1 g3 w3005677 l3005691 w3005700 w3005701 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3005700 w3005701 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3005672 l3005675 w3005700 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3005672 l3005675 w3005700 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3005672 l3005675 w3005700 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3005672 l3005675 w3005700 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3005672 l3005675 w3005700 w3005701 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p8 p0 g1 g8 w3005671 l3005674 w3005677 l3005691 w3005701 hR; omega)
      clear A3005699
      rcases hs3005702 with hs3005702 | hs3005702 | hs3005702
      ·
        have l3005703 := L2 (0) (s 0 + q) (by clear * - hs3005702; omega) (by clear * - m2 hs3005702; omega)
        have l3005704 := L1 (0) (s 0 + q - 1) (by clear * - m9 hlast hs3005679; omega) (by clear * - hs3005702; omega)
        have A3005705 := loc2t (s 3 + q)
        have w3005706 := Wc (s 3) (s 3 + q) (by ring)
        have w3005707 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs3005708 : s 3 + q = (s 9 + 0 * K) := by have hR := rT_8_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005705 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 m6 m7 hs3005673; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w3005707 hR; omega); (next => clear * - j3 g3 w3005707 hR; omega); (next => clear * - j5 j6 j7 p3 p5 p6 p7 p8 g5 g6 g7 w3005672 l3005675 w3005700 l3005703 w3005707 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w3005706 w3005707 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w3005706 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005706 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005706 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w3005706 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w3005706 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005671 w3005672 l3005674 l3005675 w3005706 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005671 w3005672 l3005674 l3005675 w3005706 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 j7 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 l3005675 w3005700 l3005703 w3005706 w3005707 hR; omega); (next => clear * - j1 j3 p1 g1 g3 w3005677 l3005691 w3005706 w3005707 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 l3005675 w3005706 hR; omega)
        clear A3005705
        have l3005709 := L9 (0) (s 3 + q) (by clear * - hs3005708; omega) (by clear * - m9 hlast hs3005708; omega)
        have l3005710 := L8 (0) (s 3 + q - 1) (by clear * - m8 hs3005708; omega) (by clear * - hs3005708; omega)
        have A3005711 := loc2t (s 1 + q)
        have w3005712 := Wc (s 1) (s 1 + q) (by ring)
        have w3005713 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        exfalso; (have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005711 (by clear * - hA m3 m4 m5 m6 m7 hs3005673 hs3005679 hs3005708; omega) (by clear * - hq1 hs3005679; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w3005706 l3005709 w3005713 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w3005706 l3005709 w3005713 hR; omega); (next => clear * - j5 j6 j7 p1 p5 p6 p7 p8 g5 g6 g7 w3005672 l3005675 w3005713 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w3005712 w3005713 hR; omega); (next => clear * - j6 j7 p1 p6 p7 p8 g6 g7 w3005672 l3005675 w3005713 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005677 l3005691 w3005706 l3005709 w3005712 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005677 l3005691 w3005706 l3005709 w3005712 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w3005677 l3005691 w3005706 l3005709 w3005712 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w3005677 l3005691 w3005706 l3005709 w3005712 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005671 w3005672 l3005674 l3005675 w3005677 l3005691 w3005706 l3005709 w3005712 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005671 w3005672 l3005674 l3005675 w3005677 l3005691 w3005706 l3005709 w3005712 hR; omega))
      ·
        have l3005714 := L6 (0) (s 0 + q) (by clear * - hs3005702; omega) (by clear * - m6 hs3005702; omega)
        have l3005715 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3005702; omega) (by clear * - hs3005702; omega)
        have A3005716 := loc2t (s 3 + q)
        have w3005717 := Wc (s 3) (s 3 + q) (by ring)
        have w3005718 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        exfalso; (have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005716 (by clear * - m1 m2 hs3005673 hs3005702; omega) (by clear * - hq1 m3 m4 m5 hs3005702; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j4 j5 p1 p4 p5 p0 g1 g4 g5 w3005677 l3005691 w3005700 w3005701 l3005714 l3005715 w3005717 hR; omega); (next => clear * - j1 j4 j5 p1 p4 p5 p8 p0 g1 g4 g5 w3005672 l3005675 w3005677 l3005691 w3005701 l3005715 w3005717 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p0 g2 g4 g5 w3005677 l3005691 w3005701 l3005715 w3005717 w3005718 hR; omega); (next => clear * - j1 j4 j5 p1 p4 p5 p0 g1 g4 g5 w3005671 l3005674 w3005677 l3005691 w3005701 l3005715 w3005717 hR; omega); (next => clear * - j1 j4 j5 p1 p4 p5 p0 g1 g4 g5 w3005671 l3005674 w3005677 l3005691 w3005701 l3005715 w3005717 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w3005701 l3005715 w3005717 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w3005701 l3005715 w3005717 hR; omega))
      ·
        have l3005719 := L7 (0) (s 0 + q) (by clear * - hs3005702; omega) (by clear * - hq1 hs3005673; omega)
        have l3005720 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3005702; omega) (by clear * - hs3005702; omega)
        have A3005721 := loc2t (s 3 + q)
        have w3005722 := Wc (s 3) (s 3 + q) (by ring)
        have w3005723 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005721 (by clear * - m1 m2 hs3005673 hs3005702; omega) (by clear * - hq1 m3 m4 m5 m6 hs3005702; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j4 j5 j6 p1 p4 p5 p6 p8 p0 g1 g4 g5 g6 w3005672 l3005675 w3005677 l3005691 w3005701 l3005720 w3005722 hR; omega); (next => clear * - j1 j4 j5 j6 p1 p4 p5 p6 p0 g1 g4 g5 g6 w3005671 l3005674 w3005677 l3005691 w3005701 l3005720 w3005722 hR; omega); (next => clear * - j1 j4 j5 j6 p1 p4 p5 p6 p0 g1 g4 g5 g6 w3005671 l3005674 w3005677 l3005691 w3005701 l3005720 w3005722 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w3005701 l3005720 w3005722 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w3005701 l3005720 w3005722 hR; omega))
  ·
    have l3005724 := L1 (1) (s 8 + q) (by clear * - hs3005673; omega) (by clear * - m1 hs3005673; omega)
    have l3005725 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs3005673; omega) (by clear * - hs3005673; omega)
    have A3005726 := loc2u (s 1 - q)
    have w3005727 := Wc (s 1 - q) (s 1) (by ring)
    have w3005728 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3005729 : s 1 - q = (s 8 - 1 * K) := by clear * - hs3005673; omega
    clear A3005726
    have l3005730 := L8 (-1) (s 1 - q) (by clear * - hs3005673; omega) (by clear * - m8 hs3005673; omega)
    have l3005731 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs3005729; omega) (by clear * - hs3005729; omega)
    have A3005732 := loc2t (s 0 + q)
    have w3005733 := Wc (s 0) (s 0 + q) (by ring)
    have w3005734 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3005735 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005732 (by clear * - m8 m9 hlast hs3005673; omega) (by clear * - hq1 m0 hs3005673; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w3005733 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p9 p0 g1 g9 w3005671 l3005724 w3005733 w3005734 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w3005733 w3005734 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3005733 w3005734 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3005672 l3005725 w3005733 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3005672 l3005725 w3005733 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3005672 l3005725 w3005733 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3005672 l3005725 w3005733 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p9 p0 g1 g9 w3005671 l3005724 w3005733 w3005734 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3005734 hR; omega)
    clear A3005732
    rcases hs3005735 with hs3005735 | hs3005735 | hs3005735
    ·
      have l3005736 := L2 (0) (s 0 + q) (by clear * - hs3005735; omega) (by clear * - m2 hs3005735; omega)
      have l3005737 := L1 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs3005673; omega) (by clear * - hs3005735; omega)
      have A3005738 := loc2t (s 3 + q)
      have w3005739 := Wc (s 3) (s 3 + q) (by ring)
      have w3005740 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3005741 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_8_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005738 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 m6 m7 hs3005729; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w3005740 hR; omega); (next => clear * - j3 g3 w3005740 hR; omega); (next => clear * - j5 j6 j7 p3 p5 p6 p7 p8 g5 g6 g7 w3005672 l3005725 w3005733 l3005736 w3005740 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w3005739 w3005740 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w3005739 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005739 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005739 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w3005739 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w3005739 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 j7 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 l3005725 w3005733 l3005736 w3005739 w3005740 hR; omega); (next => clear * - j4 j5 j6 j7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 w3005671 w3005672 l3005724 l3005725 w3005733 w3005734 l3005736 l3005737 w3005739 w3005740 hR; omega); (next => clear * - j4 j5 j6 j7 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 l3005725 w3005733 l3005736 w3005739 w3005740 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w3005739 w3005740 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 l3005725 w3005739 hR; omega)
      clear A3005738
      have l3005742 := L8 (0) (s 3 + q) (by clear * - hs3005741; omega) (by clear * - m8 hs3005741; omega)
      have l3005743 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs3005741; omega) (by clear * - hs3005741; omega)
      have A3005744 := loc2t (s 1 + q)
      have w3005745 := Wc (s 1) (s 1 + q) (by ring)
      have w3005746 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005744 (by clear * - hA m3 m4 m5 m6 m7 hs3005673 hs3005741; omega) (by clear * - hq1 hs3005673; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 l3005725 w3005746 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w3005745 w3005746 hR; omega); (next => clear * - j5 j6 j7 p1 p5 p6 p7 p8 g5 g6 g7 w3005672 l3005725 w3005746 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w3005745 w3005746 hR; omega); (next => clear * - j6 j7 p1 p6 p7 p8 g6 g7 w3005672 l3005725 w3005746 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005671 l3005724 w3005739 l3005742 w3005745 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005671 l3005724 w3005739 l3005742 w3005745 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w3005671 l3005724 w3005739 l3005742 w3005745 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w3005671 l3005724 w3005739 l3005742 w3005745 hR; omega))
    ·
      have l3005747 := L6 (0) (s 0 + q) (by clear * - hs3005735; omega) (by clear * - m6 hs3005735; omega)
      have l3005748 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3005735; omega) (by clear * - hs3005735; omega)
      have A3005749 := loc2t (s 1 + q)
      have w3005750 := Wc (s 1) (s 1 + q) (by ring)
      have w3005751 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3005752 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005749 (by clear * - m0 hs3005735; omega) (by clear * - hq1 hs3005673; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3005733 l3005747 w3005750 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3005733 l3005747 w3005750 hR; omega)
      clear A3005749
      have l3005753 := L6 (0) (s 1 + q) (by clear * - hs3005752; omega) (by clear * - hs3005752; omega)
      have l3005754 := L6 (0) (s 1 + q - 1) (by clear * - hs3005752; omega) (by clear * - hs3005752; omega)
      have A3005755 := loc2t (s 3 + q)
      have w3005756 := Wc (s 3) (s 3 + q) (by ring)
      have w3005757 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005755 (by clear * - m1 m2 hs3005752; omega) (by clear * - m3 m4 m5 m7 hs3005673 hs3005735 hs3005752; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 p4 p5 g0 g4 g5 w3005733 w3005734 l3005747 l3005748 w3005756 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p8 g0 g4 g5 w3005672 l3005725 w3005734 l3005748 w3005756 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p8 g0 g4 g5 w3005672 l3005725 w3005734 l3005748 w3005756 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005671 l3005724 w3005750 l3005753 w3005756 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p3 p4 p5 g0 g2 g4 g5 w3005733 w3005734 l3005747 l3005748 w3005750 l3005753 w3005756 w3005757 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w3005734 l3005748 w3005756 hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w3005734 l3005748 w3005756 hR; omega))
    ·
      have l3005758 := L7 (0) (s 0 + q) (by clear * - hs3005735; omega) (by clear * - hq1 m0 hs3005673; omega)
      have l3005759 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3005735; omega) (by clear * - hs3005735; omega)
      have A3005760 := loc2t (s 1 + q)
      have w3005761 := Wc (s 1) (s 1 + q) (by ring)
      have w3005762 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3005763 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 hs3005673 hs3005735; omega
      clear A3005760
      have l3005764 := L7 (0) (s 1 + q) (by clear * - hs3005763; omega) (by clear * - hs3005763; omega)
      have l3005765 := L7 (0) (s 1 + q - 1) (by clear * - hs3005763; omega) (by clear * - hs3005763; omega)
      have A3005766 := loc2t (s 2 + q)
      have w3005767 := Wc (s 2) (s 2 + q) (by ring)
      have w3005768 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3005769 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005766 (by clear * - m1 hs3005763; omega) (by clear * - hq1 m2 m3 m4 m5 m6 hs3005735; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j8 p2 p8 g2 g8 w3005761 l3005764 w3005767 hR; omega); (next => clear * - j2 j8 p2 p8 g2 g8 w3005761 l3005764 w3005767 hR; omega); (next => clear * - j2 j9 p2 p9 g2 g9 w3005671 l3005724 w3005767 hR; omega); (next => clear * - j2 j9 p2 p9 g2 g9 w3005671 l3005724 w3005767 hR; omega)
      clear A3005766
      have l3005770 := L7 (0) (s 2 + q) (by clear * - hs3005769; omega) (by clear * - hs3005769; omega)
      have l3005771 := L7 (0) (s 2 + q - 1) (by clear * - hs3005769; omega) (by clear * - hs3005769; omega)
      have A3005772 := loc2t (s 3 + q)
      have w3005773 := Wc (s 3) (s 3 + q) (by ring)
      have w3005774 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005772 (by clear * - m1 m2 hs3005763; omega) (by clear * - m1 m3 m4 m5 m6 hs3005729 hs3005735 hs3005769; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 j6 p4 p5 p6 p8 g0 g4 g5 g6 w3005672 l3005725 w3005734 l3005759 w3005773 hR; omega); (next => clear * - j0 j4 j5 j6 p4 p5 p6 p8 g0 g4 g5 g6 w3005671 w3005672 l3005724 l3005725 w3005734 l3005759 w3005761 l3005764 w3005773 hR; omega); (next => clear * - j0 j2 j4 j5 j6 p2 p3 p4 p5 p6 p8 g0 g2 g4 g5 g6 w3005672 l3005725 w3005734 l3005759 w3005761 l3005764 w3005773 w3005774 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w3005734 l3005759 w3005773 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w3005734 l3005759 w3005773 hR; omega))
  ·
    have l3005775 := L1 (1) (s 8 + q) (by clear * - hs3005673; omega) (by clear * - hs3005673; omega)
    have l3005776 := L1 (1) (s 8 + q - 1) (by clear * - hs3005673; omega) (by clear * - hs3005673; omega)
    have A3005777 := loc2t (s 0 + q)
    have w3005778 := Wc (s 0) (s 0 + q) (by ring)
    have w3005779 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3005780 : s 0 + q = (s 7 + 0 * K) := by have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005777 (by clear * - m8 m9 hlast hs3005673; omega) (by clear * - hq1 m0 hs3005673; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w3005778 hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3005672 l3005776 w3005779 hR; omega); (next => clear * - j2 j8 j9 p2 p9 p0 g2 g8 g9 w3005672 l3005776 w3005779 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w3005778 w3005779 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3005778 w3005779 hR; omega); (next => clear * - j1 j5 j6 j7 p1 p5 p6 p7 p8 g1 g5 g6 g7 w3005672 l3005776 w3005778 hR; omega); (next => clear * - j1 j5 j6 j7 p1 p5 p6 p7 p8 g1 g5 g6 g7 w3005672 l3005776 w3005778 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 p8 g1 g6 g7 w3005672 l3005776 w3005778 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 p8 g1 g6 g7 w3005672 l3005776 w3005778 hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w3005672 l3005776 w3005778 hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w3005672 l3005776 w3005778 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p9 p0 g1 g9 w3005671 l3005775 w3005778 w3005779 hR; omega)
    clear A3005777
    have l3005781 := L7 (0) (s 0 + q) (by clear * - hs3005780; omega) (by clear * - hq1 m0 hs3005673; omega)
    have l3005782 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3005780; omega) (by clear * - hs3005780; omega)
    have A3005783 := loc2t (s 1 + q)
    have w3005784 := Wc (s 1) (s 1 + q) (by ring)
    have w3005785 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3005786 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 hs3005673 hs3005780; omega
    clear A3005783
    have l3005787 := L7 (0) (s 1 + q) (by clear * - hs3005786; omega) (by clear * - hs3005786; omega)
    have l3005788 := L7 (0) (s 1 + q - 1) (by clear * - hs3005786; omega) (by clear * - hs3005786; omega)
    have A3005789 := loc2t (s 2 + q)
    have w3005790 := Wc (s 2) (s 2 + q) (by ring)
    have w3005791 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3005792 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005789 (by clear * - hs3005673 hs3005786; omega) (by clear * - hq1 m2 m3 m4 m5 m6 hs3005780; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j8 p2 g2 g8 w3005672 l3005776 w3005790 hR; omega); (next => clear * - j2 j8 p2 g2 g8 w3005672 l3005776 w3005790 hR; omega); (next => clear * - j2 j9 p2 p9 g2 g9 w3005671 l3005775 w3005790 hR; omega); (next => clear * - j2 j9 p2 p9 g2 g9 w3005671 l3005775 w3005790 hR; omega)
    clear A3005789
    have l3005793 := L7 (0) (s 2 + q) (by clear * - hs3005792; omega) (by clear * - hs3005792; omega)
    have l3005794 := L7 (0) (s 2 + q - 1) (by clear * - hs3005792; omega) (by clear * - hs3005792; omega)
    have A3005795 := loc2t (s 3 + q)
    have w3005796 := Wc (s 3) (s 3 + q) (by ring)
    have w3005797 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005795 (by clear * - m2 hs3005673 hs3005786; omega) (by clear * - m3 m4 m5 m6 hs3005673 hs3005780 hs3005792; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 j6 p4 p5 p6 g0 g4 g5 g6 w3005778 w3005779 l3005781 l3005782 w3005796 hR; omega); (next => clear * - j0 j4 j5 j6 p4 p5 p6 p8 g0 g4 g5 g6 w3005671 w3005672 l3005775 l3005776 w3005778 w3005779 l3005781 l3005782 w3005796 hR; omega); (next => clear * - j0 j4 j5 j6 p4 p5 p6 p8 g0 g4 g5 g6 w3005671 w3005672 l3005775 l3005776 w3005778 w3005779 l3005781 l3005782 w3005796 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w3005779 l3005782 w3005796 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w3005779 l3005782 w3005796 hR; omega))
  ·
    have l3005798 := L2 (1) (s 8 + q) (by clear * - hs3005673; omega) (by clear * - hs3005673; omega)
    have l3005799 := L2 (1) (s 8 + q - 1) (by clear * - hs3005673; omega) (by clear * - hs3005673; omega)
    have A3005800 := loc2t (s 3 + q)
    have w3005801 := Wc (s 3) (s 3 + q) (by ring)
    have w3005802 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3005803 : s 3 + q = (s 9 + 0 * K) ∨ s 3 + q = (s 1 + 1 * K) := by have hR := rT_8_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005800 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m8 m9 hlast hs3005673; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w3005802 hR; omega); (next => clear * - j3 g3 w3005802 hR; omega); (next => clear * - j5 j6 j7 p3 p5 p6 p7 p8 g5 g6 g7 w3005672 l3005799 w3005802 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w3005801 w3005802 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w3005801 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005801 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w3005801 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p8 g4 g5 g6 w3005672 l3005799 w3005801 w3005802 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w3005801 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005671 w3005672 l3005798 l3005799 w3005801 hR; omega); (next => clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005671 w3005672 l3005798 l3005799 w3005801 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 j7 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 l3005799 w3005801 w3005802 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w3005801 w3005802 hR; omega); (next => clear * - j4 j5 j6 j7 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 l3005799 w3005801 w3005802 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 j7 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 l3005799 w3005801 w3005802 hR; omega); (next => clear * - j3 p3 g3 w3005801 hR; omega); (next => clear * - j3 p3 g3 w3005801 hR; omega)
    clear A3005800
    rcases hs3005803 with hs3005803 | hs3005803
    ·
      have l3005804 := L9 (0) (s 3 + q) (by clear * - hs3005803; omega) (by clear * - m9 hlast hs3005803; omega)
      have l3005805 := L8 (0) (s 3 + q - 1) (by clear * - m8 hs3005803; omega) (by clear * - hs3005803; omega)
      have A3005806 := loc2t (s 9 + q)
      have w3005807 := Wc (s 9) (s 9 + q) (by ring)
      have w3005808 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      exfalso; (have hR := rT_26_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005806 (by clear * - m8 hs3005673; omega) (by clear * - hq1 hs3005803; omega); clear * - j4 j5 j6 j7 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 l3005799 w3005801 l3005804 w3005807 hR; omega)
    ·
      have l3005809 := L1 (1) (s 3 + q) (by clear * - hs3005803; omega) (by clear * - m1 hs3005803; omega)
      have l3005810 := L0 (1) (s 3 + q - 1) (by clear * - m0 hs3005803; omega) (by clear * - hs3005803; omega)
      have A3005811 := loc2t (s 0 + q)
      have w3005812 := Wc (s 0) (s 0 + q) (by ring)
      have w3005813 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      exfalso; (have hR := rT_6_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005811 (by clear * - m8 m9 hlast hs3005673; omega) (by clear * - hq1 m0 hs3005803; omega); clear * - j0 j2 j4 j5 j6 j7 k2 p2 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3005672 l3005799 w3005801 w3005802 l3005809 l3005810 w3005813 hR; omega)
  ·
    have l3005814 := L3 (1) (s 8 + q) (by clear * - hs3005673; omega) (by clear * - m3 hs3005673; omega)
    have l3005815 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs3005673; omega) (by clear * - hs3005673; omega)
    have A3005816 := loc2t (s 0 + q)
    have w3005817 := Wc (s 0) (s 0 + q) (by ring)
    have w3005818 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3005819 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005816 (by clear * - m8 m9 hlast hs3005673; omega) (by clear * - hq1 m0 m1 m2 hs3005673; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3005817 w3005818 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j5 j6 j7 k2 p1 p2 p5 p6 p7 p8 g1 g5 g6 g7 w3005672 l3005815 w3005817 w3005818 hR; omega); (next => clear * - j4 j9 p4 p9 p0 g4 g9 w3005671 l3005814 w3005818 hR; omega); (next => clear * - j0 j1 j2 j6 j7 k2 p1 p2 p6 p7 p8 g1 g6 g7 w3005672 l3005815 w3005817 w3005818 hR; omega); (next => clear * - j4 j5 j9 p4 p5 p9 p0 g4 g5 g9 w3005671 l3005814 w3005818 hR; omega); (next => clear * - j4 j5 j6 j9 p4 p5 p6 p9 p0 g4 g5 g6 g9 w3005671 l3005814 w3005818 hR; omega); (next => clear * - j4 j5 j6 j9 p4 p5 p6 p9 p0 g4 g5 g6 g9 w3005671 l3005814 w3005818 hR; omega); (next => clear * - j4 j5 j6 j7 j9 p4 p5 p6 p7 p9 p0 g4 g5 g6 g7 g9 w3005671 l3005814 w3005818 hR; omega)
    clear A3005816
    have l3005820 := L4 (0) (s 0 + q) (by clear * - hs3005819; omega) (by clear * - m4 hs3005819; omega)
    have l3005821 := L3 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs3005673; omega) (by clear * - hs3005819; omega)
    have A3005822 := loc2t (s 1 + q)
    have w3005823 := Wc (s 1) (s 1 + q) (by ring)
    have w3005824 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3005825 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005822 (by clear * - m0 hs3005819; omega) (by clear * - hq1 m1 m2 hs3005673; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w3005817 l3005820 w3005823 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w3005817 l3005820 w3005823 hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 g1 g5 g6 w3005817 l3005820 w3005823 hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 g1 g5 g6 w3005817 l3005820 w3005823 hR; omega); (next => clear * - j5 j6 p1 p5 p6 g5 g6 w3005817 l3005820 w3005824 hR; omega); (next => clear * - j1 j5 j6 j7 p1 p5 p6 p7 g1 g5 g6 g7 w3005817 l3005820 w3005823 hR; omega)
    clear A3005822
    have l3005826 := L4 (0) (s 1 + q) (by clear * - hs3005825; omega) (by clear * - hs3005825; omega)
    have l3005827 := L4 (0) (s 1 + q - 1) (by clear * - hs3005825; omega) (by clear * - hs3005825; omega)
    have A3005828 := loc2t (s 2 + q)
    have w3005829 := Wc (s 2) (s 2 + q) (by ring)
    have w3005830 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005828 (by clear * - m1 hs3005825; omega) (by clear * - hq1 m2 hs3005673; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3005672 l3005815 w3005829 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3005672 l3005815 w3005829 hR; omega); (next => clear * - j1 j5 p1 p2 p5 g1 g5 w3005817 l3005820 w3005830 hR; omega); (next => clear * - j1 j5 p1 p2 p5 g1 g5 w3005817 l3005820 w3005830 hR; omega); (next => clear * - j1 j5 j6 p1 p2 p5 p6 g1 g5 g6 w3005817 l3005820 w3005830 hR; omega); (next => clear * - j1 j5 j6 p1 p2 p5 p6 g1 g5 g6 w3005817 l3005820 w3005830 hR; omega); (next => clear * - j1 j5 j6 j7 p1 p2 p5 p6 p7 g1 g5 g6 g7 w3005817 l3005820 w3005830 hR; omega))
  ·
    have l3005831 := L6 (1) (s 8 + q) (by clear * - hs3005673; omega) (by clear * - hs3005673; omega)
    have l3005832 := L6 (1) (s 8 + q - 1) (by clear * - hs3005673; omega) (by clear * - hs3005673; omega)
    have A3005833 := loc2t (s 0 + q)
    have w3005834 := Wc (s 0) (s 0 + q) (by ring)
    have w3005835 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005833 (by clear * - m8 m9 hlast hs3005673; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 hs3005673; omega); rcases hR with hR | hR | hR; (next => clear * - j8 j9 p9 p0 g8 g9 w3005672 l3005832 w3005835 hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3005672 l3005832 w3005835 hR; omega); (next => clear * - j7 j9 p7 p9 p0 g7 g9 w3005671 l3005831 w3005835 hR; omega))
theorem sub2815 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2816 := loc2t (s 7 + q)
  have w2817 := Wc (s 7) (s 7 + q) (by ring)
  have w2818 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs2819 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) ∨ s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) ∨ s 7 + q = (s 3 + 1 * K) ∨ ((s 5 + 1 * K) < s 7 + q ∧ s 7 + q < (s 6 + 1 * K)) := by have hR := rT_16_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2816 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w2818 hR; omega); (next => clear * - j7 g7 w2818 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w2817 w2818 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w2817 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w2817 w2818 hR; omega); (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w2817 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 g2 g7 w2817 w2818 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2818 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2818 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2818 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2818 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 p7 g7 w2817 hR; omega); (next => clear * - j7 p7 g7 w2817 hR; omega)
  clear A2816
  rcases hs2819 with hs2819 | hs2819 | hs2819 | hs2819 | hs2819 | hs2819
  ·
    have l2820 := L8 (0) (s 7 + q) (by clear * - hs2819; omega) (by clear * - hs2819; omega)
    have l2821 := L8 (0) (s 7 + q - 1) (by clear * - hs2819; omega) (by clear * - hs2819; omega)
    have A2822 := loc2t (s 1 + q)
    have w2823 := Wc (s 1) (s 1 + q) (by ring)
    have w2824 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2825 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_4_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2822 (by clear * - hq1 hq2; omega) (by clear * - m1 m2 m3 m4 m5 m6 hs2819; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2824 hR; omega); (next => clear * - j1 g1 w2824 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j4 j5 j6 j9 k2 p1 p2 p4 p5 p6 p7 p9 p0 g4 g5 g6 g9 w2818 l2821 w2823 w2824 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j9 k2 p1 p2 p3 p4 p5 p6 p7 p9 p0 g1 g3 g4 g5 g6 g9 w2818 l2821 w2824 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2823 w2824 hR; omega); (next => clear * - j0 j5 j6 j9 p1 p5 p6 p7 p9 p0 g0 g5 g6 g9 w2818 l2821 w2824 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2823 w2824 hR; omega); (next => clear * - j0 j6 j9 p1 p6 p7 p9 p0 g0 g6 g9 w2818 l2821 w2824 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2823 w2824 hR; omega); (next => clear * - j0 j9 p1 p7 p9 p0 g0 g9 w2818 l2821 w2824 hR; omega); (next => clear * - j0 j9 p1 p7 p9 p0 g0 g9 w2818 l2821 w2824 hR; omega); (next => clear * - j0 j7 j9 p1 p9 p0 g0 g7 g9 w2818 l2821 w2824 hR; omega); (next => clear * - j1 j7 g1 g7 w2818 l2821 w2823 w2824 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2824 hR; omega)
    clear A2822
    have l2826 := L2 (0) (s 1 + q) (by clear * - hs2825; omega) (by clear * - hs2825; omega)
    have l2827 := L2 (0) (s 1 + q - 1) (by clear * - hs2825; omega) (by clear * - hs2825; omega)
    have A2828 := loc2t (s 2 + q)
    have w2829 := Wc (s 2) (s 2 + q) (by ring)
    have w2830 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2831 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by have hR := rT_6_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2828 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 m6 hs2819 hs2825; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w2829 hR; omega); (next => clear * - j3 p3 g3 w2829 hR; omega); (next => clear * - j0 j5 j6 j9 p1 p5 p6 p7 p9 p0 g0 g5 g6 g9 w2818 l2821 w2824 l2827 w2829 hR; omega); (next => clear * - j0 j5 j6 j9 p1 p2 p5 p6 p7 p9 p0 g0 g5 g6 g9 w2818 l2821 w2823 w2824 l2826 l2827 w2830 hR; omega); (next => clear * - j0 j5 j6 j9 p1 p2 p5 p6 p7 p9 p0 g0 g5 g6 g9 w2818 l2821 w2823 w2824 l2826 l2827 w2830 hR; omega); (next => clear * - j0 j6 j9 p1 p2 p6 p7 p9 p0 g0 g6 g9 w2818 l2821 w2823 w2824 l2826 l2827 w2830 hR; omega); (next => clear * - j0 j9 p1 p7 p9 p0 g0 g9 w2818 l2821 w2824 l2827 w2829 hR; omega); (next => clear * - j0 j9 p1 p7 p9 p0 g0 g9 w2818 l2821 w2824 l2827 w2829 hR; omega); (next => clear * - j1 j7 p2 p7 g1 g7 w2824 l2827 w2829 w2830 hR; omega); (next => clear * - j0 j7 j9 p1 p9 p0 g0 g7 g9 w2818 l2821 w2824 l2827 w2829 hR; omega); (next => clear * - j0 j7 j9 p1 p2 p9 p0 g0 g7 g9 w2818 l2821 w2823 w2824 l2826 l2827 w2830 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2824 l2827 w2829 hR; omega)
    clear A2828
    have l2832 := L2 (0) (s 2 + q) (by clear * - hs2831; omega) (by clear * - hs2831; omega)
    have l2833 := L2 (0) (s 2 + q - 1) (by clear * - hs2831; omega) (by clear * - hs2831; omega)
    have A2834 := loc2t (s 0 + q)
    have w2835 := Wc (s 0) (s 0 + q) (by ring)
    have w2836 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2837 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m4 m5 m6 m9 hlast hs2819 hs2831; omega
    clear A2834
    have l2838 := L2 (0) (s 0 + q) (by clear * - hs2837; omega) (by clear * - hs2837; omega)
    have l2839 := L2 (0) (s 0 + q - 1) (by clear * - hs2837; omega) (by clear * - hs2837; omega)
    have A2840 := loc2t (s 3 + q)
    have w2841 := Wc (s 3) (s 3 + q) (by ring)
    have w2842 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2840 (by clear * - hA m0 m1 m9 hlast hs2819 hs2831; omega) (by clear * - m3 m4 m5 m6 hs2819; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2817 w2818 l2820 l2821 w2841 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2818 l2821 w2841 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w2818 l2821 w2841 hR; omega))
  ·
    have l2843 := L1 (1) (s 7 + q) (by clear * - hs2819; omega) (by clear * - m1 hs2819; omega)
    have l2844 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs2819; omega) (by clear * - hs2819; omega)
    have A2845 := loc2t (s 1 + q)
    have w2846 := Wc (s 1) (s 1 + q) (by ring)
    have w2847 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2845 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2819; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2847 hR; omega); (next => clear * - j1 g1 w2847 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2817 l2843 w2846 w2847 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p1 p2 p8 p9 p0 g8 g9 w2817 l2843 w2847 hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 p7 g4 g5 g6 w2818 l2844 w2847 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2846 w2847 hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w2818 l2844 w2847 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2846 w2847 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2817 l2843 w2846 w2847 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2846 w2847 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w2817 w2818 l2843 l2844 w2846 hR; omega))
  ·
    have l2848 := L1 (1) (s 7 + q) (by clear * - hs2819; omega) (by clear * - hs2819; omega)
    have l2849 := L1 (1) (s 7 + q - 1) (by clear * - hs2819; omega) (by clear * - hs2819; omega)
    have A2850 := loc2t (s 0 + q)
    have w2851 := Wc (s 0) (s 0 + q) (by ring)
    have w2852 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2850 (by clear * - m7 m8 m9 hlast hs2819; omega) (by clear * - hq1 m0 hs2819; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w2851 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w2817 l2848 w2852 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p2 p8 p9 p0 g8 g9 w2817 l2848 w2851 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2851 w2852 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2851 w2852 hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 p7 g1 g5 g6 w2818 l2849 w2851 hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 p7 g1 g5 g6 w2818 l2849 w2851 hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w2818 l2849 w2851 hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w2818 l2849 w2851 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w2817 w2818 l2848 l2849 w2851 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w2817 w2818 l2848 l2849 w2851 hR; omega))
  ·
    have l2853 := L2 (1) (s 7 + q) (by clear * - hs2819; omega) (by clear * - hs2819; omega)
    have l2854 := L2 (1) (s 7 + q - 1) (by clear * - hs2819; omega) (by clear * - hs2819; omega)
    have A2855 := loc2t (s 0 + q)
    have w2856 := Wc (s 0) (s 0 + q) (by ring)
    have w2857 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2855 (by clear * - m7 m8 m9 hlast hs2819; omega) (by clear * - hq1 m0 m1 hs2819; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w2817 l2853 w2856 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2856 w2857 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2856 w2857 hR; omega); (next => clear * - j0 j1 j2 j5 j6 j8 j9 k2 p1 p2 p5 p6 p7 p8 p9 p0 g1 g5 g6 g8 g9 w2817 w2818 l2853 l2854 w2856 hR; omega); (next => clear * - j0 j1 j2 j5 j6 k2 p1 p2 p5 p6 p7 g1 g5 g6 w2818 l2854 w2856 w2857 hR; omega); (next => clear * - j0 j6 j8 j9 p6 p7 p8 p9 p0 g0 g6 g8 g9 w2817 w2818 l2853 l2854 w2856 hR; omega); (next => clear * - j0 j6 j8 j9 p6 p7 p8 p9 p0 g0 g6 g8 g9 w2817 w2818 l2853 l2854 w2856 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w2817 w2818 l2853 l2854 w2856 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w2817 w2818 l2853 l2854 w2856 hR; omega))
  ·
    have l2858 := L3 (1) (s 7 + q) (by clear * - hs2819; omega) (by clear * - m3 hs2819; omega)
    have l2859 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs2819; omega) (by clear * - hs2819; omega)
    have A2860 := loc2t (s 3 + q)
    have w2861 := Wc (s 3) (s 3 + q) (by ring)
    have w2862 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2860 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2819; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2862 hR; omega); (next => clear * - j3 g3 w2862 hR; omega); (next => clear * - j5 j6 p3 p5 p6 p7 g5 g6 w2818 l2859 w2862 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2861 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2861 hR; omega); (next => clear * - j3 j6 p6 g3 g6 w2861 w2862 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w2861 hR; omega))
  ·
    have l2863 := L5 (1) (s 7 + q) (by clear * - hs2819; omega) (by clear * - hs2819; omega)
    have l2864 := L5 (1) (s 7 + q - 1) (by clear * - hs2819; omega) (by clear * - hs2819; omega)
    have A2865 := loc2t (s 0 + q)
    have w2866 := Wc (s 0) (s 0 + q) (by ring)
    have w2867 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2865 (by clear * - m7 m8 m9 hlast hs2819; omega) (by clear * - hq1 m0 m1 m2 m3 m4 hs2819; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w2817 l2863 w2866 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w2817 w2818 l2863 l2864 w2866 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w2817 w2818 l2863 l2864 w2866 hR; omega))
theorem sub1012612 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012584 : s 3 + q = (s 7 + 0 * K))
    (hs1012602 : s 7 - q = (s 3 + 0 * K))
    (hs1012609 : s 7 + q = (s 9 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012582 := Wc (s 3) (s 3 + q) (by ring)
  have w1012583 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1012596 := L7 (0) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - m7 hs1012584; omega)
  have l1012597 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs1012584; omega) (by clear * - hs1012584; omega)
  have w1012600 := Wc (s 7 - q) (s 7) (by ring)
  have w1012601 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1012603 := L3 (0) (s 7 - q) (by clear * - hs1012584; omega) (by clear * - m3 hs1012584; omega)
  have l1012604 := L2 (0) (s 7 - q - 1) (by clear * - m2 hs1012584; omega) (by clear * - hs1012584; omega)
  have w1012607 := Wc (s 7) (s 7 + q) (by ring)
  have w1012608 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l1012610 := L9 (0) (s 7 + q) (by clear * - hs1012609; omega) (by clear * - m9 hlast hs1012609; omega)
  have l1012611 := L8 (0) (s 7 + q - 1) (by clear * - m8 hs1012609; omega) (by clear * - hs1012609; omega)
  have A1012613 := loc2t (s 4 + q)
  have w1012614 := Wc (s 4) (s 4 + q) (by ring)
  have w1012615 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs1012616 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012613 (by clear * - m3 hs1012584; omega) (by clear * - m4 m5 m6 hs1012609; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1012608 l1012611 w1012614 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1012608 l1012611 w1012614 hR; omega)
  clear A1012613
  have l1012617 := L7 (0) (s 4 + q) (by clear * - hs1012616; omega) (by clear * - hs1012616; omega)
  have l1012618 := L7 (0) (s 4 + q - 1) (by clear * - hs1012616; omega) (by clear * - hs1012616; omega)
  have A1012619 := loc2t (s 5 + q)
  have w1012620 := Wc (s 5) (s 5 + q) (by ring)
  have w1012621 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs1012622 : s 5 + q = (s 8 + 0 * K) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012619 (by clear * - m4 hs1012616; omega) (by clear * - m5 m6 hs1012609; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w1012582 l1012596 w1012620 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p6 p7 g5 g6 w1012608 l1012611 w1012621 hR; omega)
  clear A1012619
  have l1012623 := L8 (0) (s 5 + q) (by clear * - hs1012622; omega) (by clear * - m5 m6 hs1012609; omega)
  have l1012624 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs1012616; omega) (by clear * - hs1012622; omega)
  have A1012625 := loc2t (s 6 + q)
  have w1012626 := Wc (s 6) (s 6 + q) (by ring)
  have w1012627 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1012628 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by clear * - m5 m6 hs1012609 hs1012622; omega
  clear A1012625
  have l1012629 := L8 (0) (s 6 + q) (by clear * - hs1012628; omega) (by clear * - hs1012628; omega)
  have l1012630 := L8 (0) (s 6 + q - 1) (by clear * - hs1012628; omega) (by clear * - hs1012628; omega)
  have A1012631 := loc2t (s 9 + q)
  have w1012632 := Wc (s 9) (s 9 + q) (by ring)
  have w1012633 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1012634 : ((s 5 + 1 * K) < s 9 + q ∧ s 9 + q < (s 6 + 1 * K)) := by have hR := rT_28_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012631 (by clear * - hA m3 m4 m5 hs1012584 hs1012609 hs1012628; omega) (by clear * - m0 m1 m2 m9 hlast hs1012584; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 p9 g4 g5 w1012620 l1012623 w1012633 hR; omega); (next => clear * - j4 j5 p4 p5 p9 g4 g5 w1012620 l1012623 w1012633 hR; omega); (next => clear * - j5 j6 p5 p6 p7 p9 g5 g6 w1012608 l1012611 w1012633 hR; omega); (next => clear * - j5 j6 p5 p6 p7 p9 g5 g6 w1012608 l1012611 w1012633 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012582 l1012596 w1012607 l1012610 w1012632 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012582 l1012596 w1012607 l1012610 w1012632 hR; omega)
  clear A1012631
  have l1012635 := L5 (1) (s 9 + q) (by clear * - hs1012634; omega) (by clear * - hs1012634; omega)
  have l1012636 := L5 (1) (s 9 + q - 1) (by clear * - hs1012634; omega) (by clear * - hs1012634; omega)
  have A1012637 := loc2t (s 0 + q)
  have w1012638 := Wc (s 0) (s 0 + q) (by ring)
  have w1012639 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1012640 : s 0 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012637 (by clear * - m9 hlast hs1012634; omega) (by clear * - m0 m1 m2 hs1012584; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j4 j5 j6 j8 k8 p4 p5 p6 p7 p8 p0 g4 g5 g6 w1012582 l1012596 w1012608 l1012611 w1012632 l1012635 w1012638 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w1012582 l1012596 w1012607 l1012610 w1012639 hR; omega)
  clear A1012637
  have l1012641 := L6 (0) (s 0 + q) (by clear * - hs1012640; omega) (by clear * - m0 m1 m2 hs1012584; omega)
  have l1012642 := L5 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1012634; omega) (by clear * - hs1012640; omega)
  have A1012643 := loc2t (s 1 + q)
  have w1012644 := Wc (s 1) (s 1 + q) (by ring)
  have w1012645 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1012646 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 hs1012584 hs1012640; omega
  clear A1012643
  have l1012647 := L6 (0) (s 1 + q) (by clear * - hs1012646; omega) (by clear * - hs1012646; omega)
  have l1012648 := L6 (0) (s 1 + q - 1) (by clear * - hs1012646; omega) (by clear * - hs1012646; omega)
  have A1012649 := loc2t (s 2 + q)
  have w1012650 := Wc (s 2) (s 2 + q) (by ring)
  have w1012651 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1012652 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 hs1012584 hs1012646; omega
  clear A1012649
  have l1012653 := L6 (0) (s 2 + q) (by clear * - hs1012652; omega) (by clear * - hs1012652; omega)
  have l1012654 := L6 (0) (s 2 + q - 1) (by clear * - hs1012652; omega) (by clear * - hs1012652; omega)
  have A1012655 := loc2t (s 8 + q)
  have w1012656 := Wc (s 8) (s 8 + q) (by ring)
  have w1012657 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs1012658 : s 8 + q = (s 0 + 1 * K) := by have hR := rT_20_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012655 (by clear * - hs1012609 hs1012616; omega) (by clear * - m0 m1 m2 m9 hlast hs1012584 hs1012609 hs1012622; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012582 l1012596 w1012607 w1012608 l1012610 l1012611 w1012656 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p4 p5 p8 p0 g0 g4 g5 w1012582 l1012596 w1012632 l1012635 w1012657 hR; omega); (next => clear * - j1 j4 j5 p1 p4 p5 p8 g1 g4 g5 w1012582 l1012596 w1012620 l1012623 w1012656 w1012657 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p8 g4 g5 g6 w1012582 l1012596 w1012644 l1012647 w1012657 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p8 g4 g5 g6 w1012582 l1012596 w1012644 l1012647 w1012657 hR; omega); (next => clear * - j0 j2 j4 j5 p2 p4 p5 p8 p0 g0 g2 g4 g5 w1012582 l1012596 w1012632 l1012635 w1012638 l1012641 w1012644 l1012647 w1012657 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1012620 l1012623 w1012656 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1012620 l1012623 w1012656 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1012608 l1012611 w1012656 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1012608 l1012611 w1012656 hR; omega)
  clear A1012655
  have l1012659 := L0 (1) (s 8 + q) (by clear * - hs1012658; omega) (by clear * - m0 hs1012658; omega)
  have l1012660 := L9 (0) (s 8 + q - 1) (by clear * - hs1012609 hs1012616; omega) (by clear * - hs1012658; omega)
  have A1012661 := loc2u (s 0 - q)
  have w1012662 := Wc (s 0 - q) (s 0) (by ring)
  have w1012663 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs1012664 : s 0 - q = (s 8 - 1 * K) := by clear * - hs1012658; omega
  clear A1012661
  have l1012665 := L8 (-1) (s 0 - q) (by clear * - hs1012658; omega) (by clear * - m0 m1 m2 m3 m4 hs1012634; omega)
  have l1012666 := L7 (-1) (s 0 - q - 1) (by clear * - hs1012616 hs1012658; omega) (by clear * - hs1012658; omega)
  have A1012667 := loc2u (s 1 - q)
  have w1012668 := Wc (s 1 - q) (s 1) (by ring)
  have w1012669 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs1012670 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)) := by clear * - m0 m1 m2 m3 m4 hs1012634 hs1012658; omega
  clear A1012667
  have l1012671 := L8 (-1) (s 1 - q) (by clear * - hs1012670; omega) (by clear * - hs1012670; omega)
  have l1012672 := L8 (-1) (s 1 - q - 1) (by clear * - hs1012670; omega) (by clear * - hs1012670; omega)
  have A1012673 := loc2u (s 2 - q)
  have w1012674 := Wc (s 2 - q) (s 2) (by ring)
  have w1012675 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs1012676 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by clear * - hA m0 m1 m2 m3 m6 hs1012609 hs1012616 hs1012640 hs1012664; omega
  clear A1012673
  have l1012677 := L8 (-1) (s 2 - q) (by clear * - hs1012676; omega) (by clear * - hs1012676; omega)
  have l1012678 := L8 (-1) (s 2 - q - 1) (by clear * - hs1012676; omega) (by clear * - hs1012676; omega)
  have A1012679 := loc2u (s 3 - q)
  have w1012680 := Wc (s 3 - q) (s 3) (by ring)
  have w1012681 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  exfalso; (have hR := rU_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012679 (by clear * - m1 m2 hs1012670; omega) (by clear * - m3 m4 hs1012634; omega); clear * - j4 j5 p4 p5 g4 g5 w1012620 l1012623 w1012680 hR; omega)

theorem sub1012605 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012584 : s 3 + q = (s 7 + 0 * K))
    (hs1012602 : s 7 - q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012582 := Wc (s 3) (s 3 + q) (by ring)
  have w1012583 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1012596 := L7 (0) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - m7 hs1012584; omega)
  have l1012597 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs1012584; omega) (by clear * - hs1012584; omega)
  have w1012600 := Wc (s 7 - q) (s 7) (by ring)
  have w1012601 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1012603 := L3 (0) (s 7 - q) (by clear * - hs1012584; omega) (by clear * - m3 hs1012584; omega)
  have l1012604 := L2 (0) (s 7 - q - 1) (by clear * - m2 hs1012584; omega) (by clear * - hs1012584; omega)
  have A1012606 := loc2t (s 7 + q)
  have w1012607 := Wc (s 7) (s 7 + q) (by ring)
  have w1012608 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1012609 : s 7 + q = (s 9 + 0 * K) ∨ s 7 + q = (s 1 + 1 * K) := by have hR := rT_16_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012606 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012584; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012582 l1012596 w1012608 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012582 l1012596 w1012608 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012582 l1012596 w1012607 w1012608 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012582 l1012596 w1012607 w1012608 hR; omega); (next => clear * - j0 j4 j5 j6 p4 p5 p6 p7 p0 g0 g4 g5 g6 w1012582 l1012596 w1012607 w1012608 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012582 l1012596 w1012607 w1012608 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012582 l1012596 w1012607 w1012608 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p4 p5 p6 p7 g2 g4 g5 g6 w1012582 l1012596 w1012607 w1012608 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012582 w1012583 l1012596 l1012597 w1012607 hR; omega)
  clear A1012606
  rcases hs1012609 with hs1012609 | hs1012609
  ·
    have l1012610 := L9 (0) (s 7 + q) (by clear * - hs1012609; omega) (by clear * - m9 hlast hs1012609; omega)
    have l1012611 := L8 (0) (s 7 + q - 1) (by clear * - m8 hs1012609; omega) (by clear * - hs1012609; omega)
    exact sub1012612 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012584 hs1012602 hs1012609
  ·
    have l1012682 := L1 (1) (s 7 + q) (by clear * - hs1012609; omega) (by clear * - m1 hs1012609; omega)
    have l1012683 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs1012609; omega) (by clear * - hs1012609; omega)
    have A1012684 := loc2t (s 1 + q)
    have w1012685 := Wc (s 1) (s 1 + q) (by ring)
    have w1012686 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012687 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012684 (by clear * - hA m3 m4 m5 m6 hs1012584 hs1012609; omega) (by clear * - hq1 hs1012609; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 p1 p4 p5 p6 p7 g4 g5 g6 w1012608 l1012683 w1012686 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w1012685 w1012686 hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w1012608 l1012683 w1012686 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1012685 w1012686 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p6 g1 g6 w1012685 w1012686 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012582 l1012596 w1012607 l1012682 w1012685 hR; omega)
    clear A1012684
    have l1012688 := L5 (0) (s 1 + q) (by clear * - hs1012687; omega) (by clear * - hs1012687; omega)
    have l1012689 := L5 (0) (s 1 + q - 1) (by clear * - hs1012687; omega) (by clear * - hs1012687; omega)
    have A1012690 := loc2u (s 0 - q)
    have w1012691 := Wc (s 0 - q) (s 0) (by ring)
    have w1012692 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1012693 : s 0 - q = (s 5 - 1 * K) := by have hR := rU_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012690 (by clear * - m7 m8 m9 hlast hs1012584; omega) (by clear * - m0 hs1012609; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1012691 w1012692 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w1012685 l1012688 w1012691 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w1012685 l1012688 w1012691 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j8 j9 k8 p1 p4 p5 p8 p9 p0 g4 g5 g9 w1012582 l1012596 w1012686 l1012689 w1012692 hR; omega); (next => clear * - j0 j4 j5 j8 j9 k8 p1 p4 p5 p8 p9 p0 g4 g5 g9 w1012582 l1012596 w1012686 l1012689 w1012692 hR; omega); (next => clear * - j0 j6 p1 p6 g0 g6 w1012686 l1012689 w1012692 hR; omega)
    clear A1012690
    have l1012694 := L5 (-1) (s 0 - q) (by clear * - hs1012693; omega) (by clear * - hs1012687 hs1012693; omega)
    have l1012695 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs1012693; omega) (by clear * - hs1012693; omega)
    have A1012696 := loc2t (s 0 + q)
    have w1012697 := Wc (s 0) (s 0 + q) (by ring)
    have w1012698 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1012699 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012696 (by clear * - m7 m8 m9 hlast hs1012609; omega) (by clear * - hq1 hs1012693; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1012697 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j8 j9 k8 p1 p3 p4 p5 p6 p8 p9 p0 g4 g5 g6 g9 w1012582 w1012583 l1012596 l1012597 w1012686 l1012689 w1012698 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1012697 w1012698 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1012697 w1012698 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w1012685 l1012688 w1012697 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w1012685 l1012688 w1012697 hR; omega)
    clear A1012696
    have l1012700 := L2 (0) (s 0 + q) (by clear * - hs1012699; omega) (by clear * - m2 hs1012699; omega)
    have l1012701 := L1 (0) (s 0 + q - 1) (by clear * - m7 m8 m9 hlast hs1012609; omega) (by clear * - hs1012699; omega)
    have A1012702 := loc2t (s 5 + q)
    have w1012703 := Wc (s 5) (s 5 + q) (by ring)
    have w1012704 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1012705 : s 5 + q = (s 0 + 1 * K) := by clear * - hs1012693; omega
    clear A1012702
    have l1012706 := L0 (1) (s 5 + q) (by clear * - hs1012705; omega) (by clear * - m6 hs1012609 hs1012687; omega)
    have l1012707 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs1012693; omega) (by clear * - hs1012693; omega)
    have A1012708 := loc2t (s 6 + q)
    have w1012709 := Wc (s 6) (s 6 + q) (by ring)
    have w1012710 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1012711 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m6 hs1012609 hs1012687 hs1012693; omega
    clear A1012708
    have l1012712 := L0 (1) (s 6 + q) (by clear * - hs1012711; omega) (by clear * - hs1012711; omega)
    have l1012713 := L0 (1) (s 6 + q - 1) (by clear * - hs1012711; omega) (by clear * - hs1012711; omega)
    have A1012714 := loc2t (s 8 + q)
    have w1012715 := Wc (s 8) (s 8 + q) (by ring)
    have w1012716 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1012717 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m7 m8 m9 hlast hs1012609 hs1012699; omega
    clear A1012714
    have l1012718 := L1 (1) (s 8 + q) (by clear * - hs1012717; omega) (by clear * - hs1012717; omega)
    have l1012719 := L1 (1) (s 8 + q - 1) (by clear * - hs1012717; omega) (by clear * - hs1012717; omega)
    have A1012720 := loc2t (s 9 + q)
    have w1012721 := Wc (s 9) (s 9 + q) (by ring)
    have w1012722 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1012723 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by clear * - m7 m8 m9 hlast hs1012609 hs1012699; omega
    clear A1012720
    have l1012724 := L1 (1) (s 9 + q) (by clear * - hs1012723; omega) (by clear * - hs1012723; omega)
    have l1012725 := L1 (1) (s 9 + q - 1) (by clear * - hs1012723; omega) (by clear * - hs1012723; omega)
    have A1012726 := loc2u (s 1 - q)
    have w1012727 := Wc (s 1 - q) (s 1) (by ring)
    have w1012728 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1012729 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1012609; omega
    clear A1012726
    have l1012730 := L7 (-1) (s 1 - q) (by clear * - hs1012609; omega) (by clear * - hs1012717; omega)
    have l1012731 := L6 (-1) (s 1 - q - 1) (by clear * - hs1012711; omega) (by clear * - hs1012609; omega)
    have A1012732 := loc2u (s 2 - q)
    have w1012733 := Wc (s 2 - q) (s 2) (by ring)
    have w1012734 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1012735 : s 2 - q = (s 0 + 0 * K) := by clear * - hs1012699; omega
    clear A1012732
    have l1012736 := L0 (0) (s 2 - q) (by clear * - hs1012699; omega) (by clear * - m2 m3 m4 hs1012687; omega)
    have l1012737 := L9 (-1) (s 2 - q - 1) (by clear * - hs1012723; omega) (by clear * - hs1012699; omega)
    have A1012738 := loc2u (s 3 - q)
    have w1012739 := Wc (s 3 - q) (s 3) (by ring)
    have w1012740 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012738 (by clear * - m2 hs1012699; omega) (by clear * - m3 m4 hs1012687; omega); clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w1012692 l1012695 w1012739 hR; omega)

theorem sub1012598 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012584 : s 3 + q = (s 7 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012582 := Wc (s 3) (s 3 + q) (by ring)
  have w1012583 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1012596 := L7 (0) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - m7 hs1012584; omega)
  have l1012597 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs1012584; omega) (by clear * - hs1012584; omega)
  have A1012599 := loc2u (s 7 - q)
  have w1012600 := Wc (s 7 - q) (s 7) (by ring)
  have w1012601 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have hs1012602 : s 7 - q = (s 3 + 0 * K) := by clear * - hs1012584; omega
  clear A1012599
  have l1012603 := L3 (0) (s 7 - q) (by clear * - hs1012584; omega) (by clear * - m3 hs1012584; omega)
  have l1012604 := L2 (0) (s 7 - q - 1) (by clear * - m2 hs1012584; omega) (by clear * - hs1012584; omega)
  exact sub1012605 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012584 hs1012602

theorem sub1012743 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012584 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012582 := Wc (s 3) (s 3 + q) (by ring)
  have w1012583 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1012741 := L7 (0) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
  have l1012742 := L7 (0) (s 3 + q - 1) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
  have A1012744 := loc2t (s 7 + q)
  have w1012745 := Wc (s 7) (s 7 + q) (by ring)
  have w1012746 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1012747 : s 7 + q = (s 9 + 0 * K) ∨ s 7 + q = (s 1 + 1 * K) := by have hR := rT_16_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012744 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012584; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012582 l1012741 w1012746 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012582 l1012741 w1012746 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012582 l1012741 w1012745 w1012746 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012582 l1012741 w1012745 w1012746 hR; omega); (next => clear * - j0 j4 j5 j6 p4 p5 p6 p7 p0 g0 g4 g5 g6 w1012582 l1012741 w1012745 w1012746 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012582 l1012741 w1012745 w1012746 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 w1012582 w1012583 l1012741 l1012742 w1012746 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 w1012582 w1012583 l1012741 l1012742 w1012746 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w1012582 w1012583 l1012741 l1012742 w1012746 hR; omega)
  clear A1012744
  rcases hs1012747 with hs1012747 | hs1012747
  ·
    have l1012748 := L9 (0) (s 7 + q) (by clear * - hs1012747; omega) (by clear * - m9 hlast hs1012747; omega)
    have l1012749 := L8 (0) (s 7 + q - 1) (by clear * - m8 hs1012747; omega) (by clear * - hs1012747; omega)
    have A1012750 := loc2t (s 1 + q)
    have w1012751 := Wc (s 1) (s 1 + q) (by ring)
    have w1012752 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012753 : s 1 + q = (s 7 + 0 * K) := by have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012750 (by clear * - hq1 hq2; omega) (by clear * - m1 m2 hs1012584; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w1012752 hR; omega); (next => clear * - j1 g1 w1012752 hR; omega); (next => clear * - j0 j4 j5 j6 j8 k8 p1 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 w1012582 w1012583 l1012741 l1012742 w1012745 w1012746 l1012748 l1012749 w1012752 hR; omega); (next => clear * - j0 j4 j5 j6 j8 k8 p1 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 w1012582 w1012583 l1012741 l1012742 w1012745 w1012746 l1012748 l1012749 w1012752 hR; omega); (next => clear * - j0 j3 p1 p0 g0 g3 w1012583 l1012742 w1012745 l1012748 w1012752 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1012583 l1012742 w1012745 l1012748 w1012752 hR; omega); (next => clear * - j0 j5 j6 j8 k8 p1 p5 p6 p7 p8 p0 g5 g6 w1012745 w1012746 l1012748 l1012749 w1012752 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1012751 w1012752 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1012582 w1012583 l1012741 l1012742 w1012751 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 g2 g4 g5 g6 w1012582 w1012583 l1012741 l1012742 w1012751 hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 g2 g4 g5 g6 w1012582 w1012583 l1012741 l1012742 w1012751 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j8 k8 p1 p4 p5 p6 p7 p8 p0 g4 g5 g6 w1012582 l1012741 w1012745 w1012746 l1012748 l1012749 w1012752 hR; omega)
    clear A1012750
    have l1012754 := L7 (0) (s 1 + q) (by clear * - hs1012753; omega) (by clear * - m1 m2 hs1012584; omega)
    have l1012755 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs1012753; omega) (by clear * - hs1012753; omega)
    have A1012756 := loc2t (s 2 + q)
    have w1012757 := Wc (s 2) (s 2 + q) (by ring)
    have w1012758 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1012759 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 hs1012584 hs1012753; omega
    clear A1012756
    have l1012760 := L7 (0) (s 2 + q) (by clear * - hs1012759; omega) (by clear * - hs1012759; omega)
    have l1012761 := L7 (0) (s 2 + q - 1) (by clear * - hs1012759; omega) (by clear * - hs1012759; omega)
    have A1012762 := loc2t (s 4 + q)
    have w1012763 := Wc (s 4) (s 4 + q) (by ring)
    have w1012764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1012765 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012762 (by clear * - m2 m3 hs1012759; omega) (by clear * - m4 m5 m6 hs1012747; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1012746 l1012749 w1012763 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1012746 l1012749 w1012763 hR; omega)
    clear A1012762
    have l1012766 := L7 (0) (s 4 + q) (by clear * - hs1012765; omega) (by clear * - hs1012765; omega)
    have l1012767 := L7 (0) (s 4 + q - 1) (by clear * - hs1012765; omega) (by clear * - hs1012765; omega)
    have A1012768 := loc2t (s 5 + q)
    have w1012769 := Wc (s 5) (s 5 + q) (by ring)
    have w1012770 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1012771 : s 5 + q = (s 8 + 0 * K) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012768 (by clear * - m2 m3 m4 hs1012759; omega) (by clear * - m5 m6 hs1012747; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w1012582 l1012741 w1012769 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p6 p7 g5 g6 w1012746 l1012749 w1012770 hR; omega)
    clear A1012768
    have l1012772 := L8 (0) (s 5 + q) (by clear * - hs1012771; omega) (by clear * - m5 m6 hs1012747; omega)
    have l1012773 := L7 (0) (s 5 + q - 1) (by clear * - m2 m3 m4 hs1012759; omega) (by clear * - hs1012771; omega)
    have A1012774 := loc2t (s 6 + q)
    have w1012775 := Wc (s 6) (s 6 + q) (by ring)
    have w1012776 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1012777 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by clear * - m5 m6 hs1012747 hs1012771; omega
    clear A1012774
    have l1012778 := L8 (0) (s 6 + q) (by clear * - hs1012777; omega) (by clear * - hs1012777; omega)
    have l1012779 := L8 (0) (s 6 + q - 1) (by clear * - hs1012777; omega) (by clear * - hs1012777; omega)
    have A1012780 := loc2t (s 8 + q)
    have w1012781 := Wc (s 8) (s 8 + q) (by ring)
    have w1012782 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1012783 : s 8 + q = (s 0 + 1 * K) := by have hR := rT_20_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012780 (by clear * - hs1012747 hs1012759; omega) (by clear * - hq1 hs1012771; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w1012582 l1012741 w1012745 w1012746 l1012748 l1012749 w1012781 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p1 p4 p5 p6 p8 g4 g5 g6 w1012582 l1012741 w1012752 l1012755 w1012782 hR; omega); (next => clear * - j1 j4 j5 p1 p4 p5 p8 g1 g4 g5 w1012582 l1012741 w1012769 l1012772 w1012781 w1012782 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1012582 w1012583 l1012741 l1012742 w1012769 l1012772 w1012781 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w1012582 w1012583 l1012741 l1012742 w1012746 l1012749 w1012781 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w1012582 w1012583 l1012741 l1012742 w1012746 l1012749 w1012781 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1012769 l1012772 w1012781 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1012769 l1012772 w1012781 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1012746 l1012749 w1012781 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1012746 l1012749 w1012781 hR; omega)
    clear A1012780
    have l1012784 := L0 (1) (s 8 + q) (by clear * - hs1012783; omega) (by clear * - m0 hs1012783; omega)
    have l1012785 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1012783; omega) (by clear * - hs1012783; omega)
    have A1012786 := loc2t (s 0 + q)
    have w1012787 := Wc (s 0) (s 0 + q) (by ring)
    have w1012788 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1012789 : s 0 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012786 (by clear * - hA m5 m6 hs1012759 hs1012771 hs1012783; omega) (by clear * - m0 hs1012753; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j4 j5 j6 j8 k8 p4 p5 p6 p7 p8 g4 g5 g6 w1012582 l1012741 w1012746 l1012749 w1012787 w1012788 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w1012582 l1012741 w1012745 l1012748 w1012788 hR; omega)
    clear A1012786
    have l1012790 := L6 (0) (s 0 + q) (by clear * - hs1012789; omega) (by clear * - m0 hs1012753; omega)
    have l1012791 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1012789; omega) (by clear * - hs1012789; omega)
    have A1012792 := loc2t (s 9 + q)
    have w1012793 := Wc (s 9) (s 9 + q) (by ring)
    have w1012794 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1012795 : ((s 5 + 1 * K) < s 9 + q ∧ s 9 + q < (s 6 + 1 * K)) := by have hR := rT_31_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012792 (by clear * - hA m6 hs1012747 hs1012771 hs1012783 hs1012789; omega) (by clear * - hs1012747 hs1012759 hs1012783 hs1012789; omega); rcases hR with hR | hR; (next => clear * - j5 j6 p5 p6 p7 p9 g5 g6 w1012746 l1012749 w1012794 hR; omega); (next => clear * - hR; omega)
    clear A1012792
    have l1012796 := L5 (1) (s 9 + q) (by clear * - hs1012795; omega) (by clear * - hs1012795; omega)
    have l1012797 := L5 (1) (s 9 + q - 1) (by clear * - hs1012795; omega) (by clear * - hs1012795; omega)
    have A1012798 := loc2u (s 0 - q)
    have w1012799 := Wc (s 0 - q) (s 0) (by ring)
    have w1012800 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1012801 : s 0 - q = (s 8 - 1 * K) := by clear * - hs1012783; omega
    clear A1012798
    have l1012802 := L8 (-1) (s 0 - q) (by clear * - hs1012801; omega) (by clear * - m0 m1 m2 m3 m4 hs1012795; omega)
    have l1012803 := L7 (-1) (s 0 - q - 1) (by clear * - hs1012759 hs1012783; omega) (by clear * - hs1012783; omega)
    have A1012804 := loc2u (s 1 - q)
    have w1012805 := Wc (s 1 - q) (s 1) (by ring)
    have w1012806 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (have hR := rU_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012804 (by clear * - m0 hs1012783; omega) (by clear * - m1 m2 m3 m4 hs1012795; omega); clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1012582 w1012583 l1012741 l1012742 w1012769 l1012772 w1012805 hR; omega)
  ·
    have l1012807 := L1 (1) (s 7 + q) (by clear * - hs1012747; omega) (by clear * - m1 hs1012747; omega)
    have l1012808 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs1012747; omega) (by clear * - hs1012747; omega)
    have A1012809 := loc2t (s 1 + q)
    have w1012810 := Wc (s 1) (s 1 + q) (by ring)
    have w1012811 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012809 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012747; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w1012811 hR; omega); (next => clear * - j1 g1 w1012811 hR; omega); (next => clear * - j4 j5 j6 p1 p3 p4 p5 p6 p7 g4 g5 g6 w1012582 w1012583 l1012741 l1012742 w1012746 l1012808 w1012811 hR; omega); (next => clear * - j4 j5 j6 p1 p3 p4 p5 p6 p7 g4 g5 g6 w1012582 w1012583 l1012741 l1012742 w1012746 l1012808 w1012811 hR; omega); (next => clear * - j1 j3 g1 g3 w1012583 l1012742 w1012745 l1012807 w1012811 hR; omega); (next => clear * - j1 j3 g1 g3 w1012583 l1012742 w1012745 l1012807 w1012811 hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w1012746 l1012808 w1012811 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1012810 w1012811 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1012582 w1012583 l1012741 l1012742 w1012810 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w1012810 w1012811 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012582 l1012741 w1012745 l1012807 w1012810 hR; omega))

theorem sub1012832 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012584 : s 3 + q = (s 9 + 0 * K))
    (hs1012829 : s 9 - q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012582 := Wc (s 3) (s 3 + q) (by ring)
  have w1012583 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1012823 := L9 (0) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - m9 hlast hs1012584; omega)
  have l1012824 := L8 (0) (s 3 + q - 1) (by clear * - m8 hs1012584; omega) (by clear * - hs1012584; omega)
  have w1012827 := Wc (s 9 - q) (s 9) (by ring)
  have w1012828 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1012830 := L3 (0) (s 9 - q) (by clear * - hs1012584; omega) (by clear * - m3 hs1012584; omega)
  have l1012831 := L2 (0) (s 9 - q - 1) (by clear * - m2 hs1012584; omega) (by clear * - hs1012584; omega)
  have A1012833 := loc2u (s 3 - q)
  have w1012834 := Wc (s 3 - q) (s 3) (by ring)
  have w1012835 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs1012836 : ((s 9 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)) ∨ s 3 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 3 - q ∧ s 3 - q < (s 2 + 0 * K)) := by have hR := rU_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012833 (by clear * - hq1 hs1012584; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j3 p0 g0 g3 w1012834 w1012835 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1012582 l1012823 w1012834 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w1012834 hR; omega); (next => clear * - j3 p3 g3 w1012834 hR; omega)
  clear A1012833
  rcases hs1012836 with hs1012836 | hs1012836 | hs1012836
  ·
    have l1012837 := L9 (-1) (s 3 - q) (by clear * - hs1012836; omega) (by clear * - hs1012836; omega)
    have l1012838 := L9 (-1) (s 3 - q - 1) (by clear * - hs1012836; omega) (by clear * - hs1012836; omega)
    have A1012839 := loc2t (s 6 + q)
    have w1012840 := Wc (s 6) (s 6 + q) (by ring)
    have w1012841 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1012842 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012839 (by clear * - m3 m4 m5 hs1012584; omega) (by clear * - m6 m7 m8 hs1012836; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012582 l1012823 w1012841 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012582 l1012823 w1012841 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 j6 p2 p3 p4 p5 p6 g2 g4 g5 g6 w1012582 l1012823 w1012835 l1012838 w1012840 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012582 l1012823 w1012835 l1012838 w1012841 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012582 l1012823 w1012835 l1012838 w1012841 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012582 l1012823 w1012835 l1012838 w1012840 hR; omega)
    clear A1012839
    have l1012843 := L0 (1) (s 6 + q) (by clear * - hs1012842; omega) (by clear * - hs1012842; omega)
    have l1012844 := L0 (1) (s 6 + q - 1) (by clear * - hs1012842; omega) (by clear * - hs1012842; omega)
    have A1012845 := loc2t (s 0 + q)
    have w1012846 := Wc (s 0) (s 0 + q) (by ring)
    have w1012847 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1012848 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012845 (by clear * - hs1012836; omega) (by clear * - hq1 hs1012842; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j3 p0 g0 g3 w1012835 l1012838 w1012846 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1012840 l1012843 w1012846 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1012840 l1012843 w1012846 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w1012582 l1012823 w1012847 hR; omega)
    clear A1012845
    have l1012849 := L5 (0) (s 0 + q) (by clear * - hs1012848; omega) (by clear * - hq1 hs1012842; omega)
    have l1012850 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1012848; omega) (by clear * - hs1012848; omega)
    have A1012851 := loc2t (s 1 + q)
    have w1012852 := Wc (s 1) (s 1 + q) (by ring)
    have w1012853 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012854 : s 1 + q = (s 7 + 0 * K) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012851 (by clear * - hs1012842 hs1012848; omega) (by clear * - m1 m2 hs1012584; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 w1012582 l1012823 w1012835 l1012838 w1012852 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1012841 l1012844 w1012852 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1012841 l1012844 w1012852 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 j6 p1 p2 p3 p4 p5 p6 g2 g4 g5 g6 w1012582 l1012823 w1012835 l1012838 w1012840 l1012843 w1012852 w1012853 hR; omega); (next => clear * - j1 j8 p8 g1 g8 w1012852 w1012853 hR; omega); (next => clear * - j2 j4 j5 j6 p1 p2 p3 p4 p5 p6 g2 g4 g5 g6 w1012582 l1012823 w1012835 l1012838 w1012840 l1012843 w1012852 w1012853 hR; omega)
    clear A1012851
    have l1012855 := L7 (0) (s 1 + q) (by clear * - hs1012854; omega) (by clear * - m7 hs1012854; omega)
    have l1012856 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs1012854; omega) (by clear * - hs1012854; omega)
    have A1012857 := loc2t (s 4 + q)
    have w1012858 := Wc (s 4) (s 4 + q) (by ring)
    have w1012859 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1012860 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 hs1012584 hs1012848; omega
    clear A1012857
    have l1012861 := L9 (0) (s 4 + q) (by clear * - hs1012860; omega) (by clear * - hs1012860; omega)
    have l1012862 := L9 (0) (s 4 + q - 1) (by clear * - hs1012860; omega) (by clear * - hs1012860; omega)
    have A1012863 := loc2t (s 5 + q)
    have w1012864 := Wc (s 5) (s 5 + q) (by ring)
    have w1012865 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012863 (by clear * - m4 hs1012860; omega) (by clear * - hq1 hs1012848; omega); clear * - j4 j5 p4 p5 g4 g5 w1012582 l1012823 w1012864 hR; omega)
  ·
    have l1012866 := L1 (0) (s 3 - q) (by clear * - hs1012836; omega) (by clear * - m1 hs1012836; omega)
    have l1012867 := L0 (0) (s 3 - q - 1) (by clear * - m0 hs1012836; omega) (by clear * - hs1012836; omega)
    have A1012868 := loc2t (s 1 + q)
    have w1012869 := Wc (s 1) (s 1 + q) (by ring)
    have w1012870 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012871 : s 1 + q = (s 3 + 0 * K) := by clear * - hs1012836; omega
    clear A1012868
    have l1012872 := L3 (0) (s 1 + q) (by clear * - hs1012836; omega) (by clear * - m3 hs1012836; omega)
    have l1012873 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs1012836; omega) (by clear * - hs1012836; omega)
    have A1012874 := loc2u (s 6 - q)
    have w1012875 := Wc (s 6 - q) (s 6) (by ring)
    have w1012876 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1012877 : ((s 2 + 0 * K) < s 6 - q ∧ s 6 - q < (s 3 + 0 * K)) := by have hR := rU_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012874 (by clear * - m3 m4 m5 hs1012836; omega) (by clear * - m6 m7 m8 hs1012584; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012834 l1012866 w1012876 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012834 l1012866 w1012876 hR; omega); (next => clear * - hR; omega)
    clear A1012874
    have l1012878 := L2 (0) (s 6 - q) (by clear * - hs1012877; omega) (by clear * - hs1012877; omega)
    have l1012879 := L2 (0) (s 6 - q - 1) (by clear * - hs1012877; omega) (by clear * - hs1012877; omega)
    have A1012880 := loc2t (s 0 + q)
    have w1012881 := Wc (s 0) (s 0 + q) (by ring)
    have w1012882 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1012883 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012880 (by clear * - hA m1 m9 hlast hs1012584 hs1012836 hs1012877; omega) (by clear * - m0 hs1012836; omega); rcases hR with hR | hR | hR; (next => clear * - j1 p1 g1 w1012881 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w1012582 l1012823 w1012875 l1012878 w1012882 hR; omega)
    clear A1012880
    have l1012884 := L2 (0) (s 0 + q) (by clear * - hs1012883; omega) (by clear * - hs1012877 hs1012883; omega)
    have l1012885 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1012883; omega) (by clear * - hs1012883; omega)
    have A1012886 := loc2t (s 2 + q)
    have w1012887 := Wc (s 2) (s 2 + q) (by ring)
    have w1012888 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1012889 : s 2 + q = (s 5 + 0 * K) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012886 (by clear * - m1 hs1012836; omega) (by clear * - hs1012877; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 p3 g3 w1012887 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1012875 l1012878 w1012887 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1012875 l1012878 w1012887 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p2 p4 p5 g4 g5 w1012834 l1012866 w1012888 hR; omega)
    clear A1012886
    have l1012890 := L5 (0) (s 2 + q) (by clear * - hs1012889; omega) (by clear * - hs1012877; omega)
    have l1012891 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs1012889; omega) (by clear * - hs1012889; omega)
    have A1012892 := loc2t (s 5 + q)
    have w1012893 := Wc (s 5) (s 5 + q) (by ring)
    have w1012894 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_23_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012892 (by clear * - hA m9 hlast hs1012584 hs1012836 hs1012883 hs1012889; omega) (by clear * - m5 m6 m7 m8 m9 hlast hs1012883; omega); rcases hR with hR | hR; (next => clear * - j1 j5 p1 g1 g5 w1012893 w1012894 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1012834 l1012866 w1012893 hR; omega))
  ·
    have l1012895 := L1 (0) (s 3 - q) (by clear * - hs1012836; omega) (by clear * - hs1012836; omega)
    have l1012896 := L1 (0) (s 3 - q - 1) (by clear * - hs1012836; omega) (by clear * - hs1012836; omega)
    have A1012897 := loc2t (s 1 + q)
    have w1012898 := Wc (s 1) (s 1 + q) (by ring)
    have w1012899 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012900 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012897 (by clear * - hq1 hq2; omega) (by clear * - hs1012836; omega); rcases hR with hR | hR | hR; (next => clear * - j1 g1 w1012899 hR; omega); (next => clear * - j1 g1 w1012899 hR; omega); (next => clear * - hR; omega)
    clear A1012897
    have l1012901 := L2 (0) (s 1 + q) (by clear * - hs1012900; omega) (by clear * - hs1012836; omega)
    have l1012902 := L2 (0) (s 1 + q - 1) (by clear * - hs1012900; omega) (by clear * - hs1012836; omega)
    have A1012903 := loc2t (s 6 + q)
    have w1012904 := Wc (s 6) (s 6 + q) (by ring)
    have w1012905 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012903 (by clear * - m3 m4 m5 hs1012584; omega) (by clear * - m0 m6 m7 m8 m9 hlast hs1012836; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012582 l1012823 w1012905 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012582 l1012823 w1012905 hR; omega); (next => clear * - j4 j5 j6 p1 p3 p4 p5 p6 g4 g5 g6 w1012834 w1012835 l1012895 l1012896 w1012899 l1012902 w1012904 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1012904 w1012905 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012834 l1012895 w1012905 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012834 l1012895 w1012905 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012834 w1012835 l1012895 l1012896 w1012904 hR; omega))

theorem sub1012825 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1012584 : s 3 + q = (s 9 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1012582 := Wc (s 3) (s 3 + q) (by ring)
  have w1012583 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1012823 := L9 (0) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - m9 hlast hs1012584; omega)
  have l1012824 := L8 (0) (s 3 + q - 1) (by clear * - m8 hs1012584; omega) (by clear * - hs1012584; omega)
  have A1012826 := loc2u (s 9 - q)
  have w1012827 := Wc (s 9 - q) (s 9) (by ring)
  have w1012828 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have hs1012829 : s 9 - q = (s 3 + 0 * K) := by clear * - hs1012584; omega
  clear A1012826
  have l1012830 := L3 (0) (s 9 - q) (by clear * - hs1012584; omega) (by clear * - m3 hs1012584; omega)
  have l1012831 := L2 (0) (s 9 - q - 1) (by clear * - m2 hs1012584; omega) (by clear * - hs1012584; omega)
  exact sub1012832 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012584 hs1012829

theorem sub1012580 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1012581 := loc2t (s 3 + q)
  have w1012582 := Wc (s 3) (s 3 + q) (by ring)
  have w1012583 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1012584 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) ∨ s 3 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 3 + q ∧ s 3 + q < (s 1 + 1 * K)) ∨ s 3 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by have hR := rT_8_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012581 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w1012583 hR; omega); (next => clear * - j3 g3 w1012583 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 p5 g3 g5 w1012582 w1012583 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w1012582 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012582 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012582 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p8 g3 g8 w1012582 w1012583 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 p0 g0 g3 w1012582 w1012583 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w1012582 hR; omega); (next => clear * - j3 p3 g3 w1012582 hR; omega)
  clear A1012581
  rcases hs1012584 with hs1012584 | hs1012584 | hs1012584 | hs1012584 | hs1012584 | hs1012584 | hs1012584 | hs1012584 | hs1012584
  ·
    have l1012585 := L4 (0) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
    have l1012586 := L4 (0) (s 3 + q - 1) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
    have A1012587 := loc2u (s 7 - q)
    have w1012588 := Wc (s 7 - q) (s 7) (by ring)
    have w1012589 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    have hs1012590 : ((s 5 + 0 * K) < s 7 - q ∧ s 7 - q < (s 6 + 0 * K)) := by have hR := rU_28_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012587 (by clear * - m5 m6 hs1012584; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j5 j6 p5 p6 p7 g3 g5 g6 w1012583 l1012586 w1012589 hR; omega); (next => clear * - j3 j5 j6 p5 p6 p7 g3 g5 g6 w1012583 l1012586 w1012589 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1012589 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1012589 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 p7 g7 w1012588 hR; omega); (next => clear * - j7 p7 g7 w1012588 hR; omega)
    clear A1012587
    have l1012591 := L5 (0) (s 7 - q) (by clear * - hs1012590; omega) (by clear * - hs1012590; omega)
    have l1012592 := L5 (0) (s 7 - q - 1) (by clear * - hs1012590; omega) (by clear * - hs1012590; omega)
    have A1012593 := loc2t (s 7 + q)
    have w1012594 := Wc (s 7) (s 7 + q) (by ring)
    have w1012595 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_28_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012593 (by clear * - hA m0 m1 m2 m7 m8 m9 hlast hs1012584 hs1012590; omega) (by clear * - m0 m1 m2 m7 m8 m9 hlast hs1012584; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j5 p5 g3 g5 w1012583 l1012586 w1012588 l1012591 w1012594 hR; omega); (next => clear * - j3 j5 p5 g3 g5 w1012583 l1012586 w1012589 l1012592 w1012595 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1012595 hR; omega))
  ·
    have l1012596 := L7 (0) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - m7 hs1012584; omega)
    have l1012597 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs1012584; omega) (by clear * - hs1012584; omega)
    exact sub1012598 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012584
  ·
    have l1012741 := L7 (0) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
    have l1012742 := L7 (0) (s 3 + q - 1) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
    exact sub1012743 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012584
  ·
    have l1012812 := L8 (0) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
    have l1012813 := L8 (0) (s 3 + q - 1) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
    have A1012814 := loc2t (s 6 + q)
    have w1012815 := Wc (s 6) (s 6 + q) (by ring)
    have w1012816 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1012817 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_18_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012814 (by clear * - m3 m4 m5 hs1012584; omega) (by clear * - hq1 m6 m7 hs1012584; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012582 l1012812 w1012816 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012582 l1012812 w1012816 hR; omega); (next => clear * - j4 j5 j6 j9 p4 p5 p6 p9 g4 g5 g6 g9 w1012582 l1012812 w1012815 hR; omega); (next => clear * - j4 j5 j9 p4 p5 p6 p9 g4 g5 g9 w1012582 l1012812 w1012816 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1012815 w1012816 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012582 w1012583 l1012812 l1012813 w1012816 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012582 w1012583 l1012812 l1012813 w1012816 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012582 w1012583 l1012812 l1012813 w1012815 hR; omega)
    clear A1012814
    have l1012818 := L0 (1) (s 6 + q) (by clear * - hs1012817; omega) (by clear * - hs1012817; omega)
    have l1012819 := L0 (1) (s 6 + q - 1) (by clear * - hs1012817; omega) (by clear * - hs1012817; omega)
    have A1012820 := loc2t (s 0 + q)
    have w1012821 := Wc (s 0) (s 0 + q) (by ring)
    have w1012822 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_2_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012820 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012817; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 j9 p4 p5 p6 p9 p0 g4 g5 g6 g9 w1012582 l1012812 w1012815 l1012818 w1012822 hR; omega); (next => clear * - j1 p1 g1 w1012821 hR; omega); (next => clear * - j1 p1 g1 w1012821 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012582 w1012583 l1012812 l1012813 w1012815 l1012818 w1012821 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012582 w1012583 l1012812 l1012813 w1012815 l1012818 w1012821 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1012821 w1012822 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1012821 w1012822 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1012815 l1012818 w1012821 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1012815 l1012818 w1012821 hR; omega); (next => clear * - j4 j9 p4 p9 p0 g4 g9 w1012582 l1012812 w1012822 hR; omega); (next => clear * - j4 j5 j9 p4 p5 p9 p0 g4 g5 g9 w1012582 l1012812 w1012822 hR; omega))
  ·
    have l1012823 := L9 (0) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - m9 hlast hs1012584; omega)
    have l1012824 := L8 (0) (s 3 + q - 1) (by clear * - m8 hs1012584; omega) (by clear * - hs1012584; omega)
    exact sub1012825 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1012584
  ·
    have l1012906 := L9 (0) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
    have l1012907 := L9 (0) (s 3 + q - 1) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
    have A1012908 := loc2t (s 6 + q)
    have w1012909 := Wc (s 6) (s 6 + q) (by ring)
    have w1012910 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1012911 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012908 (by clear * - m3 m4 m5 hs1012584; omega) (by clear * - hq1 m6 m7 m8 hs1012584; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012582 l1012906 w1012910 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012582 l1012906 w1012910 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1012909 w1012910 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012582 w1012583 l1012906 l1012907 w1012910 hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w1012582 w1012583 l1012906 l1012907 w1012910 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012582 w1012583 l1012906 l1012907 w1012909 hR; omega)
    clear A1012908
    have l1012912 := L0 (1) (s 6 + q) (by clear * - hs1012911; omega) (by clear * - hs1012911; omega)
    have l1012913 := L0 (1) (s 6 + q - 1) (by clear * - hs1012911; omega) (by clear * - hs1012911; omega)
    have A1012914 := loc2t (s 0 + q)
    have w1012915 := Wc (s 0) (s 0 + q) (by ring)
    have w1012916 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1012917 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_2_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012914 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012911; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w1012582 l1012906 w1012909 l1012912 w1012916 hR; omega); (next => clear * - j1 p1 g1 w1012915 hR; omega); (next => clear * - j1 p1 g1 w1012915 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012582 w1012583 l1012906 l1012907 w1012909 l1012912 w1012915 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012582 w1012583 l1012906 l1012907 w1012909 l1012912 w1012915 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1012582 l1012906 w1012915 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1012582 l1012906 w1012915 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1012909 l1012912 w1012915 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1012909 l1012912 w1012915 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p0 g4 g5 w1012582 l1012906 w1012916 hR; omega)
    clear A1012914
    have l1012918 := L5 (0) (s 0 + q) (by clear * - hs1012917; omega) (by clear * - hq1 hs1012911; omega)
    have l1012919 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1012917; omega) (by clear * - hs1012917; omega)
    have A1012920 := loc2t (s 4 + q)
    have w1012921 := Wc (s 4) (s 4 + q) (by ring)
    have w1012922 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1012923 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 hs1012584 hs1012917; omega
    clear A1012920
    have l1012924 := L9 (0) (s 4 + q) (by clear * - hs1012923; omega) (by clear * - hs1012923; omega)
    have l1012925 := L9 (0) (s 4 + q - 1) (by clear * - hs1012923; omega) (by clear * - hs1012923; omega)
    have A1012926 := loc2t (s 5 + q)
    have w1012927 := Wc (s 5) (s 5 + q) (by ring)
    have w1012928 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012926 (by clear * - m3 m4 hs1012584; omega) (by clear * - hq1 hs1012917; omega); clear * - j4 j5 p4 p5 g4 g5 w1012582 l1012906 w1012927 hR; omega)
  ·
    have l1012929 := L0 (1) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
    have l1012930 := L0 (1) (s 3 + q - 1) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
    have A1012931 := loc2t (s 0 + q)
    have w1012932 := Wc (s 0) (s 0 + q) (by ring)
    have w1012933 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1012934 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_2_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012931 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012584; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1012582 l1012929 w1012933 hR; omega); (next => clear * - j1 p1 g1 w1012932 hR; omega); (next => clear * - j1 p1 g1 w1012932 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1012582 l1012929 w1012933 hR; omega)
    clear A1012931
    have l1012935 := L2 (0) (s 0 + q) (by clear * - hs1012934; omega) (by clear * - hq1 hs1012584; omega)
    have l1012936 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1012934; omega) (by clear * - hs1012934; omega)
    have A1012937 := loc2t (s 4 + q)
    have w1012938 := Wc (s 4) (s 4 + q) (by ring)
    have w1012939 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1012940 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012937 (by clear * - m3 hs1012584; omega) (by clear * - m4 m5 m6 m7 m8 m9 hlast hs1012934; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1012582 l1012929 w1012938 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1012582 l1012929 w1012938 hR; omega)
    clear A1012937
    have l1012941 := L0 (1) (s 4 + q) (by clear * - hs1012940; omega) (by clear * - hs1012940; omega)
    have l1012942 := L0 (1) (s 4 + q - 1) (by clear * - hs1012940; omega) (by clear * - hs1012940; omega)
    have A1012943 := loc2t (s 5 + q)
    have w1012944 := Wc (s 5) (s 5 + q) (by ring)
    have w1012945 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012943 (by clear * - m3 m4 hs1012584; omega) (by clear * - m5 m6 m7 m8 m9 hlast hs1012934; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w1012582 l1012929 w1012944 hR; omega); (next => clear * - j1 j4 j5 p1 p4 p5 g1 g4 g5 w1012582 l1012929 w1012944 hR; omega); (next => clear * - j1 j4 p1 p4 p5 g1 g4 w1012582 l1012929 w1012945 hR; omega))
  ·
    have l1012946 := L1 (1) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - m1 hs1012584; omega)
    have l1012947 := L0 (1) (s 3 + q - 1) (by clear * - m0 hs1012584; omega) (by clear * - hs1012584; omega)
    have A1012948 := loc2t (s 1 + q)
    have w1012949 := Wc (s 1) (s 1 + q) (by ring)
    have w1012950 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012951 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012948 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012584; omega); rcases hR with hR | hR | hR; (next => clear * - j1 g1 w1012950 hR; omega); (next => clear * - j1 g1 w1012950 hR; omega); (next => clear * - hR; omega)
    clear A1012948
    have l1012952 := L2 (0) (s 1 + q) (by clear * - hs1012951; omega) (by clear * - hs1012951; omega)
    have l1012953 := L2 (0) (s 1 + q - 1) (by clear * - hs1012951; omega) (by clear * - hs1012951; omega)
    have A1012954 := loc2t (s 6 + q)
    have w1012955 := Wc (s 6) (s 6 + q) (by ring)
    have w1012956 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012954 (by clear * - m3 m4 m5 hs1012584; omega) (by clear * - m0 m6 m7 m8 m9 hlast hs1012951; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012582 l1012946 w1012956 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012582 l1012946 w1012956 hR; omega); (next => clear * - j4 j5 j6 p4 p5 p6 g4 g5 g6 w1012582 l1012946 w1012949 l1012952 w1012955 hR; omega))
  ·
    have l1012957 := L1 (1) (s 3 + q) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
    have l1012958 := L1 (1) (s 3 + q - 1) (by clear * - hs1012584; omega) (by clear * - hs1012584; omega)
    have A1012959 := loc2t (s 1 + q)
    have w1012960 := Wc (s 1) (s 1 + q) (by ring)
    have w1012961 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1012962 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012959 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1012584; omega); rcases hR with hR | hR | hR; (next => clear * - j1 g1 w1012961 hR; omega); (next => clear * - j1 g1 w1012961 hR; omega); (next => clear * - hR; omega)
    clear A1012959
    have l1012963 := L2 (0) (s 1 + q) (by clear * - hs1012962; omega) (by clear * - hs1012962; omega)
    have l1012964 := L2 (0) (s 1 + q - 1) (by clear * - hs1012962; omega) (by clear * - hs1012962; omega)
    have A1012965 := loc2t (s 6 + q)
    have w1012966 := Wc (s 6) (s 6 + q) (by ring)
    have w1012967 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012965 (by clear * - m3 m4 m5 hs1012584; omega) (by clear * - hq1 m0 m6 m7 m8 m9 hlast hs1012584; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012582 l1012957 w1012967 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1012582 l1012957 w1012967 hR; omega); (next => clear * - j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w1012582 w1012583 l1012957 l1012958 w1012966 hR; omega))

end J10CycleWords
