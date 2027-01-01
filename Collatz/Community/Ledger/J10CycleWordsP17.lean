import Collatz.Community.Ledger.J10CycleWordsLoc3

/-!
# `J = 10` cycle words: generated case analysis, part 17

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-+--+-++, -+-+--++--, -+-+--++-+, -+-+--+++-, -+-+--++++, -+-+-+----, -+-+-+---+, -+-+-+--+- of the labels `(v 0, …, v 9)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J10CycleWords

set_option maxHeartbeats 4000000

theorem sub3005962 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3005931 : s 0 + q = (s 2 + 0 * K))
    (hs3005938 : s 2 - q = (s 0 + 0 * K))
    (hs3005945 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)))
    (hs3005952 : s 9 + q = (s 1 + 1 * K))
    (hs3005959 : s 1 - q = (s 9 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3005929 := Wc (s 0) (s 0 + q) (by ring)
  have w3005930 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3005932 := L2 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m2 hs3005931; omega)
  have l3005933 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005936 := Wc (s 2 - q) (s 2) (by ring)
  have w3005937 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3005939 := L0 (0) (s 2 - q) (by clear * - hs3005931; omega) (by clear * - m0 hs3005931; omega)
  have l3005940 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005943 := Wc (s 8) (s 8 + q) (by ring)
  have w3005944 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3005946 := L0 (1) (s 8 + q) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
  have l3005947 := L0 (1) (s 8 + q - 1) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
  have w3005950 := Wc (s 9) (s 9 + q) (by ring)
  have w3005951 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3005953 := L1 (1) (s 9 + q) (by clear * - hs3005952; omega) (by clear * - m1 hs3005952; omega)
  have l3005954 := L0 (1) (s 9 + q - 1) (by clear * - m8 hs3005945; omega) (by clear * - hs3005952; omega)
  have w3005957 := Wc (s 1 - q) (s 1) (by ring)
  have w3005958 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l3005960 := L9 (-1) (s 1 - q) (by clear * - hs3005952; omega) (by clear * - m1 hs3005931; omega)
  have l3005961 := L8 (-1) (s 1 - q - 1) (by clear * - hs3005945; omega) (by clear * - hs3005952; omega)
  have A3005963 := loc2t (s 7 + q)
  have w3005964 := Wc (s 7) (s 7 + q) (by ring)
  have w3005965 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3005966 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) ∨ s 7 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005963 (by clear * - hq1 hq2; omega) (by clear * - m7 hs3005945; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w3005964 hR; omega); (next => clear * - j8 p8 g8 w3005964 hR; omega); (next => clear * - j1 j8 p1 p8 p0 g1 g8 w3005930 l3005933 w3005943 l3005946 w3005964 hR; omega); (next => clear * - j1 j8 p1 p8 p0 g1 g8 w3005930 l3005933 w3005943 l3005946 w3005964 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3005963
  rcases hs3005966 with hs3005966 | hs3005966 | hs3005966
  ·
    have l3005967 := L7 (0) (s 7 + q) (by clear * - hs3005966; omega) (by clear * - hs3005966; omega)
    have l3005968 := L7 (0) (s 7 + q - 1) (by clear * - hs3005966; omega) (by clear * - hs3005966; omega)
    have A3005969 := loc2t (s 1 + q)
    have w3005970 := Wc (s 1) (s 1 + q) (by ring)
    have w3005971 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005969 (by clear * - hA hs3005945 hs3005966; omega) (by clear * - m1 m2 m3 m4 m5 m6 hs3005966; omega); clear * - j1 j8 p1 p8 g1 g8 w3005943 l3005946 w3005970 hR; omega)
  ·
    have l3005972 := L0 (1) (s 7 + q) (by clear * - hs3005966; omega) (by clear * - m7 hs3005945; omega)
    have l3005973 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs3005966; omega) (by clear * - hs3005966; omega)
    have A3005974 := loc2t (s 2 + q)
    have w3005975 := Wc (s 2) (s 2 + q) (by ring)
    have w3005976 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3005977 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005974 (by clear * - hA m2 m3 m4 m5 m6 hs3005931 hs3005966; omega) (by clear * - hq1 hs3005931; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3005943 l3005946 w3005976 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3005943 l3005946 w3005976 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3005929 l3005932 w3005944 l3005947 w3005975 hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3005929 l3005932 w3005944 l3005947 w3005975 hR; omega)
    clear A3005974
    have l3005978 := L8 (0) (s 2 + q) (by clear * - hs3005977; omega) (by clear * - hs3005977; omega)
    have l3005979 := L8 (0) (s 2 + q - 1) (by clear * - hs3005977; omega) (by clear * - hs3005977; omega)
    have A3005980 := loc2t (s 5 + q)
    have w3005981 := Wc (s 5) (s 5 + q) (by ring)
    have w3005982 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3005983 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005980 (by clear * - m2 m3 m4 hs3005977; omega) (by clear * - m5 m6 hs3005966; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w3005943 l3005946 w3005981 hR; omega); (next => clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w3005943 l3005946 w3005981 hR; omega)
    clear A3005980
    have l3005984 := L8 (0) (s 5 + q) (by clear * - hs3005983; omega) (by clear * - hs3005983; omega)
    have l3005985 := L8 (0) (s 5 + q - 1) (by clear * - hs3005983; omega) (by clear * - hs3005983; omega)
    have A3005986 := loc2t (s 3 + q)
    have w3005987 := Wc (s 3) (s 3 + q) (by ring)
    have w3005988 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005986 (by clear * - m2 hs3005977; omega) (by clear * - m3 m4 hs3005983; omega); clear * - j4 j5 p4 p5 g4 g5 w3005981 l3005984 w3005987 hR; omega)
  ·
    have l3005989 := L0 (1) (s 7 + q) (by clear * - hs3005966; omega) (by clear * - hs3005966; omega)
    have l3005990 := L0 (1) (s 7 + q - 1) (by clear * - hs3005966; omega) (by clear * - hs3005966; omega)
    have A3005991 := loc2u (s 0 - q)
    have w3005992 := Wc (s 0 - q) (s 0) (by ring)
    have w3005993 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3005994 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 5 - 1 * K) := by have hR := rU_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005991 (by clear * - hq1 hs3005931; omega) (by clear * - hs3005966; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 j9 p9 p0 g8 g9 w3005929 l3005932 w3005944 l3005947 w3005993 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w3005930 l3005933 w3005992 w3005993 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3005992 w3005993 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3005944 l3005947 w3005992 w3005993 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w3005930 l3005933 w3005965 l3005990 w3005993 hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w3005930 l3005933 w3005965 l3005990 w3005993 hR; omega); (next => clear * - j8 j9 p7 p9 p0 g8 g9 w3005944 l3005947 w3005965 l3005990 w3005993 hR; omega)
    clear A3005991
    rcases hs3005994 with hs3005994 | hs3005994
    ·
      have l3005995 := L4 (-1) (s 0 - q) (by clear * - hs3005994; omega) (by clear * - m4 hs3005994; omega)
      have l3005996 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3005994; omega) (by clear * - hs3005994; omega)
      have A3005997 := loc2t (s 4 + q)
      have w3005998 := Wc (s 4) (s 4 + q) (by ring)
      have w3005999 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3006000 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3005994; omega
      clear A3005997
      have l3006001 := L0 (1) (s 4 + q) (by clear * - hs3006000; omega) (by clear * - m4 m5 m6 m7 hs3005945; omega)
      have l3006002 := L9 (0) (s 4 + q - 1) (by clear * - m1 hs3005931 hs3005952 hs3005994; omega) (by clear * - hs3005994; omega)
      have A3006003 := loc2t (s 5 + q)
      have w3006004 := Wc (s 5) (s 5 + q) (by ring)
      have w3006005 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3006006 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs3005945 hs3005994; omega
      clear A3006003
      have l3006007 := L0 (1) (s 5 + q) (by clear * - hs3006006; omega) (by clear * - hs3006006; omega)
      have l3006008 := L0 (1) (s 5 + q - 1) (by clear * - hs3006006; omega) (by clear * - hs3006006; omega)
      have A3006009 := loc2t (s 6 + q)
      have w3006010 := Wc (s 6) (s 6 + q) (by ring)
      have w3006011 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3006012 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs3005945 hs3005994; omega
      clear A3006009
      have l3006013 := L0 (1) (s 6 + q) (by clear * - hs3006012; omega) (by clear * - hs3006012; omega)
      have l3006014 := L0 (1) (s 6 + q - 1) (by clear * - hs3006012; omega) (by clear * - hs3006012; omega)
      have A3006015 := loc2u (s 4 - q)
      have w3006016 := Wc (s 4 - q) (s 4) (by ring)
      have w3006017 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs3006018 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006015 (by clear * - hq1 hs3006000; omega) (by clear * - hA m1 hs3005931 hs3005945 hs3006000; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w3005993 l3005996 w3006017 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w3005993 l3005996 w3006017 hR; omega); (next => clear * - hR; omega)
      clear A3006015
      have l3006019 := L1 (0) (s 4 - q) (by clear * - hs3006018; omega) (by clear * - hs3006018; omega)
      have l3006020 := L1 (0) (s 4 - q - 1) (by clear * - hs3006018; omega) (by clear * - hs3006018; omega)
      have A3006021 := loc2t (s 2 + q)
      have w3006022 := Wc (s 2) (s 2 + q) (by ring)
      have w3006023 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_19_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006021 (by clear * - hA hs3005931 hs3005952 hs3005994 hs3006018; omega) (by clear * - m2 m3 hs3005994; omega); rcases hR with hR | hR; (next => clear * - j1 j9 p1 p2 p9 g1 g9 w3005929 l3005932 w3006022 w3006023 hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3005929 l3005932 w3005944 l3005947 w3006022 hR; omega))
    ·
      have l3006024 := L5 (-1) (s 0 - q) (by clear * - hs3005994; omega) (by clear * - m5 hs3005994; omega)
      have l3006025 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs3005994; omega) (by clear * - hs3005994; omega)
      have A3006026 := loc2t (s 3 + q)
      have w3006027 := Wc (s 3) (s 3 + q) (by ring)
      have w3006028 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3006029 : s 3 + q = (s 9 + 0 * K) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006026 (by clear * - hA m1 m2 hs3005931 hs3005945 hs3005994; omega) (by clear * - m3 m4 hs3005994; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w3006027 hR; omega); (next => clear * - j4 j8 j9 p4 p7 p9 p0 g4 g8 g9 w3005944 l3005947 w3005965 l3005990 w3005993 l3006025 w3006027 hR; omega); (next => clear * - j4 j8 j9 p3 p4 p9 p0 g4 g8 g9 w3005929 l3005932 w3005944 l3005947 w3005993 l3006025 w3006027 w3006028 hR; omega); (next => clear * - j3 j7 p7 g3 g7 w3006027 w3006028 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j7 k2 p1 p2 p3 p4 g1 g3 g4 g7 w3005965 l3005990 w3005993 l3006025 w3006027 hR; omega); (next => clear * - j4 j9 p4 p9 p0 g4 g9 w3005993 l3006025 w3006027 hR; omega); (next => clear * - j4 j9 p4 p9 p0 g4 g9 w3005993 l3006025 w3006027 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p3 p9 g8 g9 w3005929 l3005932 w3005944 l3005947 w3006028 hR; omega)
      clear A3006026
      have l3006030 := L9 (0) (s 3 + q) (by clear * - hs3006029; omega) (by clear * - m3 m4 hs3005994; omega)
      have l3006031 := L8 (0) (s 3 + q - 1) (by clear * - m8 hs3006029; omega) (by clear * - hs3006029; omega)
      have A3006032 := loc2t (s 4 + q)
      have w3006033 := Wc (s 4) (s 4 + q) (by ring)
      have w3006034 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3006035 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m3 m4 hs3005994 hs3006029; omega
      clear A3006032
      have l3006036 := L9 (0) (s 4 + q) (by clear * - hs3006035; omega) (by clear * - hs3006035; omega)
      have l3006037 := L9 (0) (s 4 + q - 1) (by clear * - hs3006035; omega) (by clear * - hs3006035; omega)
      have A3006038 := loc2t (s 5 + q)
      have w3006039 := Wc (s 5) (s 5 + q) (by ring)
      have w3006040 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3006041 : s 5 + q = (s 0 + 1 * K) := by clear * - hs3005994; omega
      clear A3006038
      have l3006042 := L0 (1) (s 5 + q) (by clear * - hs3005994; omega) (by clear * - m5 m6 m7 hs3005945; omega)
      have l3006043 := L9 (0) (s 5 + q - 1) (by clear * - m4 hs3006035; omega) (by clear * - hs3005994; omega)
      have A3006044 := loc2t (s 6 + q)
      have w3006045 := Wc (s 6) (s 6 + q) (by ring)
      have w3006046 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3006047 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 m7 hs3005945 hs3005994; omega
      clear A3006044
      have l3006048 := L0 (1) (s 6 + q) (by clear * - hs3006047; omega) (by clear * - hs3006047; omega)
      have l3006049 := L0 (1) (s 6 + q - 1) (by clear * - hs3006047; omega) (by clear * - hs3006047; omega)
      have A3006050 := loc2u (s 3 - q)
      have w3006051 := Wc (s 3 - q) (s 3) (by ring)
      have w3006052 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006050 (by clear * - m2 hs3005931; omega) (by clear * - hA m3 m4 m5 m6 m7 hs3005945 hs3005952 hs3006029; omega); clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w3006027 l3006030 w3006051 hR; omega)

theorem sub3005955 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3005931 : s 0 + q = (s 2 + 0 * K))
    (hs3005938 : s 2 - q = (s 0 + 0 * K))
    (hs3005945 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)))
    (hs3005952 : s 9 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3005929 := Wc (s 0) (s 0 + q) (by ring)
  have w3005930 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3005932 := L2 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m2 hs3005931; omega)
  have l3005933 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005936 := Wc (s 2 - q) (s 2) (by ring)
  have w3005937 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3005939 := L0 (0) (s 2 - q) (by clear * - hs3005931; omega) (by clear * - m0 hs3005931; omega)
  have l3005940 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005943 := Wc (s 8) (s 8 + q) (by ring)
  have w3005944 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3005946 := L0 (1) (s 8 + q) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
  have l3005947 := L0 (1) (s 8 + q - 1) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
  have w3005950 := Wc (s 9) (s 9 + q) (by ring)
  have w3005951 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3005953 := L1 (1) (s 9 + q) (by clear * - hs3005952; omega) (by clear * - m1 hs3005952; omega)
  have l3005954 := L0 (1) (s 9 + q - 1) (by clear * - m8 hs3005945; omega) (by clear * - hs3005952; omega)
  have A3005956 := loc2u (s 1 - q)
  have w3005957 := Wc (s 1 - q) (s 1) (by ring)
  have w3005958 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs3005959 : s 1 - q = (s 9 - 1 * K) := by clear * - hs3005952; omega
  clear A3005956
  have l3005960 := L9 (-1) (s 1 - q) (by clear * - hs3005952; omega) (by clear * - m1 hs3005931; omega)
  have l3005961 := L8 (-1) (s 1 - q - 1) (by clear * - hs3005945; omega) (by clear * - hs3005952; omega)
  exact sub3005962 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3005931 hs3005938 hs3005945 hs3005952 hs3005959

theorem sub3006091 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3005931 : s 0 + q = (s 2 + 0 * K))
    (hs3005938 : s 2 - q = (s 0 + 0 * K))
    (hs3005945 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)))
    (hs3005952 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    (hs3006059 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)))
    (hs3006066 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3005929 := Wc (s 0) (s 0 + q) (by ring)
  have w3005930 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3005932 := L2 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m2 hs3005931; omega)
  have l3005933 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005936 := Wc (s 2 - q) (s 2) (by ring)
  have w3005937 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3005939 := L0 (0) (s 2 - q) (by clear * - hs3005931; omega) (by clear * - m0 hs3005931; omega)
  have l3005940 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005943 := Wc (s 8) (s 8 + q) (by ring)
  have w3005944 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3005946 := L0 (1) (s 8 + q) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
  have l3005947 := L0 (1) (s 8 + q - 1) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
  have w3005950 := Wc (s 9) (s 9 + q) (by ring)
  have w3005951 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3006053 := L1 (1) (s 9 + q) (by clear * - hs3005952; omega) (by clear * - hs3005952; omega)
  have l3006054 := L1 (1) (s 9 + q - 1) (by clear * - hs3005952; omega) (by clear * - hs3005952; omega)
  have w3006057 := Wc (s 1 - q) (s 1) (by ring)
  have w3006058 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l3006060 := L8 (-1) (s 1 - q) (by clear * - hs3005945; omega) (by clear * - hs3005952; omega)
  have l3006061 := L8 (-1) (s 1 - q - 1) (by clear * - hs3005945; omega) (by clear * - hs3005952; omega)
  have w3006064 := Wc (s 7) (s 7 + q) (by ring)
  have w3006065 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l3006089 := L0 (1) (s 7 + q) (by clear * - hs3006066; omega) (by clear * - hs3006066; omega)
  have l3006090 := L0 (1) (s 7 + q - 1) (by clear * - hs3006066; omega) (by clear * - hs3006066; omega)
  have A3006092 := loc2u (s 0 - q)
  have w3006093 := Wc (s 0 - q) (s 0) (by ring)
  have w3006094 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs3006095 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 5 - 1 * K) := by have hR := rU_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006092 (by clear * - hq1 hs3005931; omega) (by clear * - hs3006066; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j9 p1 p0 g1 g9 w3005929 l3005932 w3005951 l3006054 w3006094 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w3005930 l3005933 w3006093 w3006094 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3006093 w3006094 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p0 g1 g9 w3005951 l3006054 w3006093 w3006094 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w3005930 l3005933 w3006065 l3006090 w3006094 hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w3005930 l3005933 w3006065 l3006090 w3006094 hR; omega); (next => clear * - j1 j9 p1 p7 p0 g1 g9 w3005951 l3006054 w3006065 l3006090 w3006094 hR; omega)
  clear A3006092
  rcases hs3006095 with hs3006095 | hs3006095
  ·
    have l3006096 := L4 (-1) (s 0 - q) (by clear * - hs3006095; omega) (by clear * - m4 hs3006095; omega)
    have l3006097 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3006095; omega) (by clear * - hs3006095; omega)
    have A3006098 := loc2t (s 4 + q)
    have w3006099 := Wc (s 4) (s 4 + q) (by ring)
    have w3006100 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3006101 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3006095; omega
    clear A3006098
    have l3006102 := L0 (1) (s 4 + q) (by clear * - hs3006101; omega) (by clear * - m4 m5 m6 m7 hs3005945; omega)
    have l3006103 := L9 (0) (s 4 + q - 1) (by clear * - hs3005931 hs3005952 hs3006095; omega) (by clear * - hs3006101; omega)
    have A3006104 := loc2t (s 5 + q)
    have w3006105 := Wc (s 5) (s 5 + q) (by ring)
    have w3006106 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3006107 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs3005945 hs3006095; omega
    clear A3006104
    have l3006108 := L0 (1) (s 5 + q) (by clear * - hs3006107; omega) (by clear * - hs3006107; omega)
    have l3006109 := L0 (1) (s 5 + q - 1) (by clear * - hs3006107; omega) (by clear * - hs3006107; omega)
    have A3006110 := loc2t (s 6 + q)
    have w3006111 := Wc (s 6) (s 6 + q) (by ring)
    have w3006112 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3006113 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs3005945 hs3006101; omega
    clear A3006110
    have l3006114 := L0 (1) (s 6 + q) (by clear * - hs3006113; omega) (by clear * - hs3006113; omega)
    have l3006115 := L0 (1) (s 6 + q - 1) (by clear * - hs3006113; omega) (by clear * - hs3006113; omega)
    have A3006116 := loc2u (s 4 - q)
    have w3006117 := Wc (s 4 - q) (s 4) (by ring)
    have w3006118 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs3006119 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006116 (by clear * - m2 m3 hs3005931; omega) (by clear * - hA hs3005931 hs3005945 hs3005952 hs3006095; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w3006094 l3006097 w3006118 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w3006094 l3006097 w3006118 hR; omega); (next => clear * - hR; omega)
    clear A3006116
    have l3006120 := L1 (0) (s 4 - q) (by clear * - hs3006119; omega) (by clear * - hs3006119; omega)
    have l3006121 := L1 (0) (s 4 - q - 1) (by clear * - hs3006119; omega) (by clear * - hs3006119; omega)
    have A3006122 := loc2t (s 2 + q)
    have w3006123 := Wc (s 2) (s 2 + q) (by ring)
    have w3006124 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3006125 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006122 (by clear * - hA hs3005931 hs3005945 hs3006095 hs3006119; omega) (by clear * - m2 m3 hs3006095; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j9 p1 g1 g9 w3005929 l3005932 w3005951 l3006054 w3006123 hR; omega); (next => clear * - j1 j9 p1 g1 g9 w3005929 l3005932 w3005951 l3006054 w3006123 hR; omega)
    clear A3006122
    have l3006126 := L8 (0) (s 2 + q) (by clear * - hs3006125; omega) (by clear * - hs3006125; omega)
    have l3006127 := L8 (0) (s 2 + q - 1) (by clear * - hs3006125; omega) (by clear * - hs3006125; omega)
    have A3006128 := loc2u (s 5 - q)
    have w3006129 := Wc (s 5 - q) (s 5) (by ring)
    have w3006130 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006128 (by clear * - m4 hs3006119; omega) (by clear * - m5 m6 m7 hs3006125; omega); clear * - j1 j5 p1 p5 g1 g5 w3006093 l3006096 w3006129 hR; omega)
  ·
    have l3006131 := L5 (-1) (s 0 - q) (by clear * - hs3006095; omega) (by clear * - m5 hs3006095; omega)
    have l3006132 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs3006095; omega) (by clear * - hs3006095; omega)
    have A3006133 := loc2t (s 3 + q)
    have w3006134 := Wc (s 3) (s 3 + q) (by ring)
    have w3006135 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3006136 : s 3 + q = (s 9 + 0 * K) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006133 (by clear * - hA m2 hs3005931 hs3005945 hs3005952 hs3006095; omega) (by clear * - m3 m4 hs3006095; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w3006134 hR; omega); (next => clear * - j1 j4 j9 p1 p4 p7 p0 g1 g4 g9 w3005951 l3006054 w3006065 l3006090 w3006094 l3006132 w3006134 hR; omega); (next => clear * - j2 j4 j9 p2 p3 p4 p0 g2 g4 g9 w3005951 l3006054 w3006094 l3006132 w3006134 w3006135 hR; omega); (next => clear * - j3 j7 p7 g3 g7 w3006134 w3006135 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j7 k2 p1 p2 p3 p4 g1 g3 g4 g7 w3006065 l3006090 w3006094 l3006132 w3006134 hR; omega); (next => clear * - j4 j9 p4 p9 p0 g4 g9 w3006094 l3006132 w3006134 hR; omega); (next => clear * - j4 j9 p4 p9 p0 g4 g9 w3006094 l3006132 w3006134 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p3 g1 g9 w3005929 l3005932 w3005951 l3006054 w3006135 hR; omega)
    clear A3006133
    have l3006137 := L9 (0) (s 3 + q) (by clear * - hs3006136; omega) (by clear * - m3 m4 hs3006095; omega)
    have l3006138 := L8 (0) (s 3 + q - 1) (by clear * - hs3005945 hs3005952 hs3006136; omega) (by clear * - hs3006136; omega)
    have A3006139 := loc2t (s 4 + q)
    have w3006140 := Wc (s 4) (s 4 + q) (by ring)
    have w3006141 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3006142 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m3 m4 hs3006095 hs3006136; omega
    clear A3006139
    have l3006143 := L9 (0) (s 4 + q) (by clear * - hs3006142; omega) (by clear * - hs3006142; omega)
    have l3006144 := L9 (0) (s 4 + q - 1) (by clear * - hs3006142; omega) (by clear * - hs3006142; omega)
    have A3006145 := loc2t (s 5 + q)
    have w3006146 := Wc (s 5) (s 5 + q) (by ring)
    have w3006147 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3006148 : s 5 + q = (s 0 + 1 * K) := by clear * - hs3006095; omega
    clear A3006145
    have l3006149 := L0 (1) (s 5 + q) (by clear * - hs3006148; omega) (by clear * - m5 m6 m7 hs3005945; omega)
    have l3006150 := L9 (0) (s 5 + q - 1) (by clear * - m4 hs3006142; omega) (by clear * - hs3006095; omega)
    have A3006151 := loc2t (s 6 + q)
    have w3006152 := Wc (s 6) (s 6 + q) (by ring)
    have w3006153 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3006154 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 m7 hs3005945 hs3006148; omega
    clear A3006151
    have l3006155 := L0 (1) (s 6 + q) (by clear * - hs3006154; omega) (by clear * - hs3006154; omega)
    have l3006156 := L0 (1) (s 6 + q - 1) (by clear * - hs3006154; omega) (by clear * - hs3006154; omega)
    have A3006157 := loc2u (s 3 - q)
    have w3006158 := Wc (s 3 - q) (s 3) (by ring)
    have w3006159 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006157 (by clear * - m2 hs3005931; omega) (by clear * - hA m3 m4 hs3005931 hs3005945 hs3005952 hs3006095; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 p9 g1 g3 w3005951 l3006054 w3006135 l3006138 w3006158 hR; omega); (next => clear * - j4 j9 p4 p0 g4 g9 w3005951 l3006054 w3006094 l3006132 w3006158 hR; omega); (next => clear * - j4 j9 p4 p0 g4 g9 w3005951 l3006054 w3006094 l3006132 w3006158 hR; omega))

theorem sub3006062 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3005931 : s 0 + q = (s 2 + 0 * K))
    (hs3005938 : s 2 - q = (s 0 + 0 * K))
    (hs3005945 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)))
    (hs3005952 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    (hs3006059 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3005929 := Wc (s 0) (s 0 + q) (by ring)
  have w3005930 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3005932 := L2 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m2 hs3005931; omega)
  have l3005933 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005936 := Wc (s 2 - q) (s 2) (by ring)
  have w3005937 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3005939 := L0 (0) (s 2 - q) (by clear * - hs3005931; omega) (by clear * - m0 hs3005931; omega)
  have l3005940 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005943 := Wc (s 8) (s 8 + q) (by ring)
  have w3005944 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3005946 := L0 (1) (s 8 + q) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
  have l3005947 := L0 (1) (s 8 + q - 1) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
  have w3005950 := Wc (s 9) (s 9 + q) (by ring)
  have w3005951 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3006053 := L1 (1) (s 9 + q) (by clear * - hs3005952; omega) (by clear * - hs3005952; omega)
  have l3006054 := L1 (1) (s 9 + q - 1) (by clear * - hs3005952; omega) (by clear * - hs3005952; omega)
  have w3006057 := Wc (s 1 - q) (s 1) (by ring)
  have w3006058 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l3006060 := L8 (-1) (s 1 - q) (by clear * - hs3005945; omega) (by clear * - hs3005952; omega)
  have l3006061 := L8 (-1) (s 1 - q - 1) (by clear * - hs3005945; omega) (by clear * - hs3005952; omega)
  have A3006063 := loc2t (s 7 + q)
  have w3006064 := Wc (s 7) (s 7 + q) (by ring)
  have w3006065 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3006066 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) ∨ s 7 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006063 (by clear * - hq1 hq2; omega) (by clear * - m7 hs3005945; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w3006064 hR; omega); (next => clear * - j8 p8 g8 w3006064 hR; omega); (next => clear * - j1 j8 p1 p8 p0 g1 g8 w3005930 l3005933 w3005943 l3005946 w3006064 hR; omega); (next => clear * - j1 j8 p1 p8 p0 g1 g8 w3005930 l3005933 w3005943 l3005946 w3006064 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3006063
  rcases hs3006066 with hs3006066 | hs3006066 | hs3006066
  ·
    have l3006067 := L7 (0) (s 7 + q) (by clear * - hs3006066; omega) (by clear * - hs3006066; omega)
    have l3006068 := L7 (0) (s 7 + q - 1) (by clear * - hs3006066; omega) (by clear * - hs3006066; omega)
    have A3006069 := loc2t (s 1 + q)
    have w3006070 := Wc (s 1) (s 1 + q) (by ring)
    have w3006071 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006069 (by clear * - hA hs3005945 hs3006066; omega) (by clear * - m2 m3 m4 m5 m6 hs3005952 hs3006066; omega); clear * - j1 j8 p1 p8 g1 g8 w3005943 l3005946 w3006070 hR; omega)
  ·
    have l3006072 := L0 (1) (s 7 + q) (by clear * - hs3006066; omega) (by clear * - m7 hs3005945; omega)
    have l3006073 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs3006066; omega) (by clear * - hs3006066; omega)
    have A3006074 := loc2t (s 2 + q)
    have w3006075 := Wc (s 2) (s 2 + q) (by ring)
    have w3006076 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3006077 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006074 (by clear * - hA hs3005931 hs3005945 hs3005952 hs3006066; omega) (by clear * - hq1 hs3005931; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3005943 l3005946 w3006076 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3005943 l3005946 w3006076 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3005929 l3005932 w3005944 l3005947 w3006075 hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3005929 l3005932 w3005944 l3005947 w3006075 hR; omega)
    clear A3006074
    have l3006078 := L8 (0) (s 2 + q) (by clear * - hs3006077; omega) (by clear * - hs3006077; omega)
    have l3006079 := L8 (0) (s 2 + q - 1) (by clear * - hs3006077; omega) (by clear * - hs3006077; omega)
    have A3006080 := loc2t (s 5 + q)
    have w3006081 := Wc (s 5) (s 5 + q) (by ring)
    have w3006082 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3006083 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006080 (by clear * - m2 m3 m4 hs3006077; omega) (by clear * - m5 m6 hs3006066; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w3005943 l3005946 w3006081 hR; omega); (next => clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w3005943 l3005946 w3006081 hR; omega)
    clear A3006080
    have l3006084 := L8 (0) (s 5 + q) (by clear * - hs3006083; omega) (by clear * - hs3006083; omega)
    have l3006085 := L8 (0) (s 5 + q - 1) (by clear * - hs3006083; omega) (by clear * - hs3006083; omega)
    have A3006086 := loc2t (s 3 + q)
    have w3006087 := Wc (s 3) (s 3 + q) (by ring)
    have w3006088 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006086 (by clear * - m2 hs3006077; omega) (by clear * - m3 m4 hs3006083; omega); clear * - j4 j5 p4 p5 g4 g5 w3006081 l3006084 w3006087 hR; omega)
  ·
    have l3006089 := L0 (1) (s 7 + q) (by clear * - hs3006066; omega) (by clear * - hs3006066; omega)
    have l3006090 := L0 (1) (s 7 + q - 1) (by clear * - hs3006066; omega) (by clear * - hs3006066; omega)
    exact sub3006091 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3005931 hs3005938 hs3005945 hs3005952 hs3006059 hs3006066

theorem sub3006055 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3005931 : s 0 + q = (s 2 + 0 * K))
    (hs3005938 : s 2 - q = (s 0 + 0 * K))
    (hs3005945 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)))
    (hs3005952 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3005929 := Wc (s 0) (s 0 + q) (by ring)
  have w3005930 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3005932 := L2 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m2 hs3005931; omega)
  have l3005933 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005936 := Wc (s 2 - q) (s 2) (by ring)
  have w3005937 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3005939 := L0 (0) (s 2 - q) (by clear * - hs3005931; omega) (by clear * - m0 hs3005931; omega)
  have l3005940 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005943 := Wc (s 8) (s 8 + q) (by ring)
  have w3005944 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3005946 := L0 (1) (s 8 + q) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
  have l3005947 := L0 (1) (s 8 + q - 1) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
  have w3005950 := Wc (s 9) (s 9 + q) (by ring)
  have w3005951 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3006053 := L1 (1) (s 9 + q) (by clear * - hs3005952; omega) (by clear * - hs3005952; omega)
  have l3006054 := L1 (1) (s 9 + q - 1) (by clear * - hs3005952; omega) (by clear * - hs3005952; omega)
  have A3006056 := loc2u (s 1 - q)
  have w3006057 := Wc (s 1 - q) (s 1) (by ring)
  have w3006058 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs3006059 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)) := by clear * - hs3005945 hs3005952; omega
  clear A3006056
  have l3006060 := L8 (-1) (s 1 - q) (by clear * - hs3005945; omega) (by clear * - hs3005952; omega)
  have l3006061 := L8 (-1) (s 1 - q - 1) (by clear * - hs3005945; omega) (by clear * - hs3005952; omega)
  exact sub3006062 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3005931 hs3005938 hs3005945 hs3005952 hs3006059

theorem sub3005948 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3005931 : s 0 + q = (s 2 + 0 * K))
    (hs3005938 : s 2 - q = (s 0 + 0 * K))
    (hs3005945 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3005929 := Wc (s 0) (s 0 + q) (by ring)
  have w3005930 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3005932 := L2 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m2 hs3005931; omega)
  have l3005933 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005936 := Wc (s 2 - q) (s 2) (by ring)
  have w3005937 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3005939 := L0 (0) (s 2 - q) (by clear * - hs3005931; omega) (by clear * - m0 hs3005931; omega)
  have l3005940 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005943 := Wc (s 8) (s 8 + q) (by ring)
  have w3005944 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3005946 := L0 (1) (s 8 + q) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
  have l3005947 := L0 (1) (s 8 + q - 1) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
  have A3005949 := loc2t (s 9 + q)
  have w3005950 := Wc (s 9) (s 9 + q) (by ring)
  have w3005951 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs3005952 : s 9 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005949 (by clear * - m8 hs3005945; omega) (by clear * - m9 hlast hs3005931; omega); rcases hR with hR | hR | hR; (next => clear * - j8 j9 p9 g8 g9 w3005944 l3005947 w3005950 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3005949
  rcases hs3005952 with hs3005952 | hs3005952
  ·
    have l3005953 := L1 (1) (s 9 + q) (by clear * - hs3005952; omega) (by clear * - m1 hs3005952; omega)
    have l3005954 := L0 (1) (s 9 + q - 1) (by clear * - m8 hs3005945; omega) (by clear * - hs3005952; omega)
    exact sub3005955 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3005931 hs3005938 hs3005945 hs3005952
  ·
    have l3006053 := L1 (1) (s 9 + q) (by clear * - hs3005952; omega) (by clear * - hs3005952; omega)
    have l3006054 := L1 (1) (s 9 + q - 1) (by clear * - hs3005952; omega) (by clear * - hs3005952; omega)
    exact sub3006055 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3005931 hs3005938 hs3005945 hs3005952

theorem sub3006205 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3005931 : s 0 + q = (s 2 + 0 * K))
    (hs3005938 : s 2 - q = (s 0 + 0 * K))
    (hs3005945 : s 8 + q = (s 1 + 1 * K))
    (hs3006166 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    (hs3006173 : s 1 - q = (s 8 - 1 * K))
    (hs3006180 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3005929 := Wc (s 0) (s 0 + q) (by ring)
  have w3005930 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3005932 := L2 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m2 hs3005931; omega)
  have l3005933 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005936 := Wc (s 2 - q) (s 2) (by ring)
  have w3005937 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3005939 := L0 (0) (s 2 - q) (by clear * - hs3005931; omega) (by clear * - m0 hs3005931; omega)
  have l3005940 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005943 := Wc (s 8) (s 8 + q) (by ring)
  have w3005944 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3006160 := L1 (1) (s 8 + q) (by clear * - hs3005945; omega) (by clear * - m1 hs3005945; omega)
  have l3006161 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs3005945; omega) (by clear * - hs3005945; omega)
  have w3006164 := Wc (s 9) (s 9 + q) (by ring)
  have w3006165 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3006167 := L1 (1) (s 9 + q) (by clear * - hs3006166; omega) (by clear * - hs3006166; omega)
  have l3006168 := L1 (1) (s 9 + q - 1) (by clear * - hs3006166; omega) (by clear * - hs3006166; omega)
  have w3006171 := Wc (s 1 - q) (s 1) (by ring)
  have w3006172 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l3006174 := L8 (-1) (s 1 - q) (by clear * - hs3006173; omega) (by clear * - hs3006166; omega)
  have l3006175 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs3006173; omega) (by clear * - hs3005945; omega)
  have w3006178 := Wc (s 7) (s 7 + q) (by ring)
  have w3006179 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l3006203 := L0 (1) (s 7 + q) (by clear * - hs3006180; omega) (by clear * - hs3006180; omega)
  have l3006204 := L0 (1) (s 7 + q - 1) (by clear * - hs3006180; omega) (by clear * - hs3006180; omega)
  have A3006206 := loc2u (s 0 - q)
  have w3006207 := Wc (s 0 - q) (s 0) (by ring)
  have w3006208 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs3006209 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 5 - 1 * K) := by have hR := rU_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006206 (by clear * - hq1 hs3005931; omega) (by clear * - hs3006180; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j9 p1 p9 p0 g1 g9 w3005929 l3005932 w3005943 l3006160 w3006208 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w3005930 l3005933 w3006207 w3006208 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3006207 w3006208 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p9 p0 g1 g9 w3005943 l3006160 w3006207 w3006208 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w3005930 l3005933 w3006179 l3006204 w3006208 hR; omega); (next => clear * - j0 j6 p6 p7 g0 g6 w3006179 l3006204 w3006208 hR; omega); (next => clear * - j1 j9 p1 p7 p9 p0 g1 g9 w3005943 l3006160 w3006179 l3006204 w3006208 hR; omega)
  clear A3006206
  rcases hs3006209 with hs3006209 | hs3006209
  ·
    have l3006210 := L4 (-1) (s 0 - q) (by clear * - hs3006209; omega) (by clear * - m4 hs3006209; omega)
    have l3006211 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3006209; omega) (by clear * - hs3006209; omega)
    have A3006212 := loc2t (s 4 + q)
    have w3006213 := Wc (s 4) (s 4 + q) (by ring)
    have w3006214 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3006215 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3006209; omega
    clear A3006212
    have l3006216 := L0 (1) (s 4 + q) (by clear * - hs3006209; omega) (by clear * - m0 hs3006209; omega)
    have l3006217 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs3006209; omega) (by clear * - hs3006209; omega)
    have A3006218 := loc2t (s 5 + q)
    have w3006219 := Wc (s 5) (s 5 + q) (by ring)
    have w3006220 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3006221 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs3005945 hs3006209; omega
    clear A3006218
    have l3006222 := L0 (1) (s 5 + q) (by clear * - hs3006221; omega) (by clear * - hs3006221; omega)
    have l3006223 := L0 (1) (s 5 + q - 1) (by clear * - hs3006221; omega) (by clear * - hs3006221; omega)
    have A3006224 := loc2t (s 6 + q)
    have w3006225 := Wc (s 6) (s 6 + q) (by ring)
    have w3006226 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3006227 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs3005945 hs3006209; omega
    clear A3006224
    have l3006228 := L0 (1) (s 6 + q) (by clear * - hs3006227; omega) (by clear * - hs3006227; omega)
    have l3006229 := L0 (1) (s 6 + q - 1) (by clear * - hs3006227; omega) (by clear * - hs3006227; omega)
    have A3006230 := loc2u (s 4 - q)
    have w3006231 := Wc (s 4 - q) (s 4) (by ring)
    have w3006232 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs3006233 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006230 (by clear * - m2 m3 hs3005931; omega) (by clear * - hA m4 m5 m6 m7 m8 hs3005931 hs3006166 hs3006209; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w3006208 l3006211 w3006232 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w3006208 l3006211 w3006232 hR; omega); (next => clear * - hR; omega)
    clear A3006230
    have l3006234 := L1 (0) (s 4 - q) (by clear * - hs3006233; omega) (by clear * - hs3006233; omega)
    have l3006235 := L1 (0) (s 4 - q - 1) (by clear * - hs3006233; omega) (by clear * - hs3006233; omega)
    have A3006236 := loc2t (s 2 + q)
    have w3006237 := Wc (s 2) (s 2 + q) (by ring)
    have w3006238 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3006239 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_17_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006236 (by clear * - hA hs3005931 hs3005945 hs3006209 hs3006233; omega) (by clear * - m2 m3 hs3006209; omega); rcases hR with hR | hR | hR | hR; (next => clear * - j1 j7 p1 p2 g1 g7 w3006179 l3006204 w3006238 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p9 g1 g9 w3005929 l3005932 w3005943 l3006160 w3006237 hR; omega); (next => clear * - j1 j9 p1 p9 g1 g9 w3005929 l3005932 w3005943 l3006160 w3006237 hR; omega)
    clear A3006236
    have l3006240 := L8 (0) (s 2 + q) (by clear * - hs3006239; omega) (by clear * - hs3006239; omega)
    have l3006241 := L8 (0) (s 2 + q - 1) (by clear * - hs3006239; omega) (by clear * - hs3006239; omega)
    have A3006242 := loc2u (s 5 - q)
    have w3006243 := Wc (s 5 - q) (s 5) (by ring)
    have w3006244 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006242 (by clear * - m4 hs3006233; omega) (by clear * - m5 m6 m7 hs3006239; omega); clear * - j1 j5 p1 p5 g1 g5 w3006207 l3006210 w3006243 hR; omega)
  ·
    have l3006245 := L5 (-1) (s 0 - q) (by clear * - hs3006209; omega) (by clear * - m5 hs3006209; omega)
    have l3006246 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs3006209; omega) (by clear * - hs3006209; omega)
    have A3006247 := loc2t (s 3 + q)
    have w3006248 := Wc (s 3) (s 3 + q) (by ring)
    have w3006249 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3006250 : s 3 + q = (s 9 + 0 * K) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006247 (by clear * - hA m2 m5 m6 m7 m8 hs3005931 hs3006166 hs3006209; omega) (by clear * - m3 m4 hs3006209; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w3006248 hR; omega); (next => clear * - j1 j4 j9 p1 p4 p7 p9 p0 g1 g4 g9 w3005943 l3006160 w3006179 l3006204 w3006208 l3006246 w3006248 hR; omega); (next => clear * - j1 j4 j9 p1 p4 p7 p9 p0 g1 g4 g9 w3005943 l3006160 w3006179 l3006204 w3006208 l3006246 w3006248 hR; omega); (next => clear * - j4 j5 j7 p4 p5 g4 g5 g7 w3006179 l3006204 w3006207 l3006245 w3006248 hR; omega); (next => clear * - j4 j5 j7 p4 p5 g4 g5 g7 w3006179 l3006204 w3006207 l3006245 w3006248 hR; omega); (next => clear * - j4 j9 p4 p9 p0 g4 g9 w3006208 l3006246 w3006248 hR; omega); (next => clear * - j4 j9 p4 p9 p0 g4 g9 w3006208 l3006246 w3006248 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p3 p9 g1 g9 w3005929 l3005932 w3005943 l3006160 w3006249 hR; omega)
    clear A3006247
    have l3006251 := L9 (0) (s 3 + q) (by clear * - hs3006250; omega) (by clear * - m3 m4 hs3006209; omega)
    have l3006252 := L8 (0) (s 3 + q - 1) (by clear * - m8 hs3006250; omega) (by clear * - hs3006250; omega)
    have A3006253 := loc2t (s 4 + q)
    have w3006254 := Wc (s 4) (s 4 + q) (by ring)
    have w3006255 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3006256 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m3 m4 hs3006209 hs3006250; omega
    clear A3006253
    have l3006257 := L9 (0) (s 4 + q) (by clear * - hs3006256; omega) (by clear * - hs3006256; omega)
    have l3006258 := L9 (0) (s 4 + q - 1) (by clear * - hs3006256; omega) (by clear * - hs3006256; omega)
    have A3006259 := loc2t (s 5 + q)
    have w3006260 := Wc (s 5) (s 5 + q) (by ring)
    have w3006261 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3006262 : s 5 + q = (s 0 + 1 * K) := by clear * - hs3006209; omega
    clear A3006259
    have l3006263 := L0 (1) (s 5 + q) (by clear * - hs3006262; omega) (by clear * - m5 m6 m7 hs3005945; omega)
    have l3006264 := L9 (0) (s 5 + q - 1) (by clear * - m4 hs3006256; omega) (by clear * - hs3006209; omega)
    have A3006265 := loc2t (s 6 + q)
    have w3006266 := Wc (s 6) (s 6 + q) (by ring)
    have w3006267 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3006268 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 m7 hs3005945 hs3006209; omega
    clear A3006265
    have l3006269 := L0 (1) (s 6 + q) (by clear * - hs3006268; omega) (by clear * - hs3006268; omega)
    have l3006270 := L0 (1) (s 6 + q - 1) (by clear * - hs3006268; omega) (by clear * - hs3006268; omega)
    have A3006271 := loc2u (s 3 - q)
    have w3006272 := Wc (s 3 - q) (s 3) (by ring)
    have w3006273 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006271 (by clear * - m2 hs3005931; omega) (by clear * - hA m3 m4 m5 m6 m7 m8 hs3005931 hs3006166 hs3006209; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 g1 g3 w3005943 l3006160 w3006249 l3006252 w3006272 hR; omega); (next => clear * - j4 j9 p4 p9 p0 g4 g9 w3005943 l3006160 w3006208 l3006246 w3006272 hR; omega); (next => clear * - j4 j9 p4 p9 p0 g4 g9 w3005943 l3006160 w3006208 l3006246 w3006272 hR; omega))

theorem sub3006176 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3005931 : s 0 + q = (s 2 + 0 * K))
    (hs3005938 : s 2 - q = (s 0 + 0 * K))
    (hs3005945 : s 8 + q = (s 1 + 1 * K))
    (hs3006166 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    (hs3006173 : s 1 - q = (s 8 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3005929 := Wc (s 0) (s 0 + q) (by ring)
  have w3005930 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3005932 := L2 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m2 hs3005931; omega)
  have l3005933 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005936 := Wc (s 2 - q) (s 2) (by ring)
  have w3005937 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3005939 := L0 (0) (s 2 - q) (by clear * - hs3005931; omega) (by clear * - m0 hs3005931; omega)
  have l3005940 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005943 := Wc (s 8) (s 8 + q) (by ring)
  have w3005944 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3006160 := L1 (1) (s 8 + q) (by clear * - hs3005945; omega) (by clear * - m1 hs3005945; omega)
  have l3006161 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs3005945; omega) (by clear * - hs3005945; omega)
  have w3006164 := Wc (s 9) (s 9 + q) (by ring)
  have w3006165 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3006167 := L1 (1) (s 9 + q) (by clear * - hs3006166; omega) (by clear * - hs3006166; omega)
  have l3006168 := L1 (1) (s 9 + q - 1) (by clear * - hs3006166; omega) (by clear * - hs3006166; omega)
  have w3006171 := Wc (s 1 - q) (s 1) (by ring)
  have w3006172 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l3006174 := L8 (-1) (s 1 - q) (by clear * - hs3006173; omega) (by clear * - hs3006166; omega)
  have l3006175 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs3006173; omega) (by clear * - hs3005945; omega)
  have A3006177 := loc2t (s 7 + q)
  have w3006178 := Wc (s 7) (s 7 + q) (by ring)
  have w3006179 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3006180 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) ∨ s 7 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006177 (by clear * - hq1 hq2; omega) (by clear * - m7 hs3005945; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w3006178 hR; omega); (next => clear * - j8 p8 g8 w3006178 hR; omega); (next => clear * - j1 j9 p1 p8 p9 g1 g9 w3005943 w3005944 l3006160 l3006161 w3006178 hR; omega); (next => clear * - j1 j9 p1 p8 p9 g1 g9 w3005943 w3005944 l3006160 l3006161 w3006178 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3006177
  rcases hs3006180 with hs3006180 | hs3006180 | hs3006180
  ·
    have l3006181 := L7 (0) (s 7 + q) (by clear * - hs3006180; omega) (by clear * - hs3006180; omega)
    have l3006182 := L7 (0) (s 7 + q - 1) (by clear * - hs3006180; omega) (by clear * - hs3006180; omega)
    have A3006183 := loc2t (s 1 + q)
    have w3006184 := Wc (s 1) (s 1 + q) (by ring)
    have w3006185 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006183 (by clear * - hA hs3005945 hs3006180; omega) (by clear * - m2 m3 m4 m5 m6 hs3006166 hs3006180; omega); clear * - j8 j9 p8 p9 p0 g8 g9 w3005930 l3005933 w3006184 hR; omega)
  ·
    have l3006186 := L0 (1) (s 7 + q) (by clear * - hs3006180; omega) (by clear * - m7 hs3005945; omega)
    have l3006187 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs3006180; omega) (by clear * - hs3006180; omega)
    have A3006188 := loc2t (s 2 + q)
    have w3006189 := Wc (s 2) (s 2 + q) (by ring)
    have w3006190 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3006191 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006188 (by clear * - hA m2 m3 m4 m5 m6 hs3005931 hs3006180; omega) (by clear * - m2 m3 m4 m5 m6 hs3006180; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p2 p8 p9 p0 g8 g9 w3005930 l3005933 w3006190 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3005929 l3005932 w3006189 w3006190 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p9 g1 g9 w3005929 l3005932 w3005943 l3006160 w3006189 hR; omega); (next => clear * - j1 j9 p1 p9 g1 g9 w3005929 l3005932 w3005943 l3006160 w3006189 hR; omega)
    clear A3006188
    have l3006192 := L8 (0) (s 2 + q) (by clear * - hs3006191; omega) (by clear * - hs3006191; omega)
    have l3006193 := L8 (0) (s 2 + q - 1) (by clear * - hs3006191; omega) (by clear * - hs3006191; omega)
    have A3006194 := loc2t (s 5 + q)
    have w3006195 := Wc (s 5) (s 5 + q) (by ring)
    have w3006196 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3006197 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006194 (by clear * - m2 m3 m4 hs3006191; omega) (by clear * - m5 m6 hs3006180; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w3005929 l3005932 w3006189 l3006192 w3006195 hR; omega); (next => clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w3005929 l3005932 w3006189 l3006192 w3006195 hR; omega)
    clear A3006194
    have l3006198 := L8 (0) (s 5 + q) (by clear * - hs3006197; omega) (by clear * - hs3006197; omega)
    have l3006199 := L8 (0) (s 5 + q - 1) (by clear * - hs3006197; omega) (by clear * - hs3006197; omega)
    have A3006200 := loc2t (s 3 + q)
    have w3006201 := Wc (s 3) (s 3 + q) (by ring)
    have w3006202 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006200 (by clear * - m2 hs3006191; omega) (by clear * - m3 m4 hs3006197; omega); clear * - j4 j5 p4 p5 g4 g5 w3006195 l3006198 w3006201 hR; omega)
  ·
    have l3006203 := L0 (1) (s 7 + q) (by clear * - hs3006180; omega) (by clear * - hs3006180; omega)
    have l3006204 := L0 (1) (s 7 + q - 1) (by clear * - hs3006180; omega) (by clear * - hs3006180; omega)
    exact sub3006205 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3005931 hs3005938 hs3005945 hs3006166 hs3006173 hs3006180

theorem sub3006169 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3005931 : s 0 + q = (s 2 + 0 * K))
    (hs3005938 : s 2 - q = (s 0 + 0 * K))
    (hs3005945 : s 8 + q = (s 1 + 1 * K))
    (hs3006166 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3005929 := Wc (s 0) (s 0 + q) (by ring)
  have w3005930 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3005932 := L2 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m2 hs3005931; omega)
  have l3005933 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005936 := Wc (s 2 - q) (s 2) (by ring)
  have w3005937 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3005939 := L0 (0) (s 2 - q) (by clear * - hs3005931; omega) (by clear * - m0 hs3005931; omega)
  have l3005940 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005943 := Wc (s 8) (s 8 + q) (by ring)
  have w3005944 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3006160 := L1 (1) (s 8 + q) (by clear * - hs3005945; omega) (by clear * - m1 hs3005945; omega)
  have l3006161 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs3005945; omega) (by clear * - hs3005945; omega)
  have w3006164 := Wc (s 9) (s 9 + q) (by ring)
  have w3006165 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3006167 := L1 (1) (s 9 + q) (by clear * - hs3006166; omega) (by clear * - hs3006166; omega)
  have l3006168 := L1 (1) (s 9 + q - 1) (by clear * - hs3006166; omega) (by clear * - hs3006166; omega)
  have A3006170 := loc2u (s 1 - q)
  have w3006171 := Wc (s 1 - q) (s 1) (by ring)
  have w3006172 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs3006173 : s 1 - q = (s 8 - 1 * K) := by clear * - hs3005945; omega
  clear A3006170
  have l3006174 := L8 (-1) (s 1 - q) (by clear * - hs3006173; omega) (by clear * - hs3006166; omega)
  have l3006175 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs3006173; omega) (by clear * - hs3005945; omega)
  exact sub3006176 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3005931 hs3005938 hs3005945 hs3006166 hs3006173

theorem sub3006162 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3005931 : s 0 + q = (s 2 + 0 * K))
    (hs3005938 : s 2 - q = (s 0 + 0 * K))
    (hs3005945 : s 8 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3005929 := Wc (s 0) (s 0 + q) (by ring)
  have w3005930 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3005932 := L2 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m2 hs3005931; omega)
  have l3005933 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005936 := Wc (s 2 - q) (s 2) (by ring)
  have w3005937 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3005939 := L0 (0) (s 2 - q) (by clear * - hs3005931; omega) (by clear * - m0 hs3005931; omega)
  have l3005940 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005943 := Wc (s 8) (s 8 + q) (by ring)
  have w3005944 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3006160 := L1 (1) (s 8 + q) (by clear * - hs3005945; omega) (by clear * - m1 hs3005945; omega)
  have l3006161 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs3005945; omega) (by clear * - hs3005945; omega)
  have A3006163 := loc2t (s 9 + q)
  have w3006164 := Wc (s 9) (s 9 + q) (by ring)
  have w3006165 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs3006166 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by clear * - m8 m9 hlast hs3005931 hs3005945; omega
  clear A3006163
  have l3006167 := L1 (1) (s 9 + q) (by clear * - hs3006166; omega) (by clear * - hs3006166; omega)
  have l3006168 := L1 (1) (s 9 + q - 1) (by clear * - hs3006166; omega) (by clear * - hs3006166; omega)
  exact sub3006169 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3005931 hs3005938 hs3005945 hs3006166

theorem sub3005941 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3005931 : s 0 + q = (s 2 + 0 * K))
    (hs3005938 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3005929 := Wc (s 0) (s 0 + q) (by ring)
  have w3005930 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3005932 := L2 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m2 hs3005931; omega)
  have l3005933 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005931; omega) (by clear * - hs3005931; omega)
  have w3005936 := Wc (s 2 - q) (s 2) (by ring)
  have w3005937 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3005939 := L0 (0) (s 2 - q) (by clear * - hs3005931; omega) (by clear * - m0 hs3005931; omega)
  have l3005940 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3005931; omega) (by clear * - hs3005931; omega)
  have A3005942 := loc2t (s 8 + q)
  have w3005943 := Wc (s 8) (s 8 + q) (by ring)
  have w3005944 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs3005945 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005942 (by clear * - hq1 hq2; omega) (by clear * - m8 m9 hlast hs3005931; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w3005944 hR; omega); (next => clear * - j8 g8 w3005944 hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3005944 hR; omega); (next => clear * - j1 j8 p1 p0 g1 g8 w3005930 l3005933 w3005943 w3005944 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3005930 l3005933 w3005944 hR; omega)
  clear A3005942
  rcases hs3005945 with hs3005945 | hs3005945
  ·
    have l3005946 := L0 (1) (s 8 + q) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
    have l3005947 := L0 (1) (s 8 + q - 1) (by clear * - hs3005945; omega) (by clear * - hs3005945; omega)
    exact sub3005948 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3005931 hs3005938 hs3005945
  ·
    have l3006160 := L1 (1) (s 8 + q) (by clear * - hs3005945; omega) (by clear * - m1 hs3005945; omega)
    have l3006161 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs3005945; omega) (by clear * - hs3005945; omega)
    exact sub3006162 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3005931 hs3005938 hs3005945

theorem sub3005934 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3005931 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3005929 := Wc (s 0) (s 0 + q) (by ring)
  have w3005930 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3005932 := L2 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m2 hs3005931; omega)
  have l3005933 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005931; omega) (by clear * - hs3005931; omega)
  have A3005935 := loc2u (s 2 - q)
  have w3005936 := Wc (s 2 - q) (s 2) (by ring)
  have w3005937 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs3005938 : s 2 - q = (s 0 + 0 * K) := by clear * - hs3005931; omega
  clear A3005935
  have l3005939 := L0 (0) (s 2 - q) (by clear * - hs3005931; omega) (by clear * - m0 hs3005931; omega)
  have l3005940 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3005931; omega) (by clear * - hs3005931; omega)
  exact sub3005941 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3005931 hs3005938

theorem sub3005927 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3005928 := loc2t (s 0 + q)
  have w3005929 := Wc (s 0) (s 0 + q) (by ring)
  have w3005930 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3005931 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3005928 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g8 g9 w3005930 hR; omega); (next => clear * - j1 p1 g1 w3005929 hR; omega); (next => clear * - j1 p1 g1 w3005929 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 g9 w3005929 w3005930 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3005929 w3005930 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3005929 w3005930 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k5 k7 p5 p6 p7 p8 p9 p0 g6 g8 g9 w3005929 w3005930 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 j9 k7 p6 p7 p8 p9 p0 g6 g8 g9 w3005929 w3005930 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3005929 w3005930 hR; omega); (next => clear * - j0 j7 j8 j9 k7 p7 p8 p9 p0 g8 g9 w3005929 w3005930 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3005930 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3005929 w3005930 hR; omega); (next => clear * - j9 p9 p0 g9 w3005930 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g8 g9 w3005929 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g8 g9 w3005929 hR; omega)
  clear A3005928
  rcases hs3005931 with hs3005931 | hs3005931 | hs3005931 | hs3005931
  ·
    have l3005932 := L2 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m2 hs3005931; omega)
    have l3005933 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3005931; omega) (by clear * - hs3005931; omega)
    exact sub3005934 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3005931
  ·
    have l3006274 := L4 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m4 hs3005931; omega)
    have l3006275 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3005931; omega) (by clear * - hs3005931; omega)
    have A3006276 := loc2u (s 0 - q)
    have w3006277 := Wc (s 0 - q) (s 0) (by ring)
    have w3006278 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3006279 : s 0 - q = (s 7 - 1 * K) := by have hR := rU_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006276 (by clear * - hq1 hs3005931; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k5 k7 p5 p6 p7 p8 p9 p0 g6 g8 g9 w3005929 l3006274 w3006278 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k7 p6 p7 p8 p9 p0 g6 g8 g9 w3005929 l3006274 w3006277 w3006278 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3005929 l3006274 w3006278 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3005929 l3006274 w3006278 hR; omega); (next => clear * - j0 j7 j8 j9 k7 p7 p8 p9 p0 g8 g9 w3006277 w3006278 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3006278 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3006277 w3006278 hR; omega); (next => clear * - j9 p9 p0 g9 w3006278 hR; omega); (next => clear * - j9 p9 p0 g9 w3006278 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g8 g9 w3006277 hR; omega)
    clear A3006276
    have l3006280 := L7 (-1) (s 0 - q) (by clear * - hs3006279; omega) (by clear * - m7 hs3006279; omega)
    have l3006281 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3006279; omega) (by clear * - hs3006279; omega)
    have A3006282 := loc2t (s 4 + q)
    have w3006283 := Wc (s 4) (s 4 + q) (by ring)
    have w3006284 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3006285 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006282 (by clear * - hA m0 m1 m2 m3 hs3005931 hs3006279; omega) (by clear * - m4 m5 m6 hs3006279; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3005930 l3006275 w3006284 hR; omega); (next => clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p4 p8 g1 g3 g8 w3005929 w3005930 l3006274 l3006275 w3006283 w3006284 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3005929 l3006274 w3006277 l3006280 w3006283 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3005929 l3006274 w3006277 l3006280 w3006283 hR; omega)
    clear A3006282
    have l3006286 := L8 (0) (s 4 + q) (by clear * - hs3006285; omega) (by clear * - hs3006285; omega)
    have l3006287 := L8 (0) (s 4 + q - 1) (by clear * - hs3006285; omega) (by clear * - hs3006285; omega)
    have A3006288 := loc2t (s 5 + q)
    have w3006289 := Wc (s 5) (s 5 + q) (by ring)
    have w3006290 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006288 (by clear * - m4 hs3006285; omega) (by clear * - m5 m6 hs3006279; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 w3005929 w3005930 l3006274 l3006275 w3006284 l3006287 w3006289 hR; omega); (next => clear * - j0 j5 p5 p0 g0 g5 w3005929 l3006274 w3006289 hR; omega); (next => clear * - j0 j5 p5 p0 g0 g5 w3005929 l3006274 w3006289 hR; omega))
  ·
    have l3006291 := L5 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m5 hs3005931; omega)
    have l3006292 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3005931; omega) (by clear * - hs3005931; omega)
    have A3006293 := loc2u (s 0 - q)
    have w3006294 := Wc (s 0 - q) (s 0) (by ring)
    have w3006295 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3006296 : s 0 - q = (s 7 - 1 * K) := by have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006293 (by clear * - hq1 hs3005931; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j6 j7 j8 j9 k7 p6 p7 p8 p9 p0 g6 g8 g9 w3005929 l3006291 w3006295 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3006294 w3006295 hR; omega); (next => clear * - j0 j7 j8 j9 k7 p7 p8 p9 p0 g8 g9 w3006294 w3006295 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3006295 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3006294 w3006295 hR; omega); (next => clear * - j9 p9 p0 g9 w3006295 hR; omega); (next => clear * - j9 p9 p0 g9 w3006295 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k7 p6 p7 p8 p9 p0 g6 g8 g9 w3005929 l3006291 w3006294 hR; omega)
    clear A3006293
    have l3006297 := L7 (-1) (s 0 - q) (by clear * - hs3006296; omega) (by clear * - m7 hs3006296; omega)
    have l3006298 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3006296; omega) (by clear * - hs3006296; omega)
    have A3006299 := loc2t (s 5 + q)
    have w3006300 := Wc (s 5) (s 5 + q) (by ring)
    have w3006301 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3006302 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006299 (by clear * - hA m0 m1 m2 m3 m4 hs3005931 hs3006296; omega) (by clear * - m5 m6 hs3006296; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p5 p8 p9 p0 g8 g9 w3005930 l3006292 w3006301 hR; omega); (next => clear * - j5 j8 p8 g5 g8 w3006300 w3006301 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j9 p9 g5 g9 w3006300 w3006301 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3005929 l3006291 w3006294 l3006297 w3006300 hR; omega)
    clear A3006299
    have l3006303 := L8 (0) (s 5 + q) (by clear * - hs3006302; omega) (by clear * - hs3006302; omega)
    have l3006304 := L8 (0) (s 5 + q - 1) (by clear * - hs3006302; omega) (by clear * - hs3006302; omega)
    have A3006305 := loc2t (s 4 + q)
    have w3006306 := Wc (s 4) (s 4 + q) (by ring)
    have w3006307 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3006308 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006305 (by clear * - m0 m1 m2 m3 hs3005931; omega) (by clear * - m4 hs3006302; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p5 g4 g5 w3006307 hR; omega); (next => clear * - j4 j5 p5 g4 g5 w3006307 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w3006300 l3006303 w3006306 hR; omega); (next => clear * - j4 j5 j8 p5 p8 g4 g5 g8 w3006300 l3006303 w3006307 hR; omega); (next => clear * - j4 j5 j8 p5 p8 g4 g5 g8 w3006300 l3006303 w3006307 hR; omega); (next => clear * - j4 j5 p5 g4 g5 w3006300 l3006303 w3006307 hR; omega)
    clear A3006305
    have l3006309 := L6 (0) (s 4 + q) (by clear * - hs3006308; omega) (by clear * - hs3006308; omega)
    have l3006310 := L6 (0) (s 4 + q - 1) (by clear * - hs3006308; omega) (by clear * - hs3006308; omega)
    have A3006311 := loc2t (s 7 + q)
    have w3006312 := Wc (s 7) (s 7 + q) (by ring)
    have w3006313 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3006314 : s 7 + q = (s 0 + 1 * K) := by clear * - hs3006296; omega
    clear A3006311
    have l3006315 := L0 (1) (s 7 + q) (by clear * - hs3006296; omega) (by clear * - m0 hs3006296; omega)
    have l3006316 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs3006314; omega) (by clear * - hs3006296; omega)
    have A3006317 := loc2t (s 9 + q)
    have w3006318 := Wc (s 9) (s 9 + q) (by ring)
    have w3006319 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs3006320 : ((s 4 + 1 * K) < s 9 + q ∧ s 9 + q < (s 5 + 1 * K)) := by clear * - hA m9 hlast hs3005931 hs3006296 hs3006302 hs3006308; omega
    clear A3006317
    have l3006321 := L4 (1) (s 9 + q) (by clear * - hs3006320; omega) (by clear * - hs3006320; omega)
    have l3006322 := L4 (1) (s 9 + q - 1) (by clear * - hs3006320; omega) (by clear * - hs3006320; omega)
    have A3006323 := loc2u (s 2 - q)
    have w3006324 := Wc (s 2 - q) (s 2) (by ring)
    have w3006325 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs3006326 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by have hR := rU_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006323 (by clear * - m0 m1 hs3006314; omega) (by clear * - m2 m3 hs3006320; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3005929 l3006291 w3006300 l3006303 w3006325 hR; omega); (next => clear * - j2 j8 p8 g2 g8 w3006324 w3006325 hR; omega); (next => clear * - hR; omega)
    clear A3006323
    have l3006327 := L8 (-1) (s 2 - q) (by clear * - hs3006326; omega) (by clear * - hs3006326; omega)
    have l3006328 := L8 (-1) (s 2 - q - 1) (by clear * - hs3006326; omega) (by clear * - hs3006326; omega)
    have A3006329 := loc2t (s 2 + q)
    have w3006330 := Wc (s 2) (s 2 + q) (by ring)
    have w3006331 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3006332 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006329 (by clear * - m0 m1 hs3005931; omega) (by clear * - m2 m3 hs3006308; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p5 g2 g4 g5 w3006300 l3006303 w3006307 l3006310 w3006325 l3006328 w3006330 hR; omega); (next => clear * - j2 j4 j5 p5 g2 g4 g5 w3006300 l3006303 w3006307 l3006310 w3006325 l3006328 w3006330 hR; omega)
    clear A3006329
    have l3006333 := L5 (0) (s 2 + q) (by clear * - hs3006332; omega) (by clear * - hs3006332; omega)
    have l3006334 := L5 (0) (s 2 + q - 1) (by clear * - hs3006332; omega) (by clear * - hs3006332; omega)
    have A3006335 := loc2t (s 1 + q)
    have w3006336 := Wc (s 1) (s 1 + q) (by ring)
    have w3006337 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3006338 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs3005931 hs3006332; omega
    clear A3006335
    have l3006339 := L5 (0) (s 1 + q) (by clear * - hs3006338; omega) (by clear * - hs3006338; omega)
    have l3006340 := L5 (0) (s 1 + q - 1) (by clear * - hs3006338; omega) (by clear * - hs3006338; omega)
    have A3006341 := loc2t (s 3 + q)
    have w3006342 := Wc (s 3) (s 3 + q) (by ring)
    have w3006343 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3006344 : s 3 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006341 (by clear * - m1 m2 hs3006338; omega) (by clear * - m3 hs3006308; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w3006342 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p3 p5 g2 g4 g5 w3006300 l3006303 w3006307 l3006310 w3006325 l3006328 w3006343 hR; omega)
    clear A3006341
    have l3006345 := L6 (0) (s 3 + q) (by clear * - hs3006344; omega) (by clear * - m3 hs3006308; omega)
    have l3006346 := L5 (0) (s 3 + q - 1) (by clear * - m1 m2 hs3006338; omega) (by clear * - hs3006344; omega)
    have A3006347 := loc2u (s 3 - q)
    have w3006348 := Wc (s 3 - q) (s 3) (by ring)
    have w3006349 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (have hR := rU_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006347 (by clear * - m2 hs3006326; omega) (by clear * - m3 hs3006320; omega); clear * - j4 j5 p4 p5 g4 g5 w3006300 l3006303 w3006348 hR; omega)
  ·
    have l3006350 := L7 (0) (s 0 + q) (by clear * - hs3005931; omega) (by clear * - m7 hs3005931; omega)
    have l3006351 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3005931; omega) (by clear * - hs3005931; omega)
    have A3006352 := loc2t (s 7 + q)
    have w3006353 := Wc (s 7) (s 7 + q) (by ring)
    have w3006354 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006352 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3005931; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p7 p8 p9 p0 g8 g9 w3005930 l3006351 w3006354 hR; omega); (next => clear * - j8 p8 g8 w3006353 hR; omega); (next => clear * - j8 p8 g8 w3006353 hR; omega); (next => clear * - j7 j9 p9 g7 g9 w3006353 w3006354 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3006353 hR; omega))
theorem sub3008 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    (hs2943 : s 7 + q = (s 3 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2941 := Wc (s 7) (s 7 + q) (by ring)
  have w2942 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l3006 := L3 (1) (s 7 + q) (by clear * - hs2943; omega) (by clear * - m3 hs2943; omega)
  have l3007 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs2943; omega) (by clear * - hs2943; omega)
  have A3009 := loc2u (s 3 - q)
  have w3010 := Wc (s 3 - q) (s 3) (by ring)
  have w3011 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs3012 : s 3 - q = (s 7 - 1 * K) := by clear * - hs2943; omega
  clear A3009
  have l3013 := L7 (-1) (s 3 - q) (by clear * - hs2943; omega) (by clear * - m7 hs2943; omega)
  have l3014 := L6 (-1) (s 3 - q - 1) (by clear * - m6 hs3012; omega) (by clear * - hs2943; omega)
  have A3015 := loc2t (s 0 + q)
  have w3016 := Wc (s 0) (s 0 + q) (by ring)
  have w3017 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3018 : s 0 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3015 (by clear * - m7 m8 m9 hlast hs2943; omega) (by clear * - hq1 m0 m1 m2 hs2943; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3016 w3017 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w2941 l3006 w3017 hR; omega); (next => clear * - j0 j4 j8 j9 k4 p4 p8 p9 p0 g8 g9 w2941 l3006 w3016 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3016 w3017 hR; omega); (next => clear * - j0 j4 j5 j6 j8 j9 k4 k5 p4 p5 p6 p8 p9 p0 g6 g8 g9 w2941 l3006 w3016 w3017 hR; omega)
  clear A3015
  rcases hs3018 with hs3018 | hs3018
  ·
    have l3019 := L5 (0) (s 0 + q) (by clear * - hs3018; omega) (by clear * - m5 hs3018; omega)
    have l3020 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3018; omega) (by clear * - hs3018; omega)
    have A3021 := loc2t (s 2 + q)
    have w3022 := Wc (s 2) (s 2 + q) (by ring)
    have w3023 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3024 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3021 (by clear * - m0 m1 hs3018; omega) (by clear * - hq1 m2 hs2943; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j6 p6 p7 g2 g6 w2942 l3007 w3023 hR; omega); (next => clear * - j2 j6 p6 p7 g2 g6 w2942 l3007 w3023 hR; omega); (next => clear * - hR; omega)
    clear A3021
    have l3025 := L6 (0) (s 2 + q) (by clear * - hs3024; omega) (by clear * - hs3024; omega)
    have l3026 := L6 (0) (s 2 + q - 1) (by clear * - hs3024; omega) (by clear * - hs3024; omega)
    have A3027 := loc2t (s 3 + q)
    have w3028 := Wc (s 3) (s 3 + q) (by ring)
    have w3029 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3030 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m2 hs2943 hs3024; omega
    clear A3027
    have l3031 := L6 (0) (s 3 + q) (by clear * - hs3030; omega) (by clear * - hs3030; omega)
    have l3032 := L6 (0) (s 3 + q - 1) (by clear * - hs3030; omega) (by clear * - hs3030; omega)
    have A3033 := loc2t (s 1 + q)
    have w3034 := Wc (s 1) (s 1 + q) (by ring)
    have w3035 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3036 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3033 (by clear * - m0 hs3018; omega) (by clear * - hq1 m1 m2 hs2943; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j4 j5 p2 p4 p5 p7 g2 g4 g5 w2942 l3007 w3028 l3031 w3034 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2941 l3006 w3028 l3031 w3035 hR; omega)
    clear A3033
    have l3037 := L6 (0) (s 1 + q) (by clear * - hs3036; omega) (by clear * - hq1 m1 m2 hs2943; omega)
    have l3038 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs3018; omega) (by clear * - hs3036; omega)
    have A3039 := loc2t (s 6 + q)
    have w3040 := Wc (s 6) (s 6 + q) (by ring)
    have w3041 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3042 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3039 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3036; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3028 l3031 w3041 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3028 l3031 w3041 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2941 l3006 w3041 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2941 l3006 w3041 hR; omega); (next => clear * - j0 j4 j5 j7 j8 j9 k8 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g9 w3016 l3019 w3028 l3031 w3041 hR; omega); (next => clear * - j0 j4 j5 j7 j8 j9 k8 p4 p5 p6 p7 p8 p9 p0 g4 g5 g7 g9 w3016 l3019 w3028 l3031 w3041 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p4 p5 p6 p0 g0 g4 g5 w3028 l3031 w3040 w3041 hR; omega); (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w2941 l3006 w3028 l3031 w3040 hR; omega)
    clear A3039
    have l3043 := L9 (0) (s 6 + q) (by clear * - hs3042; omega) (by clear * - hs3042; omega)
    have l3044 := L9 (0) (s 6 + q - 1) (by clear * - hs3042; omega) (by clear * - hs3042; omega)
    have A3045 := loc2u (s 0 - q)
    have w3046 := Wc (s 0 - q) (s 0) (by ring)
    have w3047 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3045 (by clear * - hs3042; omega) (by clear * - m0 m1 m2 hs3012; omega); clear * - j0 j4 j5 p4 p5 p6 p0 g0 g4 g5 w3028 l3031 w3041 l3044 w3046 hR; omega)
  ·
    have l3048 := L5 (0) (s 0 + q) (by clear * - hs3018; omega) (by clear * - hs3018; omega)
    have l3049 := L5 (0) (s 0 + q - 1) (by clear * - hs3018; omega) (by clear * - hs3018; omega)
    have A3050 := loc2t (s 1 + q)
    have w3051 := Wc (s 1) (s 1 + q) (by ring)
    have w3052 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3053 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3050 (by clear * - m0 hs3018; omega) (by clear * - hq1 m1 m2 hs2943; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j6 p2 p6 p7 g2 g6 w2942 l3007 w3051 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 p1 p6 g0 g6 w3017 l3049 w3052 hR; omega)
    clear A3050
    have l3054 := L6 (0) (s 1 + q) (by clear * - hs3053; omega) (by clear * - hq1 m1 m2 hs2943; omega)
    have l3055 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs3018; omega) (by clear * - hs3053; omega)
    have A3056 := loc2t (s 2 + q)
    have w3057 := Wc (s 2) (s 2 + q) (by ring)
    have w3058 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3059 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 hs2943 hs3053; omega
    clear A3056
    have l3060 := L6 (0) (s 2 + q) (by clear * - hs3059; omega) (by clear * - hs3059; omega)
    have l3061 := L6 (0) (s 2 + q - 1) (by clear * - hs3059; omega) (by clear * - hs3059; omega)
    have A3062 := loc2t (s 3 + q)
    have w3063 := Wc (s 3) (s 3 + q) (by ring)
    have w3064 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3065 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 hs2943 hs3053; omega
    clear A3062
    have l3066 := L6 (0) (s 3 + q) (by clear * - hs3065; omega) (by clear * - hs3065; omega)
    have l3067 := L6 (0) (s 3 + q - 1) (by clear * - hs3065; omega) (by clear * - hs3065; omega)
    have A3068 := loc2t (s 6 + q)
    have w3069 := Wc (s 6) (s 6 + q) (by ring)
    have w3070 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3071 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3068 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3053; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3063 l3066 w3070 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3063 l3066 w3070 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2941 l3006 w3070 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2941 l3006 w3070 hR; omega); (next => clear * - j0 j4 j5 j7 j8 k8 p4 p5 p6 p7 p8 g4 g5 g7 w3016 w3017 l3048 l3049 w3063 l3066 w3070 hR; omega); (next => clear * - j0 j4 j5 j7 j8 k8 p4 p5 p6 p7 p8 g4 g5 g7 w3016 w3017 l3048 l3049 w3063 l3066 w3070 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p4 p5 g0 g4 g5 w3017 l3049 w3063 l3066 w3069 hR; omega); (next => clear * - j0 j4 j5 p4 p5 g0 g4 g5 w3017 l3049 w3063 l3066 w3069 hR; omega)
    clear A3068
    have l3072 := L9 (0) (s 6 + q) (by clear * - hs3071; omega) (by clear * - hs3071; omega)
    have l3073 := L9 (0) (s 6 + q - 1) (by clear * - hs3071; omega) (by clear * - hs3071; omega)
    have A3074 := loc2u (s 0 - q)
    have w3075 := Wc (s 0 - q) (s 0) (by ring)
    have w3076 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3074 (by clear * - hs3071; omega) (by clear * - m0 m1 m2 hs2943; omega); clear * - j0 j4 j5 p4 p5 g0 g4 g5 w3017 l3049 w3063 l3066 w3075 hR; omega)

theorem sub3086 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    (hs2943 : ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)))
    (hs3083 : ((s 3 + 0 * K) < s 7 - q ∧ s 7 - q < (s 4 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2941 := Wc (s 7) (s 7 + q) (by ring)
  have w2942 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l3077 := L3 (1) (s 7 + q) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
  have l3078 := L3 (1) (s 7 + q - 1) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
  have w3081 := Wc (s 7 - q) (s 7) (by ring)
  have w3082 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l3084 := L3 (0) (s 7 - q) (by clear * - hs3083; omega) (by clear * - hs3083; omega)
  have l3085 := L3 (0) (s 7 - q - 1) (by clear * - hs3083; omega) (by clear * - hs3083; omega)
  have A3087 := loc2t (s 0 + q)
  have w3088 := Wc (s 0) (s 0 + q) (by ring)
  have w3089 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3090 : s 0 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3087 (by clear * - m7 m8 m9 hlast hs2943; omega) (by clear * - hq1 m0 m1 m2 hs2943; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3088 w3089 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w2941 l3077 w3089 hR; omega); (next => clear * - j0 j4 j8 j9 k4 p4 p8 p9 p0 g8 g9 w2941 l3077 w3088 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p4 p5 p7 g0 g4 g5 w2942 l3078 w3088 w3089 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w2941 w2942 l3077 l3078 w3088 hR; omega)
  clear A3087
  rcases hs3090 with hs3090 | hs3090
  ·
    have l3091 := L5 (0) (s 0 + q) (by clear * - hs3090; omega) (by clear * - m5 hs3090; omega)
    have l3092 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3090; omega) (by clear * - hs3090; omega)
    have A3093 := loc2u (s 0 - q)
    have w3094 := Wc (s 0 - q) (s 0) (by ring)
    have w3095 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3096 : ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) := by have hR := rU_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3093 (by clear * - hq1 hs3090; omega) (by clear * - m0 m1 m2 hs2943; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p4 p5 p7 g0 g4 g5 w2942 l3078 w3094 w3095 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w2941 w2942 l3077 l3078 w3094 hR; omega)
    clear A3093
    have l3097 := L5 (-1) (s 0 - q) (by clear * - hs3096; omega) (by clear * - hs3096; omega)
    have l3098 := L5 (-1) (s 0 - q - 1) (by clear * - hs3096; omega) (by clear * - hs3096; omega)
    have A3099 := loc2u (s 5 - q)
    have w3100 := Wc (s 5 - q) (s 5) (by ring)
    have w3101 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs3102 : s 5 - q = (s 0 + 0 * K) := by clear * - hs3090; omega
    clear A3099
    have l3103 := L0 (0) (s 5 - q) (by clear * - hs3090; omega) (by clear * - m0 hs3090; omega)
    have l3104 := L9 (-1) (s 5 - q - 1) (by clear * - m9 hlast hs3090; omega) (by clear * - hs3090; omega)
    have A3105 := loc2t (s 1 + q)
    have w3106 := Wc (s 1) (s 1 + q) (by ring)
    have w3107 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3108 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3105 (by clear * - m0 hs3090; omega) (by clear * - hq1 m1 m2 hs2943; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p1 p4 p5 p7 g0 g4 g5 w2942 l3078 w3095 l3098 w3107 hR; omega)
    clear A3105
    rcases hs3108 with hs3108 | hs3108
    ·
      have l3109 := L5 (0) (s 1 + q) (by clear * - hs3108; omega) (by clear * - hs3108; omega)
      have l3110 := L5 (0) (s 1 + q - 1) (by clear * - hs3108; omega) (by clear * - hs3108; omega)
      have A3111 := loc2t (s 2 + q)
      have w3112 := Wc (s 2) (s 2 + q) (by ring)
      have w3113 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3114 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3111 (by clear * - m1 hs3108; omega) (by clear * - hq1 m2 hs2943; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p4 p5 p7 g2 g4 g5 w2942 l3078 w3106 l3109 w3112 hR; omega); (next => clear * - j2 j4 j5 p2 p4 p5 p7 g2 g4 g5 w2942 l3078 w3106 l3109 w3112 hR; omega)
      clear A3111
      have l3115 := L5 (0) (s 2 + q) (by clear * - hs3114; omega) (by clear * - hs3114; omega)
      have l3116 := L5 (0) (s 2 + q - 1) (by clear * - hs3114; omega) (by clear * - hs3114; omega)
      have A3117 := loc2t (s 3 + q)
      have w3118 := Wc (s 3) (s 3 + q) (by ring)
      have w3119 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3120 : s 3 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3117 (by clear * - m1 m2 hs3108; omega) (by clear * - hs3083; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w3118 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p7 g2 g4 g5 w2942 l3078 w3106 l3109 w3119 hR; omega)
      clear A3117
      have l3121 := L6 (0) (s 3 + q) (by clear * - hs3120; omega) (by clear * - hs3083; omega)
      have l3122 := L5 (0) (s 3 + q - 1) (by clear * - m1 m2 hs3108; omega) (by clear * - hs3120; omega)
      have A3123 := loc2u (s 2 - q)
      have w3124 := Wc (s 2 - q) (s 2) (by ring)
      have w3125 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs3126 : ((s 5 - 1 * K) < s 2 - q ∧ s 2 - q < (s 6 - 1 * K)) := by have hR := rU_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3123 (by clear * - m0 m1 hs3096; omega) (by clear * - m2 hs2943; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p4 p5 p7 g2 g4 g5 w2942 l3078 w3106 l3109 w3124 hR; omega); (next => clear * - j2 j4 j5 p2 p4 p5 p7 g2 g4 g5 w2942 l3078 w3106 l3109 w3124 hR; omega)
      clear A3123
      have l3127 := L5 (-1) (s 2 - q) (by clear * - hs3126; omega) (by clear * - hs3126; omega)
      have l3128 := L5 (-1) (s 2 - q - 1) (by clear * - hs3126; omega) (by clear * - hs3126; omega)
      have A3129 := loc2t (s 6 + q)
      have w3130 := Wc (s 6) (s 6 + q) (by ring)
      have w3131 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_26_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3129 (by clear * - hs3126; omega) (by clear * - hq1 hs3120; omega); clear * - j2 j4 j5 p2 p4 p5 p7 g2 g4 g5 w2942 l3078 w3106 l3109 w3130 hR; omega)
    ·
      have l3132 := L6 (0) (s 1 + q) (by clear * - hs3108; omega) (by clear * - hq1 m1 m2 hs2943; omega)
      have l3133 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs3090; omega) (by clear * - hs3108; omega)
      have A3134 := loc2t (s 2 + q)
      have w3135 := Wc (s 2) (s 2 + q) (by ring)
      have w3136 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3137 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 hs2943 hs3108; omega
      clear A3134
      have l3138 := L6 (0) (s 2 + q) (by clear * - hs3137; omega) (by clear * - hs3137; omega)
      have l3139 := L6 (0) (s 2 + q - 1) (by clear * - hs3137; omega) (by clear * - hs3137; omega)
      have A3140 := loc2t (s 3 + q)
      have w3141 := Wc (s 3) (s 3 + q) (by ring)
      have w3142 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3143 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m2 hs3083 hs3137; omega
      clear A3140
      have l3144 := L6 (0) (s 3 + q) (by clear * - hs3143; omega) (by clear * - hs3083; omega)
      have l3145 := L6 (0) (s 3 + q - 1) (by clear * - hs3143; omega) (by clear * - hs3083; omega)
      have A3146 := loc2t (s 6 + q)
      have w3147 := Wc (s 6) (s 6 + q) (by ring)
      have w3148 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3146 (by clear * - hs3096; omega) (by clear * - hq1 hs3108; omega); clear * - j0 j4 j5 p4 p5 p7 g0 g4 g5 w2942 l3078 w3095 l3098 w3147 hR; omega)
  ·
    have l3149 := L5 (0) (s 0 + q) (by clear * - hs3090; omega) (by clear * - hs3090; omega)
    have l3150 := L5 (0) (s 0 + q - 1) (by clear * - hs3090; omega) (by clear * - hs3090; omega)
    have A3151 := loc2u (s 0 - q)
    have w3152 := Wc (s 0 - q) (s 0) (by ring)
    have w3153 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3154 : ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) := by have hR := rU_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3151 (by clear * - hq1 hs3090; omega) (by clear * - m0 m1 m2 hs2943; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p4 p5 p7 g0 g4 g5 w2942 l3078 w3089 l3150 w3152 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p7 g0 g4 g5 w2942 l3078 w3089 l3150 w3152 hR; omega)
    clear A3151
    have l3155 := L5 (-1) (s 0 - q) (by clear * - hs3154; omega) (by clear * - hs3154; omega)
    have l3156 := L5 (-1) (s 0 - q - 1) (by clear * - hs3154; omega) (by clear * - hs3154; omega)
    have A3157 := loc2t (s 1 + q)
    have w3158 := Wc (s 1) (s 1 + q) (by ring)
    have w3159 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3160 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3157 (by clear * - m0 hs3090; omega) (by clear * - hq1 m1 m2 hs2943; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 p1 p4 p5 p7 g0 g4 g5 w2942 l3078 w3089 l3150 w3159 hR; omega)
    clear A3157
    rcases hs3160 with hs3160 | hs3160
    ·
      have l3161 := L5 (0) (s 1 + q) (by clear * - hs3160; omega) (by clear * - hs3160; omega)
      have l3162 := L5 (0) (s 1 + q - 1) (by clear * - hs3160; omega) (by clear * - hs3160; omega)
      have A3163 := loc2t (s 2 + q)
      have w3164 := Wc (s 2) (s 2 + q) (by ring)
      have w3165 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3166 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3163 (by clear * - m0 m1 hs3090; omega) (by clear * - hq1 m2 hs2943; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p4 p5 p7 g2 g4 g5 w2942 l3078 w3158 l3161 w3164 hR; omega); (next => clear * - j2 j4 j5 p2 p4 p5 p7 g2 g4 g5 w2942 l3078 w3158 l3161 w3164 hR; omega)
      clear A3163
      have l3167 := L5 (0) (s 2 + q) (by clear * - hs3166; omega) (by clear * - hs3166; omega)
      have l3168 := L5 (0) (s 2 + q - 1) (by clear * - hs3166; omega) (by clear * - hs3166; omega)
      have A3169 := loc2t (s 3 + q)
      have w3170 := Wc (s 3) (s 3 + q) (by ring)
      have w3171 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3172 : s 3 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3169 (by clear * - m0 m1 m2 hs3090; omega) (by clear * - hs3083; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p4 p5 g4 g5 w3170 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p3 p4 p5 p7 g2 g4 g5 w2942 l3078 w3158 l3161 w3171 hR; omega)
      clear A3169
      have l3173 := L6 (0) (s 3 + q) (by clear * - hs3172; omega) (by clear * - hs3083; omega)
      have l3174 := L5 (0) (s 3 + q - 1) (by clear * - m0 m1 m2 hs3090; omega) (by clear * - hs3172; omega)
      have A3175 := loc2u (s 2 - q)
      have w3176 := Wc (s 2 - q) (s 2) (by ring)
      have w3177 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs3178 : ((s 5 - 1 * K) < s 2 - q ∧ s 2 - q < (s 6 - 1 * K)) := by have hR := rU_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3175 (by clear * - hq1 m0 m1 hs3090; omega) (by clear * - m2 hs2943; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j4 j5 p2 p4 p5 p7 g2 g4 g5 w2942 l3078 w3158 l3161 w3176 hR; omega); (next => clear * - j2 j4 j5 p2 p4 p5 p7 g2 g4 g5 w2942 l3078 w3158 l3161 w3176 hR; omega)
      clear A3175
      have l3179 := L5 (-1) (s 2 - q) (by clear * - hs3178; omega) (by clear * - hs3178; omega)
      have l3180 := L5 (-1) (s 2 - q - 1) (by clear * - hs3178; omega) (by clear * - hs3178; omega)
      have A3181 := loc2t (s 6 + q)
      have w3182 := Wc (s 6) (s 6 + q) (by ring)
      have w3183 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_26_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3181 (by clear * - hs3178; omega) (by clear * - hq1 hs3172; omega); clear * - j2 j4 j5 p2 p4 p5 p7 g2 g4 g5 w2942 l3078 w3158 l3161 w3182 hR; omega)
    ·
      have l3184 := L6 (0) (s 1 + q) (by clear * - hs3160; omega) (by clear * - hq1 m1 m2 hs2943; omega)
      have l3185 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs3090; omega) (by clear * - hs3160; omega)
      have A3186 := loc2t (s 2 + q)
      have w3187 := Wc (s 2) (s 2 + q) (by ring)
      have w3188 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3189 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 hs2943 hs3160; omega
      clear A3186
      have l3190 := L6 (0) (s 2 + q) (by clear * - hs3189; omega) (by clear * - hs3189; omega)
      have l3191 := L6 (0) (s 2 + q - 1) (by clear * - hs3189; omega) (by clear * - hs3189; omega)
      have A3192 := loc2t (s 3 + q)
      have w3193 := Wc (s 3) (s 3 + q) (by ring)
      have w3194 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3195 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m2 hs3083 hs3189; omega
      clear A3192
      have l3196 := L6 (0) (s 3 + q) (by clear * - hs3195; omega) (by clear * - hs3083; omega)
      have l3197 := L6 (0) (s 3 + q - 1) (by clear * - hs3195; omega) (by clear * - hs3083; omega)
      have A3198 := loc2t (s 6 + q)
      have w3199 := Wc (s 6) (s 6 + q) (by ring)
      have w3200 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3198 (by clear * - hs3154; omega) (by clear * - hq1 hs3160; omega); clear * - j0 j4 j5 p4 p5 p7 g0 g4 g5 w2942 l3078 w3089 l3150 w3199 hR; omega)

theorem sub3079 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    (hs2943 : ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2941 := Wc (s 7) (s 7 + q) (by ring)
  have w2942 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l3077 := L3 (1) (s 7 + q) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
  have l3078 := L3 (1) (s 7 + q - 1) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
  have A3080 := loc2u (s 7 - q)
  have w3081 := Wc (s 7 - q) (s 7) (by ring)
  have w3082 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have hs3083 : ((s 3 + 0 * K) < s 7 - q ∧ s 7 - q < (s 4 + 0 * K)) := by have hR := rU_28_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3080 (by clear * - hq1 hs2943; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j7 p4 g4 g7 w2942 l3078 w3081 hR; omega); (next => clear * - j4 j7 p4 g4 g7 w2942 l3078 w3081 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2941 l3077 w3081 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2942 l3078 w3082 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w2942 l3078 w3082 hR; omega); (next => clear * - j7 p7 g7 w3081 hR; omega)
  clear A3080
  have l3084 := L3 (0) (s 7 - q) (by clear * - hs3083; omega) (by clear * - hs3083; omega)
  have l3085 := L3 (0) (s 7 - q - 1) (by clear * - hs3083; omega) (by clear * - hs3083; omega)
  exact sub3086 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2943 hs3083

theorem sub2939 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2940 := loc2t (s 7 + q)
  have w2941 := Wc (s 7) (s 7 + q) (by ring)
  have w2942 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs2943 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) ∨ s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) ∨ s 7 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) ∨ ((s 4 + 1 * K) < s 7 + q ∧ s 7 + q < (s 5 + 1 * K)) := by have hR := rT_16_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2940 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w2942 hR; omega); (next => clear * - j7 g7 w2942 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w2941 w2942 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w2941 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w2941 w2942 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g7 g8 g9 w2941 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 g2 g7 w2941 w2942 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j7 p4 g4 g7 w2941 w2942 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w2941 hR; omega); (next => clear * - j6 p6 p7 g6 w2942 hR; omega); (next => clear * - j6 p6 p7 g6 w2942 hR; omega); (next => clear * - j7 p7 g7 w2941 hR; omega)
  clear A2940
  rcases hs2943 with hs2943 | hs2943 | hs2943 | hs2943 | hs2943 | hs2943 | hs2943
  ·
    have l2944 := L8 (0) (s 7 + q) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
    have l2945 := L8 (0) (s 7 + q - 1) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
    have A2946 := loc2t (s 5 + q)
    have w2947 := Wc (s 5) (s 5 + q) (by ring)
    have w2948 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2949 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2946 (by clear * - hq1 hq2; omega) (by clear * - m5 m6 hs2943; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 p6 g6 w2947 hR; omega); (next => clear * - j6 p6 g6 w2947 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w2947 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w2947 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w2941 l2944 w2947 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w2941 l2944 w2947 hR; omega)
    clear A2946
    have l2950 := L5 (0) (s 5 + q) (by clear * - hs2949; omega) (by clear * - hs2949; omega)
    have l2951 := L5 (0) (s 5 + q - 1) (by clear * - hs2949; omega) (by clear * - hs2949; omega)
    have A2952 := loc2t (s 0 + q)
    have w2953 := Wc (s 0) (s 0 + q) (by ring)
    have w2954 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2955 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m6 m9 hlast hs2943 hs2949; omega
    clear A2952
    have l2956 := L5 (0) (s 0 + q) (by clear * - hs2955; omega) (by clear * - hs2955; omega)
    have l2957 := L5 (0) (s 0 + q - 1) (by clear * - hs2955; omega) (by clear * - hs2955; omega)
    have A2958 := loc2t (s 1 + q)
    have w2959 := Wc (s 1) (s 1 + q) (by ring)
    have w2960 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2961 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m6 m9 hlast hs2943 hs2949; omega
    clear A2958
    have l2962 := L5 (0) (s 1 + q) (by clear * - hs2961; omega) (by clear * - hs2961; omega)
    have l2963 := L5 (0) (s 1 + q - 1) (by clear * - hs2961; omega) (by clear * - hs2961; omega)
    have A2964 := loc2t (s 2 + q)
    have w2965 := Wc (s 2) (s 2 + q) (by ring)
    have w2966 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2967 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m6 m9 hlast hs2943 hs2949; omega
    clear A2964
    have l2968 := L5 (0) (s 2 + q) (by clear * - hs2967; omega) (by clear * - hs2967; omega)
    have l2969 := L5 (0) (s 2 + q - 1) (by clear * - hs2967; omega) (by clear * - hs2967; omega)
    have A2970 := loc2t (s 3 + q)
    have w2971 := Wc (s 3) (s 3 + q) (by ring)
    have w2972 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2970 (by clear * - hA m0 m1 m2 m6 m9 hlast hs2943 hs2949; omega) (by clear * - m3 m4 hs2949; omega); clear * - j4 j5 p4 p5 g4 g5 w2971 hR; omega)
  ·
    have l2973 := L1 (1) (s 7 + q) (by clear * - hs2943; omega) (by clear * - m1 hs2943; omega)
    have l2974 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs2943; omega) (by clear * - hs2943; omega)
    have A2975 := loc2t (s 1 + q)
    have w2976 := Wc (s 1) (s 1 + q) (by ring)
    have w2977 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2975 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2943; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2977 hR; omega); (next => clear * - j1 g1 w2977 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j8 j9 k4 k5 p1 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 g9 w2941 w2942 l2973 l2974 w2976 w2977 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p1 p2 p8 p9 p0 g8 g9 w2941 l2973 w2977 hR; omega); (next => clear * - j0 j2 j3 j8 j9 k2 p1 p2 p3 p8 p9 p0 g3 g8 g9 w2941 l2973 w2977 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2976 w2977 hR; omega); (next => clear * - j0 j5 j6 j8 j9 k5 p5 p6 p7 p8 p9 p0 g6 g8 g9 w2941 w2942 l2973 l2974 w2976 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2976 w2977 hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w2942 l2974 w2976 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w2941 w2942 l2973 l2974 w2976 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w2941 w2942 l2973 l2974 w2976 hR; omega))
  ·
    have l2978 := L1 (1) (s 7 + q) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
    have l2979 := L1 (1) (s 7 + q - 1) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
    have A2980 := loc2t (s 1 + q)
    have w2981 := Wc (s 1) (s 1 + q) (by ring)
    have w2982 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2983 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2980 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2943; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2982 hR; omega); (next => clear * - j1 g1 w2982 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2941 l2978 w2981 w2982 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p1 p2 p8 p9 p0 g8 g9 w2941 l2978 w2982 hR; omega); (next => clear * - j0 j2 j3 j8 j9 k2 p1 p2 p3 p8 p9 p0 g3 g8 g9 w2941 l2978 w2982 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2981 w2982 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2941 l2978 w2981 w2982 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2981 w2982 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w2941 l2978 w2981 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 j9 p1 p7 p8 p9 p0 g0 g8 g9 w2941 w2942 l2978 l2979 w2982 hR; omega)
    clear A2980
    have l2984 := L6 (0) (s 1 + q) (by clear * - hs2983; omega) (by clear * - hq1 hs2943; omega)
    have l2985 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2983; omega) (by clear * - hs2983; omega)
    have A2986 := loc2t (s 6 + q)
    have w2987 := Wc (s 6) (s 6 + q) (by ring)
    have w2988 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2989 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2986 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2983; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w2988 hR; omega); (next => clear * - j6 g6 w2988 hR; omega); (next => clear * - j1 j7 p6 g1 g7 w2942 l2979 w2982 l2985 w2988 hR; omega); (next => clear * - j1 j7 p6 g1 g7 w2942 l2979 w2982 l2985 w2988 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k8 p1 p6 p7 p8 p9 p0 g6 g7 g9 w2982 l2985 w2988 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k8 p1 p6 p7 p8 p9 p0 g6 g7 g9 w2982 l2985 w2988 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 p0 g0 g6 w2987 w2988 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 j8 j9 k2 k4 k5 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g8 g9 w2941 w2942 l2978 l2979 w2987 hR; omega)
    clear A2986
    have l2990 := L9 (0) (s 6 + q) (by clear * - hs2989; omega) (by clear * - hs2989; omega)
    have l2991 := L9 (0) (s 6 + q - 1) (by clear * - hs2989; omega) (by clear * - hs2989; omega)
    have A2992 := loc2u (s 0 - q)
    have w2993 := Wc (s 0 - q) (s 0) (by ring)
    have w2994 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2992 (by clear * - hs2989; omega) (by clear * - m0 hs2943; omega); clear * - j0 j6 p0 g0 g6 w2988 l2991 w2993 hR; omega)
  ·
    have l2995 := L2 (1) (s 7 + q) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
    have l2996 := L2 (1) (s 7 + q - 1) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
    have A2997 := loc2t (s 0 + q)
    have w2998 := Wc (s 0) (s 0 + q) (by ring)
    have w2999 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3000 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2997 (by clear * - m7 m8 m9 hlast hs2943; omega) (by clear * - hq1 m0 m1 hs2943; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 k4 k5 p3 p4 p5 p6 p7 g3 g6 g7 w2941 l2995 w2998 w2999 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2998 w2999 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2998 w2999 hR; omega); (next => clear * - j3 j8 j9 p3 p8 p9 p0 g3 g8 g9 w2941 l2995 w2999 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 k5 p3 p4 p5 p6 p7 g3 g6 g7 w2941 l2995 w2998 w2999 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 k5 p3 p4 p5 p6 p7 g3 g6 g7 w2941 l2995 w2998 w2999 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w2998 w2999 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 k5 p3 p4 p5 p6 p7 g3 g6 g7 w2941 l2995 w2998 w2999 hR; omega)
    clear A2997
    have l3001 := L5 (0) (s 0 + q) (by clear * - hs3000; omega) (by clear * - m5 hs3000; omega)
    have l3002 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3000; omega) (by clear * - hs3000; omega)
    have A3003 := loc2t (s 1 + q)
    have w3004 := Wc (s 1) (s 1 + q) (by ring)
    have w3005 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3003 (by clear * - m0 hs3000; omega) (by clear * - hq1 m1 hs2943; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j6 p2 p6 p7 g2 g6 w2942 l2996 w3004 hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w2941 l2995 w3004 hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w2941 l2995 w3004 hR; omega))
  ·
    have l3006 := L3 (1) (s 7 + q) (by clear * - hs2943; omega) (by clear * - m3 hs2943; omega)
    have l3007 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs2943; omega) (by clear * - hs2943; omega)
    exact sub3008 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2943
  ·
    have l3077 := L3 (1) (s 7 + q) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
    have l3078 := L3 (1) (s 7 + q - 1) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
    exact sub3079 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2943
  ·
    have l3201 := L4 (1) (s 7 + q) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
    have l3202 := L4 (1) (s 7 + q - 1) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
    have A3203 := loc2t (s 0 + q)
    have w3204 := Wc (s 0) (s 0 + q) (by ring)
    have w3205 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3203 (by clear * - m7 m8 m9 hlast hs2943; omega) (by clear * - hq1 m0 m1 m2 m3 hs2943; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 k5 p5 p6 p7 g6 g7 w2941 l3201 w3204 w3205 hR; omega); (next => clear * - j0 j5 j8 j9 k5 p5 p8 p9 p0 g8 g9 w2941 l3201 w3204 hR; omega); (next => clear * - j0 j5 j6 j7 k5 p5 p6 p7 g6 g7 w2941 l3201 w3204 w3205 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3204 w3205 hR; omega); (next => clear * - j0 j5 j6 j7 k5 p5 p6 p7 g6 g7 w2941 l3201 w3204 w3205 hR; omega))
theorem sub1014014 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1013886 : s 0 + q = (s 2 + 0 * K))
    (hs1013893 : s 2 - q = (s 0 + 0 * K))
    (hs1013900 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    (hs1013964 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    (hs1014011 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1013884 := Wc (s 0) (s 0 + q) (by ring)
  have w1013885 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1013887 := L2 (0) (s 0 + q) (by clear * - hs1013886; omega) (by clear * - m2 hs1013886; omega)
  have l1013888 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1013886; omega) (by clear * - hs1013886; omega)
  have w1013891 := Wc (s 2 - q) (s 2) (by ring)
  have w1013892 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1013894 := L0 (0) (s 2 - q) (by clear * - hs1013886; omega) (by clear * - m0 hs1013886; omega)
  have l1013895 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1013886; omega) (by clear * - hs1013886; omega)
  have w1013898 := Wc (s 9) (s 9 + q) (by ring)
  have w1013899 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1013958 := L1 (1) (s 9 + q) (by clear * - hs1013900; omega) (by clear * - hs1013900; omega)
  have l1013959 := L1 (1) (s 9 + q - 1) (by clear * - hs1013900; omega) (by clear * - hs1013900; omega)
  have w1013962 := Wc (s 8) (s 8 + q) (by ring)
  have w1013963 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l1014005 := L1 (1) (s 8 + q) (by clear * - hs1013964; omega) (by clear * - hs1013964; omega)
  have l1014006 := L1 (1) (s 8 + q - 1) (by clear * - hs1013964; omega) (by clear * - hs1013964; omega)
  have w1014009 := Wc (s 6) (s 6 + q) (by ring)
  have w1014010 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1014012 := L0 (1) (s 6 + q) (by clear * - hs1014011; omega) (by clear * - hs1014011; omega)
  have l1014013 := L0 (1) (s 6 + q - 1) (by clear * - hs1014011; omega) (by clear * - hs1014011; omega)
  have A1014015 := loc2t (s 7 + q)
  have w1014016 := Wc (s 7) (s 7 + q) (by ring)
  have w1014017 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1014018 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014015 (by clear * - m6 hs1014011; omega) (by clear * - m7 m8 hs1013900; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 p7 g6 g7 w1014010 l1014013 w1014016 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1014015
  rcases hs1014018 with hs1014018 | hs1014018
  ·
    have l1014019 := L1 (1) (s 7 + q) (by clear * - hs1014018; omega) (by clear * - m7 m8 hs1013900; omega)
    have l1014020 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1014011; omega) (by clear * - hs1014018; omega)
    have A1014021 := loc2u (s 1 - q)
    have w1014022 := Wc (s 1 - q) (s 1) (by ring)
    have w1014023 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1014024 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1014018; omega
    clear A1014021
    have l1014025 := L7 (-1) (s 1 - q) (by clear * - hs1014018; omega) (by clear * - hs1013964; omega)
    have l1014026 := L6 (-1) (s 1 - q - 1) (by clear * - hs1014011; omega) (by clear * - hs1014018; omega)
    have A1014027 := loc2u (s 0 - q)
    have w1014028 := Wc (s 0 - q) (s 0) (by ring)
    have w1014029 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1014030 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 5 - 1 * K) := by have hR := rU_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014027 (by clear * - hq1 hs1013886; omega) (by clear * - hs1014011; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j9 p1 p0 g1 g9 w1013884 l1013887 w1013899 l1013959 w1014029 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1013885 l1013888 w1014028 w1014029 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014028 w1014029 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p0 g1 g9 w1013899 l1013959 w1014028 w1014029 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w1013885 l1013888 w1014009 l1014012 w1014029 hR; omega)
    clear A1014027
    rcases hs1014030 with hs1014030 | hs1014030
    ·
      have l1014031 := L4 (-1) (s 0 - q) (by clear * - hs1014030; omega) (by clear * - m4 hs1014030; omega)
      have l1014032 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs1014030; omega) (by clear * - hs1014030; omega)
      have A1014033 := loc2t (s 4 + q)
      have w1014034 := Wc (s 4) (s 4 + q) (by ring)
      have w1014035 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1014036 : s 4 + q = (s 0 + 1 * K) := by clear * - hs1014030; omega
      clear A1014033
      have l1014037 := L0 (1) (s 4 + q) (by clear * - hs1014030; omega) (by clear * - m0 hs1014036; omega)
      have l1014038 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs1014036; omega) (by clear * - hs1014030; omega)
      have A1014039 := loc2t (s 5 + q)
      have w1014040 := Wc (s 5) (s 5 + q) (by ring)
      have w1014041 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1014042 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 hs1014011 hs1014030; omega
      clear A1014039
      have l1014043 := L0 (1) (s 5 + q) (by clear * - hs1014042; omega) (by clear * - hs1014042; omega)
      have l1014044 := L0 (1) (s 5 + q - 1) (by clear * - hs1014042; omega) (by clear * - hs1014042; omega)
      have A1014045 := loc2u (s 4 - q)
      have w1014046 := Wc (s 4 - q) (s 4) (by ring)
      have w1014047 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs1014048 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014045 (by clear * - m2 m3 hs1013886; omega) (by clear * - hA m4 m5 m6 m7 m8 hs1013886 hs1013900 hs1014030; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1014029 l1014032 w1014047 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1014029 l1014032 w1014047 hR; omega); (next => clear * - hR; omega)
      clear A1014045
      have l1014049 := L1 (0) (s 4 - q) (by clear * - hs1014048; omega) (by clear * - hs1014048; omega)
      have l1014050 := L1 (0) (s 4 - q - 1) (by clear * - hs1014048; omega) (by clear * - hs1014048; omega)
      have A1014051 := loc2u (s 5 - q)
      have w1014052 := Wc (s 5 - q) (s 5) (by ring)
      have w1014053 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      exfalso; (have hR := rU_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014051 (by clear * - m4 hs1014048; omega) (by clear * - hA m5 hs1013886 hs1014011 hs1014036 hs1014048; omega); clear * - j1 j5 p1 p5 g1 g5 w1014028 l1014031 w1014052 hR; omega)
    ·
      have l1014054 := L5 (-1) (s 0 - q) (by clear * - hs1014030; omega) (by clear * - hs1014011; omega)
      have l1014055 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs1014030; omega) (by clear * - hs1014030; omega)
      have A1014056 := loc2t (s 5 + q)
      have w1014057 := Wc (s 5) (s 5 + q) (by ring)
      have w1014058 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1014059 : s 5 + q = (s 0 + 1 * K) := by clear * - hs1014030; omega
      clear A1014056
      have l1014060 := L0 (1) (s 5 + q) (by clear * - hs1014030; omega) (by clear * - m5 hs1014011; omega)
      have l1014061 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs1014030; omega) (by clear * - hs1014030; omega)
      have A1014062 := loc2u (s 3 - q)
      have w1014063 := Wc (s 3 - q) (s 3) (by ring)
      have w1014064 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014062 (by clear * - m2 hs1013886; omega) (by clear * - hA m3 m4 m5 m6 m7 m8 hs1013886 hs1013900 hs1014030; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w1014029 l1014055 w1014063 hR; omega); (next => clear * - j4 j9 p4 p0 g4 g9 w1013899 l1013959 w1014029 l1014055 w1014063 hR; omega); (next => clear * - j4 j9 p4 p0 g4 g9 w1013899 l1013959 w1014029 l1014055 w1014063 hR; omega))
  ·
    have l1014065 := L1 (1) (s 7 + q) (by clear * - hs1014018; omega) (by clear * - hs1014018; omega)
    have l1014066 := L1 (1) (s 7 + q - 1) (by clear * - hs1014018; omega) (by clear * - hs1014018; omega)
    have A1014067 := loc2u (s 1 - q)
    have w1014068 := Wc (s 1 - q) (s 1) (by ring)
    have w1014069 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1014070 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - hs1014011 hs1014018; omega
    clear A1014067
    have l1014071 := L6 (-1) (s 1 - q) (by clear * - hs1014011; omega) (by clear * - hs1014018; omega)
    have l1014072 := L6 (-1) (s 1 - q - 1) (by clear * - hs1014011; omega) (by clear * - hs1014018; omega)
    have A1014073 := loc2u (s 0 - q)
    have w1014074 := Wc (s 0 - q) (s 0) (by ring)
    have w1014075 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1014076 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 5 - 1 * K) := by have hR := rU_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014073 (by clear * - hq1 hs1013886; omega) (by clear * - hs1014011; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j9 p1 p0 g1 g9 w1013884 l1013887 w1013899 l1013959 w1014075 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1013885 l1013888 w1014074 w1014075 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014074 w1014075 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p0 g1 g9 w1013899 l1013959 w1014074 w1014075 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w1013885 l1013888 w1014009 l1014012 w1014075 hR; omega)
    clear A1014073
    rcases hs1014076 with hs1014076 | hs1014076
    ·
      have l1014077 := L4 (-1) (s 0 - q) (by clear * - hs1014076; omega) (by clear * - m4 hs1014076; omega)
      have l1014078 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs1014076; omega) (by clear * - hs1014076; omega)
      have A1014079 := loc2t (s 4 + q)
      have w1014080 := Wc (s 4) (s 4 + q) (by ring)
      have w1014081 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1014082 : s 4 + q = (s 0 + 1 * K) := by clear * - hs1014076; omega
      clear A1014079
      have l1014083 := L0 (1) (s 4 + q) (by clear * - hs1014082; omega) (by clear * - m4 m5 hs1014011; omega)
      have l1014084 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs1014076; omega) (by clear * - hs1014076; omega)
      have A1014085 := loc2t (s 5 + q)
      have w1014086 := Wc (s 5) (s 5 + q) (by ring)
      have w1014087 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1014088 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 hs1014011 hs1014076; omega
      clear A1014085
      have l1014089 := L0 (1) (s 5 + q) (by clear * - hs1014088; omega) (by clear * - hs1014088; omega)
      have l1014090 := L0 (1) (s 5 + q - 1) (by clear * - hs1014088; omega) (by clear * - hs1014088; omega)
      have A1014091 := loc2u (s 4 - q)
      have w1014092 := Wc (s 4 - q) (s 4) (by ring)
      have w1014093 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs1014094 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014091 (by clear * - m2 m3 hs1013886; omega) (by clear * - hA hs1013886 hs1014011 hs1014018 hs1014076; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1014075 l1014078 w1014093 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1014075 l1014078 w1014093 hR; omega); (next => clear * - hR; omega)
      clear A1014091
      have l1014095 := L1 (0) (s 4 - q) (by clear * - hs1014094; omega) (by clear * - hs1014094; omega)
      have l1014096 := L1 (0) (s 4 - q - 1) (by clear * - hs1014094; omega) (by clear * - hs1014094; omega)
      have A1014097 := loc2u (s 5 - q)
      have w1014098 := Wc (s 5 - q) (s 5) (by ring)
      have w1014099 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      exfalso; (have hR := rU_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014097 (by clear * - m4 hs1014094; omega) (by clear * - hA m5 hs1013886 hs1014011 hs1014076 hs1014094; omega); clear * - j1 j5 p1 p5 g1 g5 w1014074 l1014077 w1014098 hR; omega)
    ·
      have l1014100 := L5 (-1) (s 0 - q) (by clear * - hs1014076; omega) (by clear * - hs1014011; omega)
      have l1014101 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs1014076; omega) (by clear * - hs1014076; omega)
      have A1014102 := loc2t (s 5 + q)
      have w1014103 := Wc (s 5) (s 5 + q) (by ring)
      have w1014104 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1014105 : s 5 + q = (s 0 + 1 * K) := by clear * - hs1014076; omega
      clear A1014102
      have l1014106 := L0 (1) (s 5 + q) (by clear * - hs1014076; omega) (by clear * - m5 hs1014011; omega)
      have l1014107 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs1014076; omega) (by clear * - hs1014105; omega)
      have A1014108 := loc2u (s 3 - q)
      have w1014109 := Wc (s 3 - q) (s 3) (by ring)
      have w1014110 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014108 (by clear * - m2 hs1013886; omega) (by clear * - hA m3 m4 hs1013886 hs1014011 hs1014018 hs1014076; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w1014075 l1014101 w1014109 hR; omega); (next => clear * - j4 j9 p4 p0 g4 g9 w1013899 l1013959 w1014075 l1014101 w1014109 hR; omega); (next => clear * - j4 j9 p4 p0 g4 g9 w1013899 l1013959 w1014075 l1014101 w1014109 hR; omega))

theorem sub1014007 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1013886 : s 0 + q = (s 2 + 0 * K))
    (hs1013893 : s 2 - q = (s 0 + 0 * K))
    (hs1013900 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    (hs1013964 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1013884 := Wc (s 0) (s 0 + q) (by ring)
  have w1013885 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1013887 := L2 (0) (s 0 + q) (by clear * - hs1013886; omega) (by clear * - m2 hs1013886; omega)
  have l1013888 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1013886; omega) (by clear * - hs1013886; omega)
  have w1013891 := Wc (s 2 - q) (s 2) (by ring)
  have w1013892 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1013894 := L0 (0) (s 2 - q) (by clear * - hs1013886; omega) (by clear * - m0 hs1013886; omega)
  have l1013895 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1013886; omega) (by clear * - hs1013886; omega)
  have w1013898 := Wc (s 9) (s 9 + q) (by ring)
  have w1013899 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1013958 := L1 (1) (s 9 + q) (by clear * - hs1013900; omega) (by clear * - hs1013900; omega)
  have l1013959 := L1 (1) (s 9 + q - 1) (by clear * - hs1013900; omega) (by clear * - hs1013900; omega)
  have w1013962 := Wc (s 8) (s 8 + q) (by ring)
  have w1013963 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l1014005 := L1 (1) (s 8 + q) (by clear * - hs1013964; omega) (by clear * - hs1013964; omega)
  have l1014006 := L1 (1) (s 8 + q - 1) (by clear * - hs1013964; omega) (by clear * - hs1013964; omega)
  have A1014008 := loc2t (s 6 + q)
  have w1014009 := Wc (s 6) (s 6 + q) (by ring)
  have w1014010 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1014011 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ s 6 + q = (s 1 + 1 * K) := by have hR := rT_14_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014008 (by clear * - hq1 hq2; omega) (by clear * - m6 m7 m8 hs1013900; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w1014010 hR; omega); (next => clear * - j6 g6 w1014010 hR; omega); (next => clear * - j7 p7 g7 w1014009 hR; omega); (next => clear * - j6 j7 p7 g6 g7 w1014010 hR; omega); (next => clear * - j6 j7 p7 p8 p9 g6 g7 w1013899 l1013959 w1013963 l1014006 w1014010 hR; omega); (next => clear * - j6 j7 p7 p8 p9 g6 g7 w1013899 l1013959 w1013963 l1014006 w1014010 hR; omega); (next => clear * - j6 j7 p7 p8 p0 g6 g7 w1013885 l1013888 w1013963 l1014006 w1014010 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w1014009 w1014010 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p7 p8 g6 g7 w1013963 l1014006 w1014010 hR; omega)
  clear A1014008
  rcases hs1014011 with hs1014011 | hs1014011
  ·
    have l1014012 := L0 (1) (s 6 + q) (by clear * - hs1014011; omega) (by clear * - hs1014011; omega)
    have l1014013 := L0 (1) (s 6 + q - 1) (by clear * - hs1014011; omega) (by clear * - hs1014011; omega)
    exact sub1014014 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1013886 hs1013893 hs1013900 hs1013964 hs1014011
  ·
    have l1014111 := L1 (1) (s 6 + q) (by clear * - hs1014011; omega) (by clear * - m6 m7 m8 hs1013900; omega)
    have l1014112 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs1014011; omega) (by clear * - hs1014011; omega)
    have A1014113 := loc2t (s 7 + q)
    have w1014114 := Wc (s 7) (s 7 + q) (by ring)
    have w1014115 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1014116 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m6 m7 m8 hs1013900 hs1014011; omega
    clear A1014113
    have l1014117 := L1 (1) (s 7 + q) (by clear * - hs1014116; omega) (by clear * - hs1014116; omega)
    have l1014118 := L1 (1) (s 7 + q - 1) (by clear * - hs1014116; omega) (by clear * - hs1014116; omega)
    have A1014119 := loc2u (s 1 - q)
    have w1014120 := Wc (s 1 - q) (s 1) (by ring)
    have w1014121 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1014122 : s 1 - q = (s 6 - 1 * K) := by clear * - hs1014011; omega
    clear A1014119
    have l1014123 := L6 (-1) (s 1 - q) (by clear * - hs1014011; omega) (by clear * - hs1014116; omega)
    have l1014124 := L5 (-1) (s 1 - q - 1) (by clear * - m5 hs1014011; omega) (by clear * - hs1014011; omega)
    have A1014125 := loc2u (s 0 - q)
    have w1014126 := Wc (s 0 - q) (s 0) (by ring)
    have w1014127 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1014128 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 5 - 1 * K) := by have hR := rU_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014125 (by clear * - hq1 hs1013886; omega) (by clear * - m0 hs1014011; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j9 p1 p0 g1 g9 w1013884 l1013887 w1013899 l1013959 w1014127 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1013885 l1013888 w1014126 w1014127 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014126 w1014127 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p0 g1 g9 w1013899 l1013959 w1014126 w1014127 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1013885 l1013888 w1013963 l1014006 w1014127 hR; omega)
    clear A1014125
    rcases hs1014128 with hs1014128 | hs1014128
    ·
      have l1014129 := L4 (-1) (s 0 - q) (by clear * - hs1014128; omega) (by clear * - m4 hs1014128; omega)
      have l1014130 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs1014128; omega) (by clear * - hs1014128; omega)
      have A1014131 := loc2t (s 4 + q)
      have w1014132 := Wc (s 4) (s 4 + q) (by ring)
      have w1014133 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1014134 : s 4 + q = (s 0 + 1 * K) := by clear * - hs1014128; omega
      clear A1014131
      have l1014135 := L0 (1) (s 4 + q) (by clear * - hs1014128; omega) (by clear * - m4 m5 hs1014011; omega)
      have l1014136 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs1014128; omega) (by clear * - hs1014128; omega)
      have A1014137 := loc2t (s 5 + q)
      have w1014138 := Wc (s 5) (s 5 + q) (by ring)
      have w1014139 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1014140 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 hs1014011 hs1014134; omega
      clear A1014137
      have l1014141 := L0 (1) (s 5 + q) (by clear * - hs1014140; omega) (by clear * - hs1014140; omega)
      have l1014142 := L0 (1) (s 5 + q - 1) (by clear * - hs1014140; omega) (by clear * - hs1014140; omega)
      have A1014143 := loc2u (s 4 - q)
      have w1014144 := Wc (s 4 - q) (s 4) (by ring)
      have w1014145 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs1014146 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014143 (by clear * - m2 m3 hs1013886; omega) (by clear * - hA m4 m5 m6 m7 m8 hs1013886 hs1013900 hs1014128; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1014127 l1014130 w1014145 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1014127 l1014130 w1014145 hR; omega); (next => clear * - hR; omega)
      clear A1014143
      have l1014147 := L1 (0) (s 4 - q) (by clear * - hs1014146; omega) (by clear * - hs1014146; omega)
      have l1014148 := L1 (0) (s 4 - q - 1) (by clear * - hs1014146; omega) (by clear * - hs1014146; omega)
      have A1014149 := loc2u (s 5 - q)
      have w1014150 := Wc (s 5 - q) (s 5) (by ring)
      have w1014151 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      exfalso; (have hR := rU_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014149 (by clear * - m4 hs1014146; omega) (by clear * - hA m5 hs1013886 hs1014011 hs1014128 hs1014146; omega); clear * - j1 j5 p1 p5 g1 g5 w1014126 l1014129 w1014150 hR; omega)
    ·
      have l1014152 := L5 (-1) (s 0 - q) (by clear * - hs1014128; omega) (by clear * - m0 hs1014122; omega)
      have l1014153 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs1014128; omega) (by clear * - hs1014128; omega)
      have A1014154 := loc2t (s 1 + q)
      have w1014155 := Wc (s 1) (s 1 + q) (by ring)
      have w1014156 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1014157 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014154 (by clear * - m0 hs1013886; omega) (by clear * - hq1 hs1014011; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j9 p4 p0 g4 g9 w1013899 l1013959 w1014127 l1014153 w1014155 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w1014127 l1014153 w1014156 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w1014127 l1014153 w1014156 hR; omega); (next => clear * - j6 j7 j9 p1 p7 p8 p0 g6 g7 g9 w1013899 l1013959 w1013963 l1014006 w1014010 l1014112 w1014127 l1014153 w1014156 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1014155 w1014156 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1013963 l1014006 w1014155 hR; omega)
      clear A1014154
      have l1014158 := L2 (0) (s 1 + q) (by clear * - hs1014157; omega) (by clear * - hs1014157; omega)
      have l1014159 := L2 (0) (s 1 + q - 1) (by clear * - hs1014157; omega) (by clear * - hs1014157; omega)
      have A1014160 := loc2t (s 5 + q)
      have w1014161 := Wc (s 5) (s 5 + q) (by ring)
      have w1014162 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1014163 : s 5 + q = (s 0 + 1 * K) := by clear * - hs1014128; omega
      clear A1014160
      have l1014164 := L0 (1) (s 5 + q) (by clear * - hs1014163; omega) (by clear * - m0 hs1014128; omega)
      have l1014165 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs1014163; omega) (by clear * - hs1014128; omega)
      have A1014166 := loc2u (s 3 - q)
      have w1014167 := Wc (s 3 - q) (s 3) (by ring)
      have w1014168 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (have hR := rU_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014166 (by clear * - hs1014157; omega) (by clear * - hA m3 m4 m5 m6 m7 m8 hs1013886 hs1013900 hs1014128; omega); clear * - j4 j9 p4 p0 g4 g9 w1013899 l1013959 w1014127 l1014153 w1014167 hR; omega)

theorem sub1013960 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1013886 : s 0 + q = (s 2 + 0 * K))
    (hs1013893 : s 2 - q = (s 0 + 0 * K))
    (hs1013900 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1013884 := Wc (s 0) (s 0 + q) (by ring)
  have w1013885 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1013887 := L2 (0) (s 0 + q) (by clear * - hs1013886; omega) (by clear * - m2 hs1013886; omega)
  have l1013888 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1013886; omega) (by clear * - hs1013886; omega)
  have w1013891 := Wc (s 2 - q) (s 2) (by ring)
  have w1013892 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1013894 := L0 (0) (s 2 - q) (by clear * - hs1013886; omega) (by clear * - m0 hs1013886; omega)
  have l1013895 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1013886; omega) (by clear * - hs1013886; omega)
  have w1013898 := Wc (s 9) (s 9 + q) (by ring)
  have w1013899 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1013958 := L1 (1) (s 9 + q) (by clear * - hs1013900; omega) (by clear * - hs1013900; omega)
  have l1013959 := L1 (1) (s 9 + q - 1) (by clear * - hs1013900; omega) (by clear * - hs1013900; omega)
  have A1013961 := loc2t (s 8 + q)
  have w1013962 := Wc (s 8) (s 8 + q) (by ring)
  have w1013963 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs1013964 : ((s 8 + 0 * K) < s 8 + q ∧ s 8 + q < (s 9 + 0 * K)) ∨ s 8 + q = (s 0 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013961 (by clear * - hq1 hq2; omega) (by clear * - m8 hs1013900; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1013962 hR; omega); (next => clear * - j9 p9 g9 w1013962 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p9 g1 g8 w1013899 l1013959 w1013963 hR; omega); (next => clear * - j1 j8 p1 p9 g1 g8 w1013899 l1013959 w1013963 hR; omega); (next => clear * - hR; omega)
  clear A1013961
  rcases hs1013964 with hs1013964 | hs1013964 | hs1013964
  ·
    have l1013965 := L8 (0) (s 8 + q) (by clear * - hs1013964; omega) (by clear * - hs1013964; omega)
    have l1013966 := L8 (0) (s 8 + q - 1) (by clear * - hs1013964; omega) (by clear * - hs1013964; omega)
    have A1013967 := loc2t (s 2 + q)
    have w1013968 := Wc (s 2) (s 2 + q) (by ring)
    have w1013969 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1013970 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 hs1013900 hs1013964; omega
    clear A1013967
    have l1013971 := L8 (0) (s 2 + q) (by clear * - hs1013970; omega) (by clear * - hs1013970; omega)
    have l1013972 := L8 (0) (s 2 + q - 1) (by clear * - hs1013970; omega) (by clear * - hs1013970; omega)
    have A1013973 := loc2t (s 3 + q)
    have w1013974 := Wc (s 3) (s 3 + q) (by ring)
    have w1013975 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1013976 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 hs1013900 hs1013964; omega
    clear A1013973
    have l1013977 := L8 (0) (s 3 + q) (by clear * - hs1013976; omega) (by clear * - hs1013976; omega)
    have l1013978 := L8 (0) (s 3 + q - 1) (by clear * - hs1013976; omega) (by clear * - hs1013976; omega)
    have A1013979 := loc2t (s 4 + q)
    have w1013980 := Wc (s 4) (s 4 + q) (by ring)
    have w1013981 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1013982 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 hs1013900 hs1013964; omega
    clear A1013979
    have l1013983 := L8 (0) (s 4 + q) (by clear * - hs1013982; omega) (by clear * - hs1013982; omega)
    have l1013984 := L8 (0) (s 4 + q - 1) (by clear * - hs1013982; omega) (by clear * - hs1013982; omega)
    have A1013985 := loc2t (s 5 + q)
    have w1013986 := Wc (s 5) (s 5 + q) (by ring)
    have w1013987 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013985 (by clear * - hA m2 m3 m4 hs1013900 hs1013964; omega) (by clear * - m5 m6 m7 hs1013964; omega); clear * - j4 j5 p4 p5 g4 g5 w1013974 l1013977 w1013986 hR; omega)
  ·
    have l1013988 := L0 (1) (s 8 + q) (by clear * - hs1013964; omega) (by clear * - m0 hs1013964; omega)
    have l1013989 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1013964; omega) (by clear * - hs1013964; omega)
    have A1013990 := loc2t (s 2 + q)
    have w1013991 := Wc (s 2) (s 2 + q) (by ring)
    have w1013992 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1013993 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013990 (by clear * - hA m2 m3 m4 m5 m6 m7 hs1013886 hs1013964; omega) (by clear * - m2 m3 m4 m5 m6 m7 hs1013964; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1013884 l1013887 w1013899 l1013959 w1013991 hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1013884 l1013887 w1013899 l1013959 w1013991 hR; omega)
    clear A1013990
    have l1013994 := L8 (0) (s 2 + q) (by clear * - hs1013993; omega) (by clear * - hs1013993; omega)
    have l1013995 := L8 (0) (s 2 + q - 1) (by clear * - hs1013993; omega) (by clear * - hs1013993; omega)
    have A1013996 := loc2t (s 5 + q)
    have w1013997 := Wc (s 5) (s 5 + q) (by ring)
    have w1013998 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1013999 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013996 (by clear * - m2 m3 m4 hs1013993; omega) (by clear * - m5 m6 m7 hs1013964; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1013963 l1013989 w1013997 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1013963 l1013989 w1013997 hR; omega)
    clear A1013996
    have l1014000 := L8 (0) (s 5 + q) (by clear * - hs1013999; omega) (by clear * - hs1013999; omega)
    have l1014001 := L8 (0) (s 5 + q - 1) (by clear * - hs1013999; omega) (by clear * - hs1013999; omega)
    have A1014002 := loc2t (s 3 + q)
    have w1014003 := Wc (s 3) (s 3 + q) (by ring)
    have w1014004 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014002 (by clear * - m2 hs1013993; omega) (by clear * - m3 m4 hs1013999; omega); clear * - j4 j5 p4 p5 g4 g5 w1013997 l1014000 w1014003 hR; omega)
  ·
    have l1014005 := L1 (1) (s 8 + q) (by clear * - hs1013964; omega) (by clear * - hs1013964; omega)
    have l1014006 := L1 (1) (s 8 + q - 1) (by clear * - hs1013964; omega) (by clear * - hs1013964; omega)
    exact sub1014007 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1013886 hs1013893 hs1013900 hs1013964

theorem sub1013896 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1013886 : s 0 + q = (s 2 + 0 * K))
    (hs1013893 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1013884 := Wc (s 0) (s 0 + q) (by ring)
  have w1013885 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1013887 := L2 (0) (s 0 + q) (by clear * - hs1013886; omega) (by clear * - m2 hs1013886; omega)
  have l1013888 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1013886; omega) (by clear * - hs1013886; omega)
  have w1013891 := Wc (s 2 - q) (s 2) (by ring)
  have w1013892 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1013894 := L0 (0) (s 2 - q) (by clear * - hs1013886; omega) (by clear * - m0 hs1013886; omega)
  have l1013895 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1013886; omega) (by clear * - hs1013886; omega)
  have A1013897 := loc2t (s 9 + q)
  have w1013898 := Wc (s 9) (s 9 + q) (by ring)
  have w1013899 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1013900 : s 9 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013897 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs1013886; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1013899 hR; omega); (next => clear * - j9 g9 w1013899 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g7 g9 w1013898 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1013897
  rcases hs1013900 with hs1013900 | hs1013900
  ·
    have l1013901 := L1 (1) (s 9 + q) (by clear * - hs1013900; omega) (by clear * - m9 hlast hs1013886; omega)
    have l1013902 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1013900; omega) (by clear * - hs1013900; omega)
    have A1013903 := loc2u (s 1 - q)
    have w1013904 := Wc (s 1 - q) (s 1) (by ring)
    have w1013905 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1013906 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1013900; omega
    clear A1013903
    have l1013907 := L9 (-1) (s 1 - q) (by clear * - hs1013906; omega) (by clear * - m9 hlast hs1013900; omega)
    have l1013908 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1013900; omega) (by clear * - hs1013900; omega)
    have A1013909 := loc2t (s 6 + q)
    have w1013910 := Wc (s 6) (s 6 + q) (by ring)
    have w1013911 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1013912 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) ∨ s 6 + q = (s 9 + 0 * K) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013909 (by clear * - hq1 hq2; omega) (by clear * - m6 m7 m8 hs1013906; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w1013911 hR; omega); (next => clear * - j6 g6 w1013911 hR; omega); (next => clear * - j6 j7 p7 g6 g7 w1013911 hR; omega); (next => clear * - j6 j7 p7 g6 g7 w1013911 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 k8 p7 p8 p9 p0 g6 g7 w1013899 l1013902 w1013911 hR; omega); (next => clear * - j1 j6 p1 p0 g1 g6 w1013885 l1013888 w1013910 w1013911 hR; omega); (next => clear * - hR; omega)
    clear A1013909
    rcases hs1013912 with hs1013912 | hs1013912 | hs1013912
    ·
      have l1013913 := L8 (0) (s 6 + q) (by clear * - hs1013912; omega) (by clear * - hs1013912; omega)
      have l1013914 := L8 (0) (s 6 + q - 1) (by clear * - hs1013912; omega) (by clear * - hs1013912; omega)
      have A1013915 := loc2t (s 8 + q)
      have w1013916 := Wc (s 8) (s 8 + q) (by ring)
      have w1013917 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1013918 : s 8 + q = (s 0 + 1 * K) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013915 (by clear * - hq1 hq2; omega) (by clear * - m8 hs1013900; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j6 j7 p7 p8 g6 g7 w1013911 l1013914 w1013917 hR; omega); (next => clear * - j6 j7 p7 p8 g6 g7 w1013911 l1013914 w1013917 hR; omega); (next => clear * - j6 j7 p7 p8 g6 g7 w1013911 l1013914 w1013916 w1013917 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p7 p8 p9 g6 g7 w1013899 l1013902 w1013911 l1013914 w1013917 hR; omega)
      clear A1013915
      have l1013919 := L0 (1) (s 8 + q) (by clear * - hs1013918; omega) (by clear * - m0 hs1013918; omega)
      have l1013920 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1013918; omega) (by clear * - hs1013918; omega)
      have A1013921 := loc2t (s 1 + q)
      have w1013922 := Wc (s 1) (s 1 + q) (by ring)
      have w1013923 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1013924 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 hs1013886 hs1013900 hs1013912 hs1013918; omega
      clear A1013921
      have l1013925 := L8 (0) (s 1 + q) (by clear * - hs1013924; omega) (by clear * - hs1013924; omega)
      have l1013926 := L8 (0) (s 1 + q - 1) (by clear * - hs1013924; omega) (by clear * - hs1013924; omega)
      have A1013927 := loc2t (s 2 + q)
      have w1013928 := Wc (s 2) (s 2 + q) (by ring)
      have w1013929 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1013930 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs1013912 hs1013924; omega
      clear A1013927
      have l1013931 := L8 (0) (s 2 + q) (by clear * - hs1013930; omega) (by clear * - hs1013930; omega)
      have l1013932 := L8 (0) (s 2 + q - 1) (by clear * - hs1013930; omega) (by clear * - hs1013930; omega)
      have A1013933 := loc2t (s 3 + q)
      have w1013934 := Wc (s 3) (s 3 + q) (by ring)
      have w1013935 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013933 (by clear * - m1 m2 hs1013924; omega) (by clear * - m3 m4 m5 hs1013912; omega); clear * - j4 j5 p4 p5 p6 g4 g5 w1013911 l1013914 w1013934 hR; omega)
    ·
      have l1013936 := L9 (0) (s 6 + q) (by clear * - hs1013912; omega) (by clear * - m9 hlast hs1013912; omega)
      have l1013937 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1013912; omega) (by clear * - hs1013912; omega)
      have A1013938 := loc2t (s 1 + q)
      have w1013939 := Wc (s 1) (s 1 + q) (by ring)
      have w1013940 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1013941 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013938 (by clear * - hA m1 m2 m3 m4 m5 hs1013906 hs1013912; omega) (by clear * - hq1 hs1013906; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j6 j7 j8 k8 p1 p7 p8 p0 g6 g7 w1013910 w1013911 l1013936 l1013937 w1013940 hR; omega); (next => clear * - j0 j6 j7 j8 k8 p1 p7 p8 p0 g6 g7 w1013910 w1013911 l1013936 l1013937 w1013940 hR; omega); (next => clear * - j0 j7 p1 p7 p0 g0 g7 w1013910 l1013936 w1013940 hR; omega); (next => clear * - j0 j7 p1 p7 p0 g0 g7 w1013910 l1013936 w1013940 hR; omega); (next => clear * - hR; omega)
      clear A1013938
      have l1013942 := L8 (0) (s 1 + q) (by clear * - hs1013941; omega) (by clear * - hs1013941; omega)
      have l1013943 := L8 (0) (s 1 + q - 1) (by clear * - hs1013941; omega) (by clear * - hs1013941; omega)
      have A1013944 := loc2t (s 2 + q)
      have w1013945 := Wc (s 2) (s 2 + q) (by ring)
      have w1013946 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1013947 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs1013912 hs1013941; omega
      clear A1013944
      have l1013948 := L8 (0) (s 2 + q) (by clear * - hs1013947; omega) (by clear * - hs1013947; omega)
      have l1013949 := L8 (0) (s 2 + q - 1) (by clear * - hs1013947; omega) (by clear * - hs1013947; omega)
      have A1013950 := loc2t (s 3 + q)
      have w1013951 := Wc (s 3) (s 3 + q) (by ring)
      have w1013952 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013950 (by clear * - m1 m2 hs1013941; omega) (by clear * - m3 m4 m5 hs1013912; omega); clear * - j4 j5 p4 p5 p6 g4 g5 w1013911 l1013937 w1013951 hR; omega)
    ·
      have l1013953 := L0 (1) (s 6 + q) (by clear * - hs1013912; omega) (by clear * - hs1013912; omega)
      have l1013954 := L0 (1) (s 6 + q - 1) (by clear * - hs1013912; omega) (by clear * - hs1013912; omega)
      have A1013955 := loc2t (s 7 + q)
      have w1013956 := Wc (s 7) (s 7 + q) (by ring)
      have w1013957 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013955 (by clear * - m6 hs1013912; omega) (by clear * - m7 m8 hs1013900; omega); clear * - j6 j7 p7 g6 g7 w1013911 l1013954 w1013956 hR; omega)
  ·
    have l1013958 := L1 (1) (s 9 + q) (by clear * - hs1013900; omega) (by clear * - hs1013900; omega)
    have l1013959 := L1 (1) (s 9 + q - 1) (by clear * - hs1013900; omega) (by clear * - hs1013900; omega)
    exact sub1013960 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1013886 hs1013893 hs1013900

theorem sub1013889 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1013886 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1013884 := Wc (s 0) (s 0 + q) (by ring)
  have w1013885 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1013887 := L2 (0) (s 0 + q) (by clear * - hs1013886; omega) (by clear * - m2 hs1013886; omega)
  have l1013888 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1013886; omega) (by clear * - hs1013886; omega)
  have A1013890 := loc2u (s 2 - q)
  have w1013891 := Wc (s 2 - q) (s 2) (by ring)
  have w1013892 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs1013893 : s 2 - q = (s 0 + 0 * K) := by clear * - hs1013886; omega
  clear A1013890
  have l1013894 := L0 (0) (s 2 - q) (by clear * - hs1013886; omega) (by clear * - m0 hs1013886; omega)
  have l1013895 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1013886; omega) (by clear * - hs1013886; omega)
  exact sub1013896 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1013886 hs1013893

theorem sub1013882 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1013883 := loc2t (s 0 + q)
  have w1013884 := Wc (s 0) (s 0 + q) (by ring)
  have w1013885 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1013886 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1013883 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g7 g9 w1013885 hR; omega); (next => clear * - j1 p1 g1 w1013884 hR; omega); (next => clear * - j1 p1 g1 w1013884 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k8 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g7 g9 w1013884 w1013885 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1013884 w1013885 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1013884 w1013885 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k5 k8 p5 p6 p7 p8 p9 p0 g6 g7 g9 w1013884 w1013885 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 j9 k8 p6 p7 p8 p9 p0 g6 g7 g9 w1013884 w1013885 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1013884 w1013885 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1013884 w1013885 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1013884 w1013885 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 g1 g3 g6 g7 w1013884 w1013885 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1013885 hR; omega); (next => clear * - j9 p9 p0 g9 w1013885 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g7 g9 w1013884 hR; omega)
  clear A1013883
  rcases hs1013886 with hs1013886 | hs1013886 | hs1013886 | hs1013886
  ·
    have l1013887 := L2 (0) (s 0 + q) (by clear * - hs1013886; omega) (by clear * - m2 hs1013886; omega)
    have l1013888 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1013886; omega) (by clear * - hs1013886; omega)
    exact sub1013889 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1013886
  ·
    have l1014169 := L4 (0) (s 0 + q) (by clear * - hs1013886; omega) (by clear * - m4 hs1013886; omega)
    have l1014170 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1013886; omega) (by clear * - hs1013886; omega)
    have A1014171 := loc2u (s 0 - q)
    have w1014172 := Wc (s 0 - q) (s 0) (by ring)
    have w1014173 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1014174 : s 0 - q = (s 8 - 1 * K) := by have hR := rU_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014171 (by clear * - hq1 hs1013886; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k5 k8 p5 p6 p7 p8 p9 p0 g6 g7 g9 w1013884 l1014169 w1014173 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k8 p6 p7 p8 p9 p0 g6 g7 g9 w1013884 l1014169 w1014172 w1014173 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1013884 l1014169 w1014173 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1013884 l1014169 w1014173 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1014172 w1014173 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1014172 w1014173 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 g1 g3 g6 g7 w1014172 w1014173 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1014173 hR; omega); (next => clear * - j9 p9 p0 g9 w1014173 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g7 g9 w1014172 hR; omega)
    clear A1014171
    have l1014175 := L8 (-1) (s 0 - q) (by clear * - hs1014174; omega) (by clear * - m8 hs1014174; omega)
    have l1014176 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1014174; omega) (by clear * - hs1014174; omega)
    have A1014177 := loc2t (s 4 + q)
    have w1014178 := Wc (s 4) (s 4 + q) (by ring)
    have w1014179 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1014180 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014177 (by clear * - hA m0 m1 m2 m3 hs1013886 hs1014174; omega) (by clear * - m4 m5 m6 m7 hs1014174; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1013884 l1014169 w1014178 w1014179 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k5 k8 p5 p6 p7 p8 p9 p0 g6 g7 g9 w1013884 l1014169 w1014178 hR; omega)
    clear A1014177
    have l1014181 := L8 (0) (s 4 + q) (by clear * - hs1014180; omega) (by clear * - hs1014180; omega)
    have l1014182 := L8 (0) (s 4 + q - 1) (by clear * - hs1014180; omega) (by clear * - hs1014180; omega)
    have A1014183 := loc2t (s 5 + q)
    have w1014184 := Wc (s 5) (s 5 + q) (by ring)
    have w1014185 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014183 (by clear * - m4 hs1014180; omega) (by clear * - m5 m6 m7 hs1014174; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 w1013884 w1013885 l1014169 l1014170 w1014179 l1014182 w1014184 hR; omega); (next => clear * - j0 j5 p5 p0 g0 g5 w1013884 l1014169 w1014184 hR; omega); (next => clear * - j0 j5 p5 p0 g0 g5 w1013884 l1014169 w1014184 hR; omega))
  ·
    have l1014186 := L5 (0) (s 0 + q) (by clear * - hs1013886; omega) (by clear * - m5 hs1013886; omega)
    have l1014187 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1013886; omega) (by clear * - hs1013886; omega)
    have A1014188 := loc2u (s 0 - q)
    have w1014189 := Wc (s 0 - q) (s 0) (by ring)
    have w1014190 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1014191 : s 0 - q = (s 8 - 1 * K) := by have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014188 (by clear * - hq1 hs1013886; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j6 j7 j8 j9 k8 p6 p7 p8 p9 p0 g6 g7 g9 w1013884 l1014186 w1014190 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1014189 w1014190 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1014189 w1014190 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w1013884 l1014186 w1014189 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w1013884 l1014186 w1014189 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1014190 hR; omega); (next => clear * - j9 p9 p0 g9 w1014190 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k8 p6 p7 p8 p9 p0 g6 g7 g9 w1013884 l1014186 w1014189 hR; omega)
    clear A1014188
    have l1014192 := L8 (-1) (s 0 - q) (by clear * - hs1014191; omega) (by clear * - m8 hs1014191; omega)
    have l1014193 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1014191; omega) (by clear * - hs1014191; omega)
    have A1014194 := loc2t (s 5 + q)
    have w1014195 := Wc (s 5) (s 5 + q) (by ring)
    have w1014196 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1014197 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014194 (by clear * - hA m0 m1 m2 m3 m4 hs1013886 hs1014191; omega) (by clear * - hq1 hs1013886; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 p0 g6 g7 w1014190 l1014193 w1014195 hR; omega); (next => clear * - j6 j7 p6 p7 p0 g6 g7 w1014190 l1014193 w1014195 hR; omega)
    clear A1014194
    have l1014198 := L8 (0) (s 5 + q) (by clear * - hs1014197; omega) (by clear * - hs1014197; omega)
    have l1014199 := L8 (0) (s 5 + q - 1) (by clear * - hs1014197; omega) (by clear * - hs1014197; omega)
    have A1014200 := loc2t (s 8 + q)
    have w1014201 := Wc (s 8) (s 8 + q) (by ring)
    have w1014202 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1014203 : s 8 + q = (s 0 + 1 * K) := by clear * - hs1014191; omega
    clear A1014200
    have l1014204 := L0 (1) (s 8 + q) (by clear * - hs1014191; omega) (by clear * - m0 hs1014191; omega)
    have l1014205 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1014191; omega) (by clear * - hs1014191; omega)
    have A1014206 := loc2u (s 4 - q)
    have w1014207 := Wc (s 4 - q) (s 4) (by ring)
    have w1014208 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs1014209 : ((s 9 - 1 * K) < s 4 - q ∧ s 4 - q < (s 0 + 0 * K)) := by have hR := rU_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014206 (by clear * - m0 m1 m2 m3 hs1014203; omega) (by clear * - m4 hs1013886; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j5 p5 g4 g5 w1014195 l1014198 w1014208 hR; omega); (next => clear * - j4 j5 p5 g4 g5 w1014195 l1014198 w1014208 hR; omega); (next => clear * - hR; omega)
    clear A1014206
    have l1014210 := L9 (-1) (s 4 - q) (by clear * - hs1014209; omega) (by clear * - hs1014209; omega)
    have l1014211 := L9 (-1) (s 4 - q - 1) (by clear * - hs1014209; omega) (by clear * - hs1014209; omega)
    have A1014212 := loc2t (s 4 + q)
    have w1014213 := Wc (s 4) (s 4 + q) (by ring)
    have w1014214 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014212 (by clear * - hA hs1013886 hs1014191 hs1014197 hs1014209; omega) (by clear * - m4 hs1014197; omega); clear * - j4 j5 p5 g4 g5 w1014195 l1014198 w1014214 hR; omega)
  ·
    have l1014215 := L8 (0) (s 0 + q) (by clear * - hs1013886; omega) (by clear * - m8 hs1013886; omega)
    have l1014216 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1013886; omega) (by clear * - hs1013886; omega)
    have A1014217 := loc2t (s 5 + q)
    have w1014218 := Wc (s 5) (s 5 + q) (by ring)
    have w1014219 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1014220 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014217 (by clear * - m0 m1 m2 m3 m4 hs1013886; omega) (by clear * - hq1 m5 m6 m7 hs1013886; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 p0 g6 g7 w1013885 l1014216 w1014218 hR; omega); (next => clear * - j6 j7 p6 p7 p0 g6 g7 w1013885 l1014216 w1014218 hR; omega)
    clear A1014217
    have l1014221 := L8 (0) (s 5 + q) (by clear * - hs1014220; omega) (by clear * - hs1014220; omega)
    have l1014222 := L8 (0) (s 5 + q - 1) (by clear * - hs1014220; omega) (by clear * - hs1014220; omega)
    have A1014223 := loc2t (s 1 + q)
    have w1014224 := Wc (s 1) (s 1 + q) (by ring)
    have w1014225 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1014226 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs1013886 hs1014220; omega
    clear A1014223
    have l1014227 := L8 (0) (s 1 + q) (by clear * - hs1014226; omega) (by clear * - hs1014226; omega)
    have l1014228 := L8 (0) (s 1 + q - 1) (by clear * - hs1014226; omega) (by clear * - hs1014226; omega)
    have A1014229 := loc2t (s 2 + q)
    have w1014230 := Wc (s 2) (s 2 + q) (by ring)
    have w1014231 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1014232 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 hs1014220 hs1014226; omega
    clear A1014229
    have l1014233 := L8 (0) (s 2 + q) (by clear * - hs1014232; omega) (by clear * - hs1014232; omega)
    have l1014234 := L8 (0) (s 2 + q - 1) (by clear * - hs1014232; omega) (by clear * - hs1014232; omega)
    have A1014235 := loc2t (s 3 + q)
    have w1014236 := Wc (s 3) (s 3 + q) (by ring)
    have w1014237 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014235 (by clear * - m1 m2 hs1014226; omega) (by clear * - m3 m4 hs1014220; omega); clear * - j4 j5 p4 p5 g4 g5 w1014218 l1014221 w1014236 hR; omega)
theorem sub2007419 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2007420 := loc2t (s 0 + q)
  have w2007421 := Wc (s 0) (s 0 + q) (by ring)
  have w2007422 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2007423 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007420 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g7 g8 w2007422 hR; omega); (next => clear * - j1 p1 g1 w2007421 hR; omega); (next => clear * - j1 p1 g1 w2007421 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 k9 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g7 g8 w2007421 w2007422 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007421 w2007422 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007421 w2007422 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k5 k9 p5 p6 p7 p8 p9 p0 g6 g7 g8 w2007421 w2007422 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 j9 k9 p6 p7 p8 p9 p0 g6 g7 g8 w2007421 w2007422 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w2007421 w2007422 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2007421 w2007422 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w2007421 w2007422 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 g1 g3 g6 g7 w2007421 w2007422 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g6 g7 g8 w2007421 w2007422 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g6 g7 g8 w2007421 w2007422 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 g8 w2007421 w2007422 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g7 g8 w2007421 hR; omega)
  clear A2007420
  rcases hs2007423 with hs2007423 | hs2007423 | hs2007423
  ·
    have l2007424 := L2 (0) (s 0 + q) (by clear * - hs2007423; omega) (by clear * - m2 hs2007423; omega)
    have l2007425 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2007423; omega) (by clear * - hs2007423; omega)
    have A2007426 := loc2u (s 2 - q)
    have w2007427 := Wc (s 2 - q) (s 2) (by ring)
    have w2007428 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs2007429 : s 2 - q = (s 0 + 0 * K) := by clear * - hs2007423; omega
    clear A2007426
    have l2007430 := L0 (0) (s 2 - q) (by clear * - hs2007423; omega) (by clear * - m0 hs2007423; omega)
    have l2007431 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs2007423; omega) (by clear * - hs2007423; omega)
    have A2007432 := loc2t (s 9 + q)
    have w2007433 := Wc (s 9) (s 9 + q) (by ring)
    have w2007434 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs2007435 : ((s 9 + 0 * K) < s 9 + q ∧ s 9 + q < (s 0 + 1 * K)) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007432 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs2007423; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g7 g8 w2007433 w2007434 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g7 g8 w2007421 l2007424 w2007433 w2007434 hR; omega); (next => clear * - j0 j9 p0 g0 g9 w2007434 hR; omega); (next => clear * - hR; omega)
    clear A2007432
    rcases hs2007435 with hs2007435 | hs2007435
    ·
      have l2007436 := L9 (0) (s 9 + q) (by clear * - hs2007435; omega) (by clear * - hs2007435; omega)
      have l2007437 := L9 (0) (s 9 + q - 1) (by clear * - hs2007435; omega) (by clear * - hs2007435; omega)
      have A2007438 := loc2t (s 2 + q)
      have w2007439 := Wc (s 2) (s 2 + q) (by ring)
      have w2007440 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007438 (by clear * - hA hs2007423 hs2007435; omega) (by clear * - m2 m3 m4 m5 m6 m7 m8 hs2007435; omega); clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g7 g8 w2007421 l2007424 w2007434 l2007437 w2007439 hR; omega)
    ·
      have l2007441 := L1 (1) (s 9 + q) (by clear * - hs2007435; omega) (by clear * - hs2007435; omega)
      have l2007442 := L1 (1) (s 9 + q - 1) (by clear * - hs2007435; omega) (by clear * - hs2007435; omega)
      have A2007443 := loc2t (s 6 + q)
      have w2007444 := Wc (s 6) (s 6 + q) (by ring)
      have w2007445 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs2007446 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_14_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007443 (by clear * - hq1 hq2; omega) (by clear * - m6 m7 m8 hs2007435; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w2007445 hR; omega); (next => clear * - j6 g6 w2007445 hR; omega); (next => clear * - j6 j7 p7 g6 g7 w2007445 hR; omega); (next => clear * - j6 j7 p7 g6 g7 w2007445 hR; omega); (next => clear * - j6 j7 j8 p7 p8 g6 g7 g8 w2007445 hR; omega); (next => clear * - j6 j7 j8 p7 p8 g6 g7 g8 w2007445 hR; omega); (next => clear * - j7 j8 p7 p8 p9 p0 g7 g8 w2007422 l2007425 w2007434 l2007442 w2007444 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w2007444 w2007445 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w2007434 l2007442 w2007444 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w2007434 l2007442 w2007444 hR; omega)
      clear A2007443
      have l2007447 := L0 (1) (s 6 + q) (by clear * - hs2007446; omega) (by clear * - hs2007446; omega)
      have l2007448 := L0 (1) (s 6 + q - 1) (by clear * - hs2007446; omega) (by clear * - hs2007446; omega)
      have A2007449 := loc2t (s 7 + q)
      have w2007450 := Wc (s 7) (s 7 + q) (by ring)
      have w2007451 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs2007452 : s 7 + q = (s 1 + 1 * K) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007449 (by clear * - m6 hs2007446; omega) (by clear * - m7 m8 hs2007435; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 p7 g6 g7 w2007445 l2007448 w2007450 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p8 p9 g7 g8 w2007434 l2007442 w2007451 hR; omega)
      clear A2007449
      have l2007453 := L1 (1) (s 7 + q) (by clear * - hs2007452; omega) (by clear * - m7 m8 hs2007435; omega)
      have l2007454 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs2007446; omega) (by clear * - hs2007452; omega)
      have A2007455 := loc2t (s 1 + q)
      have w2007456 := Wc (s 1) (s 1 + q) (by ring)
      have w2007457 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2007458 : s 1 + q = (s 3 + 0 * K) := by have hR := rT_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007455 (by clear * - hs2007423 hs2007446; omega) (by clear * - hq1 hs2007452; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 j8 p7 p8 p9 g6 g7 g8 w2007421 l2007424 w2007434 l2007442 w2007445 l2007448 w2007456 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p1 p4 p5 p6 g4 g5 w2007445 l2007448 w2007457 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2007456 w2007457 hR; omega); (next => clear * - j6 j7 j8 p1 p7 p8 p9 g6 g7 g8 w2007434 l2007442 w2007445 l2007448 w2007456 w2007457 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2007456 w2007457 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w2007444 l2007447 w2007456 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w2007434 l2007442 w2007456 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w2007434 l2007442 w2007456 hR; omega)
      clear A2007455
      have l2007459 := L3 (0) (s 1 + q) (by clear * - hs2007458; omega) (by clear * - m3 hs2007458; omega)
      have l2007460 := L2 (0) (s 1 + q - 1) (by clear * - hs2007423 hs2007446; omega) (by clear * - hs2007458; omega)
      have A2007461 := loc2t (s 3 + q)
      have w2007462 := Wc (s 3) (s 3 + q) (by ring)
      have w2007463 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007461 (by clear * - hA m2 hs2007435 hs2007452 hs2007458; omega) (by clear * - m3 m4 m5 m6 hs2007452; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 p3 p7 g6 g7 w2007421 l2007424 w2007445 l2007448 w2007463 hR; omega); (next => clear * - j6 j7 p3 p7 g6 g7 w2007421 l2007424 w2007445 l2007448 w2007463 hR; omega); (next => clear * - j1 j8 p1 p3 p8 g1 g8 w2007421 l2007424 w2007450 l2007453 w2007463 hR; omega); (next => clear * - j1 j8 p1 p3 p8 g1 g8 w2007421 l2007424 w2007450 l2007453 w2007463 hR; omega); (next => clear * - j6 j7 j8 p3 p7 p8 p9 p0 g6 g7 g8 w2007421 w2007422 l2007424 l2007425 w2007434 l2007442 w2007445 l2007448 w2007463 hR; omega); (next => clear * - j1 j3 p1 p0 g1 g3 w2007422 l2007425 w2007462 w2007463 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2007445 l2007448 w2007462 hR; omega))
  ·
    have l2007464 := L4 (0) (s 0 + q) (by clear * - hs2007423; omega) (by clear * - m4 hs2007423; omega)
    have l2007465 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2007423; omega) (by clear * - hs2007423; omega)
    have A2007466 := loc2u (s 0 - q)
    have w2007467 := Wc (s 0 - q) (s 0) (by ring)
    have w2007468 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007466 (by clear * - hq1 hs2007423; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k5 k9 p5 p6 p7 p8 p9 p0 g6 g7 g8 w2007421 l2007464 w2007468 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k9 p6 p7 p8 p9 p0 g6 g7 g8 w2007421 l2007464 w2007467 w2007468 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2007421 l2007464 w2007468 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2007421 l2007464 w2007468 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2007467 w2007468 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w2007467 w2007468 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 g1 g3 g6 g7 w2007467 w2007468 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k5 p5 p6 p7 p8 g6 g7 g8 w2007421 l2007464 w2007467 w2007468 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k5 p5 p6 p7 p8 g6 g7 g8 w2007421 l2007464 w2007467 w2007468 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 g8 w2007467 w2007468 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g7 g8 w2007467 hR; omega))
  ·
    have l2007469 := L5 (0) (s 0 + q) (by clear * - hs2007423; omega) (by clear * - m5 hs2007423; omega)
    have l2007470 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs2007423; omega) (by clear * - hs2007423; omega)
    have A2007471 := loc2t (s 5 + q)
    have w2007472 := Wc (s 5) (s 5 + q) (by ring)
    have w2007473 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2007474 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007471 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2007423; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 p6 g6 w2007472 hR; omega); (next => clear * - j6 p6 g6 w2007472 hR; omega); (next => clear * - j5 j7 p7 g5 g7 w2007472 w2007473 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w2007472 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w2007472 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w2007472 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 p0 g6 g7 g8 w2007422 l2007470 w2007472 w2007473 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k9 p6 p7 p8 p9 p0 g6 g7 g8 w2007421 l2007469 w2007472 hR; omega)
    clear A2007471
    have l2007475 := L5 (0) (s 5 + q) (by clear * - hs2007474; omega) (by clear * - hs2007474; omega)
    have l2007476 := L5 (0) (s 5 + q - 1) (by clear * - hs2007474; omega) (by clear * - hs2007474; omega)
    have A2007477 := loc2t (s 1 + q)
    have w2007478 := Wc (s 1) (s 1 + q) (by ring)
    have w2007479 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2007480 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs2007423 hs2007474; omega
    clear A2007477
    have l2007481 := L5 (0) (s 1 + q) (by clear * - hs2007480; omega) (by clear * - hs2007480; omega)
    have l2007482 := L5 (0) (s 1 + q - 1) (by clear * - hs2007480; omega) (by clear * - hs2007480; omega)
    have A2007483 := loc2t (s 2 + q)
    have w2007484 := Wc (s 2) (s 2 + q) (by ring)
    have w2007485 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2007486 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs2007423 hs2007474; omega
    clear A2007483
    have l2007487 := L5 (0) (s 2 + q) (by clear * - hs2007486; omega) (by clear * - hs2007486; omega)
    have l2007488 := L5 (0) (s 2 + q - 1) (by clear * - hs2007486; omega) (by clear * - hs2007486; omega)
    have A2007489 := loc2t (s 3 + q)
    have w2007490 := Wc (s 3) (s 3 + q) (by ring)
    have w2007491 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007489 (by clear * - m1 m2 hs2007480; omega) (by clear * - m3 m4 hs2007474; omega); clear * - j4 j5 p4 p5 g4 g5 w2007490 hR; omega)
theorem sub3006355 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3006356 := loc2t (s 0 + q)
  have w3006357 := Wc (s 0) (s 0 + q) (by ring)
  have w3006358 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3006359 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006356 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g7 g8 g9 w3006358 hR; omega); (next => clear * - j1 p1 g1 w3006357 hR; omega); (next => clear * - j1 p1 g1 w3006357 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k5 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g7 g8 g9 w3006357 w3006358 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3006357 w3006358 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3006357 w3006358 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k5 p5 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3006357 w3006358 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 j8 j9 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3006358 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3006357 w3006358 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3006358 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3006357 w3006358 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 g1 g3 g6 g7 w3006357 w3006358 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g6 g7 g8 w3006357 w3006358 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g6 g7 g8 w3006357 w3006358 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 g8 w3006357 w3006358 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g6 g7 g8 g9 w3006357 hR; omega)
  clear A3006356
  rcases hs3006359 with hs3006359 | hs3006359 | hs3006359
  ·
    have l3006360 := L2 (0) (s 0 + q) (by clear * - hs3006359; omega) (by clear * - m2 hs3006359; omega)
    have l3006361 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3006359; omega) (by clear * - hs3006359; omega)
    have A3006362 := loc2t (s 6 + q)
    have w3006363 := Wc (s 6) (s 6 + q) (by ring)
    have w3006364 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3006365 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_14_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006362 (by clear * - hq1 hq2; omega) (by clear * - m6 m7 m8 m9 hlast hs3006359; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w3006364 hR; omega); (next => clear * - j6 g6 w3006364 hR; omega); (next => clear * - j7 p7 g7 w3006363 hR; omega); (next => clear * - j6 j7 p7 g6 g7 w3006364 hR; omega); (next => clear * - j6 j7 j8 p7 p8 g6 g7 g8 w3006364 hR; omega); (next => clear * - j6 j7 j8 p7 p8 g6 g7 g8 w3006364 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w3006363 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w3006363 w3006364 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3006358 l3006361 w3006363 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3006358 l3006361 w3006363 hR; omega)
    clear A3006362
    have l3006366 := L0 (1) (s 6 + q) (by clear * - hs3006365; omega) (by clear * - hs3006365; omega)
    have l3006367 := L0 (1) (s 6 + q - 1) (by clear * - hs3006365; omega) (by clear * - hs3006365; omega)
    have A3006368 := loc2t (s 1 + q)
    have w3006369 := Wc (s 1) (s 1 + q) (by ring)
    have w3006370 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3006371 : s 1 + q = (s 3 + 0 * K) := by have hR := rT_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006368 (by clear * - hs3006359 hs3006365; omega) (by clear * - hq1 m1 hs3006359; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 j8 j9 p7 p8 p9 p0 g6 g7 g8 g9 w3006357 w3006358 l3006360 l3006361 w3006364 l3006367 w3006369 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p1 p4 p5 p6 g4 g5 w3006364 l3006367 w3006370 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w3006369 w3006370 hR; omega); (next => clear * - j7 j8 j9 p1 p7 p8 p9 p0 g7 g8 g9 w3006358 l3006361 w3006363 l3006366 w3006369 w3006370 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w3006369 w3006370 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w3006363 l3006366 w3006369 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3006358 l3006361 w3006369 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3006358 l3006361 w3006369 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3006358 l3006361 w3006369 hR; omega); (next => clear * - j6 j7 p1 p7 g6 g7 w3006364 l3006367 w3006370 hR; omega); (next => clear * - j6 j7 p1 p7 g6 g7 w3006364 l3006367 w3006370 hR; omega); (next => clear * - j7 j8 p1 p7 p8 g7 g8 w3006363 l3006366 w3006370 hR; omega); (next => clear * - j7 j8 p1 p7 p8 g7 g8 w3006363 l3006366 w3006370 hR; omega); (next => clear * - j6 j7 j8 j9 p1 p7 p8 p9 g6 g7 g8 g9 w3006364 l3006367 w3006370 hR; omega)
    clear A3006368
    have l3006372 := L3 (0) (s 1 + q) (by clear * - hs3006371; omega) (by clear * - m3 hs3006371; omega)
    have l3006373 := L2 (0) (s 1 + q - 1) (by clear * - hs3006359 hs3006365; omega) (by clear * - hs3006371; omega)
    have A3006374 := loc2t (s 3 + q)
    have w3006375 := Wc (s 3) (s 3 + q) (by ring)
    have w3006376 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3006377 : s 3 + q = (s 7 + 0 * K) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006374 (by clear * - hA m6 m7 m8 m9 hlast hs3006365 hs3006371; omega) (by clear * - m3 m4 m5 hs3006365; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3006358 l3006361 w3006369 l3006372 w3006375 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p3 p7 g6 g7 w3006357 l3006360 w3006364 l3006367 w3006376 hR; omega); (next => clear * - j6 j7 p3 p7 g6 g7 w3006357 l3006360 w3006364 l3006367 w3006376 hR; omega); (next => clear * - j7 j8 p3 p7 p8 g7 g8 w3006357 l3006360 w3006363 l3006366 w3006376 hR; omega); (next => clear * - j7 j8 p3 p7 p8 g7 g8 w3006357 l3006360 w3006363 l3006366 w3006376 hR; omega); (next => clear * - j7 j8 j9 p3 p7 p8 p9 g7 g8 g9 w3006357 l3006360 w3006363 l3006366 w3006376 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w3006375 w3006376 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3006364 l3006367 w3006375 hR; omega)
    clear A3006374
    have l3006378 := L7 (0) (s 3 + q) (by clear * - hs3006377; omega) (by clear * - m7 hs3006377; omega)
    have l3006379 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs3006377; omega) (by clear * - hs3006377; omega)
    have A3006380 := loc2t (s 2 + q)
    have w3006381 := Wc (s 2) (s 2 + q) (by ring)
    have w3006382 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006380 (by clear * - hA m7 m8 m9 hlast hs3006359 hs3006365 hs3006371 hs3006377; omega) (by clear * - hs3006359 hs3006365 hs3006371 hs3006377; omega); clear * - j3 j8 j9 p2 p8 p9 p0 g3 g8 g9 w3006358 l3006361 w3006375 w3006376 l3006378 l3006379 w3006382 hR; omega)
  ·
    have l3006383 := L4 (0) (s 0 + q) (by clear * - hs3006359; omega) (by clear * - m4 hs3006359; omega)
    have l3006384 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006359; omega) (by clear * - hs3006359; omega)
    have A3006385 := loc2t (s 4 + q)
    have w3006386 := Wc (s 4) (s 4 + q) (by ring)
    have w3006387 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006385 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3006359; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k5 p4 p5 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3006357 w3006358 l3006383 l3006384 w3006387 hR; omega); (next => clear * - j6 j7 j8 j9 p4 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3006358 l3006384 w3006386 w3006387 hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 w3006357 w3006358 l3006383 l3006384 w3006387 hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 w3006357 w3006358 l3006383 l3006384 w3006387 hR; omega); (next => clear * - j7 j8 j9 p4 p7 p8 p9 p0 g7 g8 g9 w3006358 l3006384 w3006387 hR; omega); (next => clear * - j0 j5 j6 j7 k5 p4 p5 p6 p7 g6 g7 w3006357 w3006358 l3006383 l3006384 w3006386 w3006387 hR; omega); (next => clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006358 l3006384 w3006387 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k5 p4 p5 p6 p7 p8 g6 g7 g8 w3006357 w3006358 l3006383 l3006384 w3006386 w3006387 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k5 p4 p5 p6 p7 p8 g6 g7 g8 w3006357 w3006358 l3006383 l3006384 w3006386 w3006387 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k5 p4 p5 p6 p7 p8 p0 g6 g7 g8 w3006357 w3006358 l3006383 l3006384 w3006386 w3006387 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k5 p5 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3006357 l3006383 w3006386 hR; omega))
  ·
    have l3006388 := L5 (0) (s 0 + q) (by clear * - hs3006359; omega) (by clear * - m5 hs3006359; omega)
    have l3006389 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3006359; omega) (by clear * - hs3006359; omega)
    have A3006390 := loc2t (s 4 + q)
    have w3006391 := Wc (s 4) (s 4 + q) (by ring)
    have w3006392 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3006393 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006390 (by clear * - m0 m1 m2 m3 hs3006359; omega) (by clear * - hq1 m4 hs3006359; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p5 g4 g5 w3006392 hR; omega); (next => clear * - j4 j5 p5 g4 g5 w3006392 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3006358 l3006389 w3006391 hR; omega); (next => clear * - j4 j7 p7 g4 g7 w3006391 w3006392 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3006358 l3006389 w3006391 hR; omega); (next => clear * - j4 j8 p8 g4 g8 w3006391 w3006392 hR; omega); (next => clear * - j4 j9 p9 p0 g4 g9 w3006358 l3006389 w3006392 hR; omega); (next => clear * - j4 j9 p9 p0 g4 g9 w3006358 l3006389 w3006392 hR; omega); (next => clear * - hR; omega)
    clear A3006390
    have l3006394 := L9 (0) (s 4 + q) (by clear * - hs3006393; omega) (by clear * - hs3006393; omega)
    have l3006395 := L9 (0) (s 4 + q - 1) (by clear * - hs3006393; omega) (by clear * - hs3006393; omega)
    have A3006396 := loc2t (s 5 + q)
    have w3006397 := Wc (s 5) (s 5 + q) (by ring)
    have w3006398 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006396 (by clear * - m4 hs3006393; omega) (by clear * - hq1 hs3006359; omega); clear * - j4 j5 p5 g4 g5 w3006392 l3006395 w3006397 hR; omega)
theorem sub3206 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3207 := loc2t (s 1 + q)
  have w3208 := Wc (s 1) (s 1 + q) (by ring)
  have w3209 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs3210 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by have hR := rT_4_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3207 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w3209 hR; omega); (next => clear * - j1 g1 w3209 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p4 g1 g4 w3208 w3209 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 g8 g9 w3209 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w3208 w3209 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g8 g9 w3209 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w3208 w3209 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w3209 hR; omega); (next => clear * - j1 j8 p8 g1 g8 w3208 w3209 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w3209 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w3209 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w3208 hR; omega); (next => clear * - j1 p1 g1 w3208 hR; omega)
  clear A3207
  rcases hs3210 with hs3210 | hs3210 | hs3210 | hs3210 | hs3210 | hs3210
  ·
    have l3211 := L2 (0) (s 1 + q) (by clear * - hs3210; omega) (by clear * - hs3210; omega)
    have l3212 := L2 (0) (s 1 + q - 1) (by clear * - hs3210; omega) (by clear * - hs3210; omega)
    have A3213 := loc2t (s 5 + q)
    have w3214 := Wc (s 5) (s 5 + q) (by ring)
    have w3215 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3216 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) := by have hR := rT_12_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3213 (by clear * - hq1 hq2; omega) (by clear * - m0 m5 m6 m7 m8 m9 hlast hs3210; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w3215 hR; omega); (next => clear * - j5 g5 w3215 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j7 p7 g5 g7 w3214 w3215 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w3214 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w3214 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w3214 hR; omega); (next => clear * - j6 j7 j8 j9 p6 p7 p8 p9 g6 g7 g8 g9 w3214 hR; omega); (next => clear * - j6 j7 j8 j9 p6 p7 p8 p9 g6 g7 g8 g9 w3214 hR; omega); (next => clear * - j0 j5 p0 g0 g5 w3214 w3215 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j6 j7 j8 j9 k4 p1 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 g8 g9 w3208 l3211 w3214 hR; omega); (next => clear * - j0 j6 j7 j8 j9 p1 p6 p7 p8 p9 p0 g0 g6 g7 g8 g9 w3208 w3209 l3211 l3212 w3214 hR; omega); (next => clear * - j0 j6 j7 j8 j9 p1 p6 p7 p8 p9 p0 g0 g6 g7 g8 g9 w3208 w3209 l3211 l3212 w3214 hR; omega); (next => clear * - j1 j5 g1 g5 w3209 l3212 w3214 w3215 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 p1 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 g8 g9 w3209 l3212 w3214 hR; omega)
    clear A3213
    have l3217 := L6 (0) (s 5 + q) (by clear * - hs3216; omega) (by clear * - hs3216; omega)
    have l3218 := L6 (0) (s 5 + q - 1) (by clear * - hs3216; omega) (by clear * - hs3216; omega)
    have A3219 := loc2t (s 2 + q)
    have w3220 := Wc (s 2) (s 2 + q) (by ring)
    have w3221 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3222 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by have hR := rT_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3219 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 hs3210 hs3216; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w3220 hR; omega); (next => clear * - j3 p3 g3 w3220 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p5 p7 p8 p9 p0 g0 g7 g8 g9 w3209 l3212 w3215 l3218 w3220 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p2 p5 p7 p8 p9 p0 g0 g7 g8 g9 w3208 w3209 l3211 l3212 w3215 l3218 w3221 hR; omega); (next => clear * - j1 j5 p2 p5 g1 g5 w3209 l3212 w3220 w3221 hR; omega); (next => clear * - j0 j3 j4 j5 j7 j8 j9 k4 p1 p3 p4 p5 p7 p8 p9 p0 g3 g5 g7 g8 g9 w3209 l3212 w3215 l3218 w3220 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g8 g9 w3209 l3212 w3220 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p2 p7 p8 p9 p0 g0 g7 g8 g9 w3208 w3209 l3211 l3212 w3221 hR; omega)
    clear A3219
    have l3223 := L2 (0) (s 2 + q) (by clear * - hs3222; omega) (by clear * - hs3222; omega)
    have l3224 := L2 (0) (s 2 + q - 1) (by clear * - hs3222; omega) (by clear * - hs3222; omega)
    have A3225 := loc2t (s 0 + q)
    have w3226 := Wc (s 0) (s 0 + q) (by ring)
    have w3227 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3228 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m4 m7 m8 m9 hlast hs3216 hs3222; omega
    clear A3225
    have l3229 := L2 (0) (s 0 + q) (by clear * - hs3228; omega) (by clear * - hs3228; omega)
    have l3230 := L2 (0) (s 0 + q - 1) (by clear * - hs3228; omega) (by clear * - hs3228; omega)
    have A3231 := loc2t (s 3 + q)
    have w3232 := Wc (s 3) (s 3 + q) (by ring)
    have w3233 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3231 (by clear * - hA m0 m1 m7 m8 m9 hlast hs3216 hs3222; omega) (by clear * - m3 m4 hs3216; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j5 k4 p1 p4 p5 g3 g5 w3209 l3212 w3227 l3230 w3233 hR; omega); (next => clear * - j3 j5 g3 g5 w3215 l3218 w3232 w3233 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p3 p7 p8 p9 p0 g0 g7 g8 g9 w3209 l3212 w3233 hR; omega))
  ·
    have l3234 := L3 (0) (s 1 + q) (by clear * - hs3210; omega) (by clear * - m3 hs3210; omega)
    have l3235 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs3210; omega) (by clear * - hs3210; omega)
    have A3236 := loc2t (s 5 + q)
    have w3237 := Wc (s 5) (s 5 + q) (by ring)
    have w3238 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_12_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3236 (by clear * - hq1 hq2; omega) (by clear * - m0 m5 m6 m7 m8 m9 hlast hs3210; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w3238 hR; omega); (next => clear * - j5 g5 w3238 hR; omega); (next => clear * - j0 j2 j4 j7 j8 j9 k2 p1 p2 p4 p5 p7 p8 p9 p0 g4 g7 g8 g9 w3208 w3209 l3234 l3235 w3238 hR; omega); (next => clear * - j5 j7 p7 g5 g7 w3237 w3238 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w3237 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w3237 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w3237 hR; omega); (next => clear * - j6 j7 j8 j9 p6 p7 p8 p9 g6 g7 g8 g9 w3237 hR; omega); (next => clear * - j6 j7 j8 j9 p6 p7 p8 p9 g6 g7 g8 g9 w3237 hR; omega); (next => clear * - j0 j5 p0 g0 g5 w3237 w3238 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 g8 g9 w3237 hR; omega); (next => clear * - j0 j2 j6 j7 j8 j9 k2 p1 p2 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3209 l3235 w3237 hR; omega); (next => clear * - j0 j2 j6 j7 j8 j9 k2 p1 p2 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3209 l3235 w3237 hR; omega); (next => clear * - j1 j5 g1 g5 w3209 l3235 w3237 w3238 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 p1 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 g8 g9 w3209 l3235 w3237 hR; omega))
  ·
    have l3239 := L3 (0) (s 1 + q) (by clear * - hs3210; omega) (by clear * - hs3210; omega)
    have l3240 := L3 (0) (s 1 + q - 1) (by clear * - hs3210; omega) (by clear * - hs3210; omega)
    have A3241 := loc2t (s 0 + q)
    have w3242 := Wc (s 0) (s 0 + q) (by ring)
    have w3243 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3244 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_2_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3241 (by clear * - hq1 hq2; omega) (by clear * - m0 hs3210; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p2 p3 g1 g3 w3209 l3240 w3243 hR; omega); (next => clear * - j1 p1 g1 w3242 hR; omega); (next => clear * - j1 p1 g1 w3242 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 p1 p3 g0 g3 w3209 l3240 w3243 hR; omega); (next => clear * - j0 j3 p1 p3 g0 g3 w3209 l3240 w3243 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3209 l3240 w3243 hR; omega)
    clear A3241
    have l3245 := L2 (0) (s 0 + q) (by clear * - hs3244; omega) (by clear * - m2 hs3244; omega)
    have l3246 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3244; omega) (by clear * - hs3244; omega)
    have A3247 := loc2t (s 2 + q)
    have w3248 := Wc (s 2) (s 2 + q) (by ring)
    have w3249 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3250 : s 2 + q = (s 4 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3247 (by clear * - m1 hs3210; omega) (by clear * - hq1 hs3244; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 p3 g3 w3248 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p2 p3 g1 g3 w3209 l3240 w3248 w3249 hR; omega); (next => clear * - j1 j4 p2 p4 g1 g4 w3209 l3240 w3249 hR; omega); (next => clear * - j1 j3 p2 p3 g1 g3 w3209 l3240 w3248 w3249 hR; omega); (next => clear * - j0 j1 j2 j3 j7 j8 j9 k2 p1 p2 p3 p7 p8 p9 p0 g1 g3 g7 g8 g9 w3209 l3240 w3248 hR; omega); (next => clear * - j1 j3 p2 p3 g1 g3 w3209 l3240 w3248 w3249 hR; omega); (next => clear * - j0 j1 j2 j3 j8 j9 k2 p1 p2 p3 p8 p9 p0 g1 g3 g8 g9 w3209 l3240 w3248 hR; omega); (next => clear * - j1 j3 p2 p3 g1 g3 w3209 l3240 w3248 w3249 hR; omega); (next => clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p9 p0 g1 g3 g9 w3209 l3240 w3248 hR; omega); (next => clear * - j1 j3 p2 p3 g1 g3 w3209 l3240 w3248 w3249 hR; omega); (next => clear * - j0 j3 p1 p3 p0 g0 g3 w3209 l3240 w3248 hR; omega); (next => clear * - j0 j3 p1 p3 p0 g0 g3 w3209 l3240 w3248 hR; omega)
    clear A3247
    have l3251 := L4 (0) (s 2 + q) (by clear * - hs3250; omega) (by clear * - m4 hs3250; omega)
    have l3252 := L3 (0) (s 2 + q - 1) (by clear * - m1 hs3210; omega) (by clear * - hs3250; omega)
    have A3253 := loc2t (s 4 + q)
    have w3254 := Wc (s 4) (s 4 + q) (by ring)
    have w3255 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3256 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3253 (by clear * - hA m4 m5 m6 m7 m8 m9 hlast hs3244 hs3250; omega) (by clear * - m4 m5 m6 m7 m8 m9 hlast hs3244; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j3 p3 g1 g3 w3209 l3240 w3248 l3251 w3254 hR; omega); (next => clear * - j1 j3 p3 g1 g3 w3209 l3240 w3248 l3251 w3254 hR; omega)
    clear A3253
    have l3257 := L0 (1) (s 4 + q) (by clear * - hs3256; omega) (by clear * - hs3256; omega)
    have l3258 := L0 (1) (s 4 + q - 1) (by clear * - hs3256; omega) (by clear * - hs3256; omega)
    have A3259 := loc2t (s 5 + q)
    have w3260 := Wc (s 5) (s 5 + q) (by ring)
    have w3261 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3259 (by clear * - m4 hs3256; omega) (by clear * - m5 m6 m7 m8 m9 hlast hs3244; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j6 j7 j8 j9 p6 p7 p8 p9 p0 g0 g6 g7 g8 g9 w3260 hR; omega); (next => clear * - j0 j2 j3 j6 j7 j8 j9 k2 p1 p2 p3 p6 p7 p8 p9 p0 g3 g6 g7 g8 g9 w3209 l3240 w3260 hR; omega); (next => clear * - j1 j3 p3 p5 g1 g3 w3209 l3240 w3248 l3251 w3261 hR; omega))
  ·
    have l3262 := L4 (0) (s 1 + q) (by clear * - hs3210; omega) (by clear * - hs3210; omega)
    have l3263 := L4 (0) (s 1 + q - 1) (by clear * - hs3210; omega) (by clear * - hs3210; omega)
    have A3264 := loc2t (s 5 + q)
    have w3265 := Wc (s 5) (s 5 + q) (by ring)
    have w3266 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_12_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3264 (by clear * - hq1 hq2; omega) (by clear * - m0 m5 m6 m7 m8 m9 hlast hs3210; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w3266 hR; omega); (next => clear * - j5 g5 w3266 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p5 p7 p8 p9 p0 g0 g7 g8 g9 w3209 l3263 w3266 hR; omega); (next => clear * - j5 j7 p7 g5 g7 w3265 w3266 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w3265 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w3265 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w3265 hR; omega); (next => clear * - j6 j7 j8 j9 p6 p7 p8 p9 g6 g7 g8 g9 w3265 hR; omega); (next => clear * - j6 j7 j8 j9 p6 p7 p8 p9 g6 g7 g8 g9 w3265 hR; omega); (next => clear * - j0 j5 p0 g0 g5 w3265 w3266 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w3208 l3262 w3265 hR; omega); (next => clear * - j0 j6 j7 j8 j9 p1 p6 p7 p8 p9 p0 g0 g6 g7 g8 g9 w3208 w3209 l3262 l3263 w3265 hR; omega); (next => clear * - j0 j6 j7 j8 j9 p1 p6 p7 p8 p9 p0 g0 g6 g7 g8 g9 w3208 w3209 l3262 l3263 w3265 hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w3208 l3262 w3265 hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w3208 l3262 w3265 hR; omega); (next => clear * - j0 j4 j6 j7 j8 j9 k4 p1 p4 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3209 l3263 w3265 hR; omega); (next => clear * - j0 j6 j7 j8 j9 p1 p5 p6 p7 p8 p9 p0 g0 g6 g7 g8 g9 w3209 l3263 w3265 w3266 hR; omega); (next => clear * - j5 p5 g5 w3265 hR; omega); (next => clear * - j5 p5 g5 w3265 hR; omega))
  ·
    have l3267 := L5 (0) (s 1 + q) (by clear * - hs3210; omega) (by clear * - m5 hs3210; omega)
    have l3268 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs3210; omega) (by clear * - hs3210; omega)
    have A3269 := loc2t (s 0 + q)
    have w3270 := Wc (s 0) (s 0 + q) (by ring)
    have w3271 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3272 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_2_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3269 (by clear * - hq1 hq2; omega) (by clear * - m0 hs3210; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j4 j6 j7 j8 j9 k2 k4 p1 p2 p3 p4 p6 p7 p8 p9 p0 g3 g6 g7 g8 g9 w3208 w3209 l3267 l3268 w3271 hR; omega); (next => clear * - j1 p1 g1 w3270 hR; omega); (next => clear * - j1 p1 g1 w3270 hR; omega); (next => clear * - j6 j7 j8 j9 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3208 l3267 w3271 hR; omega); (next => clear * - j0 j2 j6 j7 j8 j9 k2 p2 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3208 l3267 w3270 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3270 w3271 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3270 w3271 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j4 j6 j7 j8 j9 k2 k4 p1 p2 p3 p4 p6 p7 p8 p9 p0 g3 g6 g7 g8 g9 w3208 w3209 l3267 l3268 w3271 hR; omega)
    clear A3269
    have l3273 := L4 (0) (s 0 + q) (by clear * - hs3272; omega) (by clear * - m0 hs3210; omega)
    have l3274 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3272; omega) (by clear * - hs3272; omega)
    have A3275 := loc2t (s 2 + q)
    have w3276 := Wc (s 2) (s 2 + q) (by ring)
    have w3277 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3275 (by clear * - m1 hs3210; omega) (by clear * - hq1 m2 m3 hs3272; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j6 j7 j8 j9 p3 p6 p7 p8 p9 p0 g3 g6 g7 g8 g9 w3271 l3274 w3276 hR; omega); (next => clear * - j3 j7 j8 j9 p3 p7 p8 p9 p0 g3 g7 g8 g9 w3271 l3274 w3276 hR; omega); (next => clear * - j3 j7 j8 j9 p3 p7 p8 p9 p0 g3 g7 g8 g9 w3271 l3274 w3276 hR; omega); (next => clear * - j3 j8 j9 p3 p8 p9 p0 g3 g8 g9 w3271 l3274 w3276 hR; omega); (next => clear * - j6 j7 p2 p6 p7 g6 g7 w3208 l3267 w3277 hR; omega); (next => clear * - j6 j7 p2 p6 p7 g6 g7 w3208 l3267 w3277 hR; omega); (next => clear * - j6 j7 j8 p2 p6 p7 p8 g6 g7 g8 w3208 l3267 w3277 hR; omega); (next => clear * - j6 j7 j8 p2 p6 p7 p8 g6 g7 g8 w3208 l3267 w3277 hR; omega); (next => clear * - j6 j7 j8 j9 p2 p6 p7 p8 p9 g6 g7 g8 g9 w3208 l3267 w3277 hR; omega))
  ·
    have l3278 := L9 (0) (s 1 + q) (by clear * - hs3210; omega) (by clear * - hs3210; omega)
    have l3279 := L9 (0) (s 1 + q - 1) (by clear * - hs3210; omega) (by clear * - hs3210; omega)
    have A3280 := loc2t (s 3 + q)
    have w3281 := Wc (s 3) (s 3 + q) (by ring)
    have w3282 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3283 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3280 (by clear * - m1 m2 hs3210; omega) (by clear * - hq1 m3 m4 m5 m6 m7 m8 hs3210; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j3 p0 g0 g3 w3281 w3282 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p2 p3 p0 g1 g3 w3209 l3279 w3281 hR; omega)
    clear A3280
    have l3284 := L9 (0) (s 3 + q) (by clear * - hs3283; omega) (by clear * - hs3283; omega)
    have l3285 := L9 (0) (s 3 + q - 1) (by clear * - hs3283; omega) (by clear * - hs3283; omega)
    have A3286 := loc2t (s 2 + q)
    have w3287 := Wc (s 2) (s 2 + q) (by ring)
    have w3288 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3289 : ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - m1 m2 hs3210 hs3283; omega
    clear A3286
    have l3290 := L9 (0) (s 2 + q) (by clear * - hs3289; omega) (by clear * - hs3289; omega)
    have l3291 := L9 (0) (s 2 + q - 1) (by clear * - hs3289; omega) (by clear * - hs3289; omega)
    have A3292 := loc2t (s 5 + q)
    have w3293 := Wc (s 5) (s 5 + q) (by ring)
    have w3294 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3292 (by clear * - m1 m2 m3 m4 hs3210; omega) (by clear * - hq1 m5 m6 m7 m8 hs3210; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 j8 j9 p6 p7 p8 p9 g6 g7 g8 g9 w3293 hR; omega); (next => clear * - j0 j5 p0 g0 g5 w3293 w3294 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p4 p5 p0 g3 g5 w3282 l3285 w3293 hR; omega))
theorem sub1014284 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014242 : s 5 + q = (s 9 + 0 * K))
    (hs1014260 : s 9 - q = (s 5 + 0 * K))
    (hs1014267 : s 9 + q = (s 1 + 1 * K))
    (hs1014274 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)))
    (hs1014281 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014240 := Wc (s 5) (s 5 + q) (by ring)
  have w1014241 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1014254 := L9 (0) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - m9 hlast hs1014242; omega)
  have l1014255 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs1014242; omega) (by clear * - hs1014242; omega)
  have w1014258 := Wc (s 9 - q) (s 9) (by ring)
  have w1014259 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1014261 := L5 (0) (s 9 - q) (by clear * - hs1014242; omega) (by clear * - m5 hs1014242; omega)
  have l1014262 := L4 (0) (s 9 - q - 1) (by clear * - m4 hs1014242; omega) (by clear * - hs1014242; omega)
  have w1014265 := Wc (s 9) (s 9 + q) (by ring)
  have w1014266 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1014268 := L1 (1) (s 9 + q) (by clear * - hs1014267; omega) (by clear * - m1 hs1014267; omega)
  have l1014269 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1014267; omega) (by clear * - hs1014267; omega)
  have w1014272 := Wc (s 1) (s 1 + q) (by ring)
  have w1014273 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l1014275 := L7 (0) (s 1 + q) (by clear * - hs1014274; omega) (by clear * - hs1014274; omega)
  have l1014276 := L7 (0) (s 1 + q - 1) (by clear * - hs1014274; omega) (by clear * - hs1014274; omega)
  have w1014279 := Wc (s 6) (s 6 + q) (by ring)
  have w1014280 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1014282 := L9 (0) (s 6 + q) (by clear * - hs1014281; omega) (by clear * - hs1014281; omega)
  have l1014283 := L9 (0) (s 6 + q - 1) (by clear * - hs1014281; omega) (by clear * - hs1014281; omega)
  have A1014285 := loc2t (s 7 + q)
  have w1014286 := Wc (s 7) (s 7 + q) (by ring)
  have w1014287 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1014288 : s 7 + q = (s 0 + 1 * K) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014285 (by clear * - m6 hs1014281; omega) (by clear * - hq1 hs1014274; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 p6 p7 g6 g7 w1014240 l1014254 w1014286 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p1 g1 g7 w1014272 l1014275 w1014287 hR; omega)
  clear A1014285
  have l1014289 := L0 (1) (s 7 + q) (by clear * - hs1014288; omega) (by clear * - hq1 hs1014274; omega)
  have l1014290 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs1014288; omega) (by clear * - hs1014288; omega)
  have A1014291 := loc2t (s 8 + q)
  have w1014292 := Wc (s 8) (s 8 + q) (by ring)
  have w1014293 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs1014294 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by clear * - m8 hs1014267 hs1014274 hs1014288; omega
  clear A1014291
  have l1014295 := L0 (1) (s 8 + q) (by clear * - hs1014294; omega) (by clear * - hs1014294; omega)
  have l1014296 := L0 (1) (s 8 + q - 1) (by clear * - hs1014294; omega) (by clear * - hs1014294; omega)
  have A1014297 := loc2u (s 0 - q)
  have w1014298 := Wc (s 0 - q) (s 0) (by ring)
  have w1014299 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs1014300 : s 0 - q = (s 7 - 1 * K) := by clear * - hs1014288; omega
  clear A1014297
  have l1014301 := L7 (-1) (s 0 - q) (by clear * - hs1014300; omega) (by clear * - hs1014294; omega)
  have l1014302 := L6 (-1) (s 0 - q - 1) (by clear * - hs1014281; omega) (by clear * - hs1014288; omega)
  have A1014303 := loc2u (s 1 - q)
  have w1014304 := Wc (s 1 - q) (s 1) (by ring)
  have w1014305 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs1014306 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1014267; omega
  clear A1014303
  have l1014307 := L9 (-1) (s 1 - q) (by clear * - hs1014267; omega) (by clear * - hs1014267 hs1014281; omega)
  have l1014308 := L8 (-1) (s 1 - q - 1) (by clear * - hs1014294; omega) (by clear * - hs1014267; omega)
  have A1014309 := loc2u (s 2 - q)
  have w1014310 := Wc (s 2 - q) (s 2) (by ring)
  have w1014311 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs1014312 : s 2 - q = (s 0 + 0 * K) := by have hR := rU_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014309 (by clear * - m1 hs1014306; omega) (by clear * - m2 m3 m4 m5 m6 hs1014274; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j6 j7 p2 p6 p7 g2 g6 g7 w1014240 l1014254 w1014272 l1014275 w1014310 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 p2 g1 w1014311 hR; omega)
  clear A1014309
  have l1014313 := L0 (0) (s 2 - q) (by clear * - hs1014312; omega) (by clear * - m2 m3 m4 m5 m6 hs1014274; omega)
  have l1014314 := L9 (-1) (s 2 - q - 1) (by clear * - m1 hs1014267; omega) (by clear * - hs1014312; omega)
  have A1014315 := loc2t (s 0 + q)
  have w1014316 := Wc (s 0) (s 0 + q) (by ring)
  have w1014317 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1014318 : s 0 + q = (s 2 + 0 * K) := by clear * - hs1014312; omega
  clear A1014315
  have l1014319 := L2 (0) (s 0 + q) (by clear * - hs1014312; omega) (by clear * - m2 hs1014312; omega)
  have l1014320 := L1 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1014306; omega) (by clear * - hs1014312; omega)
  have A1014321 := loc2u (s 3 - q)
  have w1014322 := Wc (s 3 - q) (s 3) (by ring)
  have w1014323 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs1014324 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - m2 m3 m4 m5 m6 hs1014274 hs1014312; omega
  clear A1014321
  have l1014325 := L0 (0) (s 3 - q) (by clear * - hs1014324; omega) (by clear * - hs1014324; omega)
  have l1014326 := L0 (0) (s 3 - q - 1) (by clear * - hs1014324; omega) (by clear * - hs1014324; omega)
  have A1014327 := loc2t (s 2 + q)
  have w1014328 := Wc (s 2) (s 2 + q) (by ring)
  have w1014329 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1014330 : s 2 + q = (s 8 + 0 * K) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014327 (by clear * - m1 hs1014274; omega) (by clear * - m2 m3 m4 hs1014242; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 p3 g1 g3 w1014272 l1014275 w1014322 l1014325 w1014328 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p2 p3 g1 g3 w1014322 l1014325 w1014328 w1014329 hR; omega)
  clear A1014327
  have l1014331 := L8 (0) (s 2 + q) (by clear * - hs1014330; omega) (by clear * - m2 m3 m4 hs1014242; omega)
  have l1014332 := L7 (0) (s 2 + q - 1) (by clear * - m1 hs1014274; omega) (by clear * - hs1014330; omega)
  have A1014333 := loc2t (s 3 + q)
  have w1014334 := Wc (s 3) (s 3 + q) (by ring)
  have w1014335 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1014336 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - m3 m4 hs1014242 hs1014312 hs1014324 hs1014330; omega
  clear A1014333
  have l1014337 := L8 (0) (s 3 + q) (by clear * - hs1014336; omega) (by clear * - hs1014336; omega)
  have l1014338 := L8 (0) (s 3 + q - 1) (by clear * - hs1014336; omega) (by clear * - hs1014336; omega)
  have A1014339 := loc2t (s 4 + q)
  have w1014340 := Wc (s 4) (s 4 + q) (by ring)
  have w1014341 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs1014342 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - m3 m4 hs1014242 hs1014312 hs1014324 hs1014330; omega
  clear A1014339
  have l1014343 := L8 (0) (s 4 + q) (by clear * - hs1014342; omega) (by clear * - hs1014342; omega)
  have l1014344 := L8 (0) (s 4 + q - 1) (by clear * - hs1014342; omega) (by clear * - hs1014342; omega)
  have A1014345 := loc2u (s 4 - q)
  have w1014346 := Wc (s 4 - q) (s 4) (by ring)
  have w1014347 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs1014348 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by clear * - hA m3 m4 m5 m6 m8 hs1014267 hs1014300 hs1014312 hs1014324 hs1014330; omega
  clear A1014345
  have l1014349 := L0 (0) (s 4 - q) (by clear * - hs1014348; omega) (by clear * - hs1014348; omega)
  have l1014350 := L0 (0) (s 4 - q - 1) (by clear * - hs1014348; omega) (by clear * - hs1014348; omega)
  have A1014351 := loc2u (s 5 - q)
  have w1014352 := Wc (s 5 - q) (s 5) (by ring)
  have w1014353 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014351 (by clear * - m3 m4 hs1014324; omega) (by clear * - m5 m6 hs1014274; omega); clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1014240 l1014254 w1014322 l1014325 w1014352 hR; omega)

theorem sub1014277 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014242 : s 5 + q = (s 9 + 0 * K))
    (hs1014260 : s 9 - q = (s 5 + 0 * K))
    (hs1014267 : s 9 + q = (s 1 + 1 * K))
    (hs1014274 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014240 := Wc (s 5) (s 5 + q) (by ring)
  have w1014241 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1014254 := L9 (0) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - m9 hlast hs1014242; omega)
  have l1014255 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs1014242; omega) (by clear * - hs1014242; omega)
  have w1014258 := Wc (s 9 - q) (s 9) (by ring)
  have w1014259 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1014261 := L5 (0) (s 9 - q) (by clear * - hs1014242; omega) (by clear * - m5 hs1014242; omega)
  have l1014262 := L4 (0) (s 9 - q - 1) (by clear * - m4 hs1014242; omega) (by clear * - hs1014242; omega)
  have w1014265 := Wc (s 9) (s 9 + q) (by ring)
  have w1014266 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1014268 := L1 (1) (s 9 + q) (by clear * - hs1014267; omega) (by clear * - m1 hs1014267; omega)
  have l1014269 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1014267; omega) (by clear * - hs1014267; omega)
  have w1014272 := Wc (s 1) (s 1 + q) (by ring)
  have w1014273 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l1014275 := L7 (0) (s 1 + q) (by clear * - hs1014274; omega) (by clear * - hs1014274; omega)
  have l1014276 := L7 (0) (s 1 + q - 1) (by clear * - hs1014274; omega) (by clear * - hs1014274; omega)
  have A1014278 := loc2t (s 6 + q)
  have w1014279 := Wc (s 6) (s 6 + q) (by ring)
  have w1014280 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1014281 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014278 (by clear * - m5 hs1014242; omega) (by clear * - m6 m8 hs1014267 hs1014274; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1014272 l1014275 w1014279 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 p0 g1 g3 g5 w1014240 l1014254 w1014280 hR; omega)
  clear A1014278
  have l1014282 := L9 (0) (s 6 + q) (by clear * - hs1014281; omega) (by clear * - hs1014281; omega)
  have l1014283 := L9 (0) (s 6 + q - 1) (by clear * - hs1014281; omega) (by clear * - hs1014281; omega)
  exact sub1014284 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014242 hs1014260 hs1014267 hs1014274 hs1014281

theorem sub1014270 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014242 : s 5 + q = (s 9 + 0 * K))
    (hs1014260 : s 9 - q = (s 5 + 0 * K))
    (hs1014267 : s 9 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014240 := Wc (s 5) (s 5 + q) (by ring)
  have w1014241 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1014254 := L9 (0) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - m9 hlast hs1014242; omega)
  have l1014255 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs1014242; omega) (by clear * - hs1014242; omega)
  have w1014258 := Wc (s 9 - q) (s 9) (by ring)
  have w1014259 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1014261 := L5 (0) (s 9 - q) (by clear * - hs1014242; omega) (by clear * - m5 hs1014242; omega)
  have l1014262 := L4 (0) (s 9 - q - 1) (by clear * - m4 hs1014242; omega) (by clear * - hs1014242; omega)
  have w1014265 := Wc (s 9) (s 9 + q) (by ring)
  have w1014266 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1014268 := L1 (1) (s 9 + q) (by clear * - hs1014267; omega) (by clear * - m1 hs1014267; omega)
  have l1014269 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1014267; omega) (by clear * - hs1014267; omega)
  have A1014271 := loc2t (s 1 + q)
  have w1014272 := Wc (s 1) (s 1 + q) (by ring)
  have w1014273 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1014274 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014271 (by clear * - hA m5 m6 m7 m8 hs1014242 hs1014267; omega) (by clear * - hq1 hs1014267; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w1014240 l1014254 w1014273 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w1014240 l1014254 w1014273 hR; omega); (next => clear * - j7 j8 p1 p7 p8 p9 g7 g8 w1014266 l1014269 w1014273 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w1014272 w1014273 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w1014240 l1014254 w1014265 l1014268 w1014272 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w1014240 l1014254 w1014265 l1014268 w1014272 hR; omega)
  clear A1014271
  have l1014275 := L7 (0) (s 1 + q) (by clear * - hs1014274; omega) (by clear * - hs1014274; omega)
  have l1014276 := L7 (0) (s 1 + q - 1) (by clear * - hs1014274; omega) (by clear * - hs1014274; omega)
  exact sub1014277 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014242 hs1014260 hs1014267 hs1014274

theorem sub1014263 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014242 : s 5 + q = (s 9 + 0 * K))
    (hs1014260 : s 9 - q = (s 5 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014240 := Wc (s 5) (s 5 + q) (by ring)
  have w1014241 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1014254 := L9 (0) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - m9 hlast hs1014242; omega)
  have l1014255 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs1014242; omega) (by clear * - hs1014242; omega)
  have w1014258 := Wc (s 9 - q) (s 9) (by ring)
  have w1014259 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1014261 := L5 (0) (s 9 - q) (by clear * - hs1014242; omega) (by clear * - m5 hs1014242; omega)
  have l1014262 := L4 (0) (s 9 - q - 1) (by clear * - m4 hs1014242; omega) (by clear * - hs1014242; omega)
  have A1014264 := loc2t (s 9 + q)
  have w1014265 := Wc (s 9) (s 9 + q) (by ring)
  have w1014266 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1014267 : s 9 + q = (s 1 + 1 * K) ∨ s 9 + q = (s 3 + 1 * K) := by have hR := rT_20_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014264 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1014242; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014254 w1014266 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014254 w1014266 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014254 w1014265 w1014266 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014254 w1014265 w1014266 hR; omega); (next => clear * - j2 j6 j7 j8 p2 p6 p7 p8 p9 g2 g6 g7 g8 w1014240 l1014254 w1014265 w1014266 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014254 w1014265 w1014266 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014254 w1014265 w1014266 hR; omega); (next => clear * - j4 j6 j7 j8 p4 p6 p7 p8 p9 g4 g6 g7 g8 w1014240 l1014254 w1014265 w1014266 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 g6 g7 g8 w1014240 w1014241 l1014254 l1014255 w1014265 hR; omega)
  clear A1014264
  rcases hs1014267 with hs1014267 | hs1014267
  ·
    have l1014268 := L1 (1) (s 9 + q) (by clear * - hs1014267; omega) (by clear * - m1 hs1014267; omega)
    have l1014269 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1014267; omega) (by clear * - hs1014267; omega)
    exact sub1014270 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014242 hs1014260 hs1014267
  ·
    have l1014354 := L3 (1) (s 9 + q) (by clear * - hs1014267; omega) (by clear * - m3 hs1014267; omega)
    have l1014355 := L2 (1) (s 9 + q - 1) (by clear * - m2 hs1014267; omega) (by clear * - hs1014267; omega)
    have A1014356 := loc2t (s 3 + q)
    have w1014357 := Wc (s 3) (s 3 + q) (by ring)
    have w1014358 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1014359 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014356 (by clear * - hA m5 m6 m7 m8 hs1014242 hs1014267; omega) (by clear * - hq1 hs1014267; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 j8 p3 p6 p7 p8 p9 g6 g7 g8 w1014266 l1014355 w1014358 hR; omega); (next => clear * - j3 j6 p6 g3 g6 w1014357 w1014358 hR; omega); (next => clear * - j7 j8 p3 p7 p8 p9 g7 g8 w1014266 l1014355 w1014358 hR; omega); (next => clear * - j3 j7 p7 g3 g7 w1014357 w1014358 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p8 g3 g8 w1014357 w1014358 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w1014240 l1014254 w1014265 l1014354 w1014357 hR; omega)
    clear A1014356
    have l1014360 := L7 (0) (s 3 + q) (by clear * - hs1014359; omega) (by clear * - hs1014359; omega)
    have l1014361 := L7 (0) (s 3 + q - 1) (by clear * - hs1014359; omega) (by clear * - hs1014359; omega)
    have A1014362 := loc2u (s 0 - q)
    have w1014363 := Wc (s 0 - q) (s 0) (by ring)
    have w1014364 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1014365 : s 0 - q = (s 7 - 1 * K) := by have hR := rU_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014362 (by clear * - m9 hlast hs1014242; omega) (by clear * - m0 m1 m2 hs1014267; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w1014240 l1014254 w1014363 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 p0 g1 g3 g7 w1014265 l1014354 w1014357 l1014360 w1014363 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 p0 g1 g3 g7 w1014265 l1014354 w1014357 l1014360 w1014363 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 p0 g6 g7 w1014240 l1014254 w1014364 hR; omega); (next => clear * - j6 j7 p6 p7 p0 g6 g7 w1014240 l1014254 w1014364 hR; omega); (next => clear * - j3 j6 j7 p3 p6 p7 p9 p0 g3 g6 g7 w1014240 l1014254 w1014266 l1014355 w1014357 l1014360 w1014364 hR; omega)
    clear A1014362
    have l1014366 := L7 (-1) (s 0 - q) (by clear * - hs1014365; omega) (by clear * - hs1014359 hs1014365; omega)
    have l1014367 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1014365; omega) (by clear * - hs1014365; omega)
    have A1014368 := loc2t (s 0 + q)
    have w1014369 := Wc (s 0) (s 0 + q) (by ring)
    have w1014370 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1014371 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014368 (by clear * - m9 hlast hs1014267; omega) (by clear * - hq1 hs1014365; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1014265 l1014354 w1014369 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j6 j7 k2 p1 p2 p3 p6 p7 p0 g1 g3 g6 g7 w1014240 l1014254 w1014357 l1014360 w1014369 w1014370 hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p5 p0 g1 g3 g5 w1014265 l1014354 w1014369 w1014370 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w1014240 l1014254 w1014369 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 p0 g1 g3 g7 w1014265 l1014354 w1014357 l1014360 w1014369 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 p0 g1 g3 g7 w1014265 l1014354 w1014357 l1014360 w1014369 hR; omega)
    clear A1014368
    have l1014372 := L4 (0) (s 0 + q) (by clear * - hs1014371; omega) (by clear * - m4 hs1014371; omega)
    have l1014373 := L3 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1014267; omega) (by clear * - hs1014371; omega)
    have A1014374 := loc2t (s 6 + q)
    have w1014375 := Wc (s 6) (s 6 + q) (by ring)
    have w1014376 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1014377 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - m5 m6 hs1014242 hs1014365; omega
    clear A1014374
    have l1014378 := L9 (0) (s 6 + q) (by clear * - hs1014377; omega) (by clear * - hs1014377; omega)
    have l1014379 := L9 (0) (s 6 + q - 1) (by clear * - hs1014377; omega) (by clear * - hs1014377; omega)
    have A1014380 := loc2t (s 7 + q)
    have w1014381 := Wc (s 7) (s 7 + q) (by ring)
    have w1014382 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1014383 : s 7 + q = (s 0 + 1 * K) := by clear * - hs1014365; omega
    clear A1014380
    have l1014384 := L0 (1) (s 7 + q) (by clear * - hs1014365; omega) (by clear * - m0 hs1014365; omega)
    have l1014385 := L9 (0) (s 7 + q - 1) (by clear * - m6 hs1014377; omega) (by clear * - hs1014365; omega)
    have A1014386 := loc2u (s 1 - q)
    have w1014387 := Wc (s 1 - q) (s 1) (by ring)
    have w1014388 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1014389 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by have hR := rU_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014386 (by clear * - m0 hs1014365; omega) (by clear * - m1 m2 hs1014267; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j8 p2 p3 p8 g2 g8 w1014358 l1014361 w1014387 hR; omega); (next => clear * - j2 j8 p2 p3 p8 g2 g8 w1014358 l1014361 w1014387 hR; omega)
    clear A1014386
    have l1014390 := L7 (-1) (s 1 - q) (by clear * - hs1014389; omega) (by clear * - hs1014389; omega)
    have l1014391 := L7 (-1) (s 1 - q - 1) (by clear * - hs1014389; omega) (by clear * - hs1014389; omega)
    have A1014392 := loc2u (s 3 - q)
    have w1014393 := Wc (s 3 - q) (s 3) (by ring)
    have w1014394 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1014395 : s 3 - q = (s 9 - 1 * K) := by clear * - hs1014267; omega
    clear A1014392
    have l1014396 := L9 (-1) (s 3 - q) (by clear * - hs1014395; omega) (by clear * - m9 hlast hs1014267; omega)
    have l1014397 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hs1014267; omega) (by clear * - hs1014267; omega)
    have A1014398 := loc2u (s 4 - q)
    have w1014399 := Wc (s 4 - q) (s 4) (by ring)
    have w1014400 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs1014401 : s 4 - q = (s 0 + 0 * K) := by clear * - hs1014371; omega
    clear A1014398
    have l1014402 := L0 (0) (s 4 - q) (by clear * - hs1014371; omega) (by clear * - m0 hs1014371; omega)
    have l1014403 := L9 (-1) (s 4 - q - 1) (by clear * - m3 hs1014267; omega) (by clear * - hs1014371; omega)
    have A1014404 := loc2u (s 5 - q)
    have w1014405 := Wc (s 5 - q) (s 5) (by ring)
    have w1014406 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014404 (by clear * - m4 hs1014371; omega) (by clear * - m5 m6 hs1014359; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j4 j5 k4 p1 p4 p5 p0 g1 g3 g5 w1014240 l1014254 w1014358 l1014361 w1014387 l1014390 w1014405 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w1014387 l1014390 w1014405 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w1014387 l1014390 w1014405 hR; omega); (next => clear * - j1 j3 j5 p1 p3 g1 g3 g5 w1014357 l1014360 w1014363 l1014366 w1014405 w1014406 hR; omega); (next => clear * - j0 j2 j3 j4 j5 k4 p2 p3 p4 p5 p0 g2 g3 g5 w1014240 l1014254 w1014363 l1014366 w1014387 l1014390 w1014405 hR; omega))

theorem sub1014256 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014242 : s 5 + q = (s 9 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014240 := Wc (s 5) (s 5 + q) (by ring)
  have w1014241 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1014254 := L9 (0) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - m9 hlast hs1014242; omega)
  have l1014255 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs1014242; omega) (by clear * - hs1014242; omega)
  have A1014257 := loc2u (s 9 - q)
  have w1014258 := Wc (s 9 - q) (s 9) (by ring)
  have w1014259 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have hs1014260 : s 9 - q = (s 5 + 0 * K) := by clear * - hs1014242; omega
  clear A1014257
  have l1014261 := L5 (0) (s 9 - q) (by clear * - hs1014242; omega) (by clear * - m5 hs1014242; omega)
  have l1014262 := L4 (0) (s 9 - q - 1) (by clear * - m4 hs1014242; omega) (by clear * - hs1014242; omega)
  exact sub1014263 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014242 hs1014260

theorem sub1014409 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014242 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014240 := Wc (s 5) (s 5 + q) (by ring)
  have w1014241 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1014407 := L9 (0) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
  have l1014408 := L9 (0) (s 5 + q - 1) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
  have A1014410 := loc2t (s 9 + q)
  have w1014411 := Wc (s 9) (s 9 + q) (by ring)
  have w1014412 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1014413 : s 9 + q = (s 1 + 1 * K) ∨ s 9 + q = (s 3 + 1 * K) := by have hR := rT_20_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014410 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1014242; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014407 w1014412 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014407 w1014412 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014407 w1014411 w1014412 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014407 w1014411 w1014412 hR; omega); (next => clear * - j2 j6 j7 j8 p2 p6 p7 p8 p9 g2 g6 g7 g8 w1014240 l1014407 w1014411 w1014412 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014407 w1014411 w1014412 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014407 w1014411 w1014412 hR; omega); (next => clear * - j4 j6 j7 j8 p4 p5 p6 p7 p8 p9 g4 g6 g7 g8 w1014240 w1014241 l1014407 l1014408 w1014412 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 p9 g6 g7 g8 w1014240 w1014241 l1014407 l1014408 w1014412 hR; omega)
  clear A1014410
  rcases hs1014413 with hs1014413 | hs1014413
  ·
    have l1014414 := L1 (1) (s 9 + q) (by clear * - hs1014413; omega) (by clear * - m1 hs1014413; omega)
    have l1014415 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1014413; omega) (by clear * - hs1014413; omega)
    have A1014416 := loc2t (s 6 + q)
    have w1014417 := Wc (s 6) (s 6 + q) (by ring)
    have w1014418 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1014419 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014416 (by clear * - m5 hs1014242; omega) (by clear * - m6 m7 m8 hs1014413; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1014412 l1014415 w1014417 hR; omega); (next => clear * - j0 j5 p6 p0 g0 g5 w1014241 l1014408 w1014418 hR; omega)
    clear A1014416
    have l1014420 := L9 (0) (s 6 + q) (by clear * - hs1014419; omega) (by clear * - hs1014419; omega)
    have l1014421 := L9 (0) (s 6 + q - 1) (by clear * - hs1014419; omega) (by clear * - hs1014419; omega)
    have A1014422 := loc2t (s 7 + q)
    have w1014423 := Wc (s 7) (s 7 + q) (by ring)
    have w1014424 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1014425 : s 7 + q = (s 0 + 1 * K) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014422 (by clear * - m5 m6 hs1014242; omega) (by clear * - m7 m8 hs1014413; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 p6 p7 g6 g7 w1014240 l1014407 w1014423 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p8 p9 g7 g8 w1014412 l1014415 w1014424 hR; omega)
    clear A1014422
    have l1014426 := L0 (1) (s 7 + q) (by clear * - hs1014425; omega) (by clear * - m0 hs1014425; omega)
    have l1014427 := L9 (0) (s 7 + q - 1) (by clear * - m5 m6 hs1014242; omega) (by clear * - hs1014425; omega)
    have A1014428 := loc2t (s 0 + q)
    have w1014429 := Wc (s 0) (s 0 + q) (by ring)
    have w1014430 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1014431 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014428 (by clear * - hs1014242 hs1014413; omega) (by clear * - hq1 hs1014425; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1014429 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 p0 g6 g7 g8 w1014240 l1014407 w1014412 l1014415 w1014429 w1014430 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1014429 w1014430 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014429 w1014430 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 p9 g6 g7 g8 w1014240 w1014241 l1014407 l1014408 w1014412 l1014415 w1014429 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 p9 g6 g7 g8 w1014240 w1014241 l1014407 l1014408 w1014412 l1014415 w1014429 hR; omega); (next => clear * - j0 j5 p0 g0 g5 w1014241 l1014408 w1014429 hR; omega); (next => clear * - j0 j5 p0 g0 g5 w1014241 l1014408 w1014429 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1014412 l1014415 w1014429 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1014412 l1014415 w1014429 hR; omega)
    clear A1014428
    have l1014432 := L2 (0) (s 0 + q) (by clear * - hs1014431; omega) (by clear * - m2 hs1014431; omega)
    have l1014433 := L1 (0) (s 0 + q - 1) (by clear * - hs1014242 hs1014413; omega) (by clear * - hs1014431; omega)
    have A1014434 := loc2t (s 3 + q)
    have w1014435 := Wc (s 3) (s 3 + q) (by ring)
    have w1014436 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1014437 : s 3 + q = (s 9 + 0 * K) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014434 (by clear * - hA m1 m2 m7 m8 hs1014413 hs1014425 hs1014431; omega) (by clear * - m3 m4 hs1014242; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j4 j6 j7 p4 p5 p6 p7 g4 g6 g7 w1014240 w1014241 l1014407 l1014408 w1014435 hR; omega); (next => clear * - j3 j8 p8 g3 g8 w1014435 w1014436 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j8 k2 p1 p2 p3 p4 p5 p8 p0 g1 g3 g4 g8 w1014241 l1014408 w1014423 l1014426 w1014435 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 j8 p3 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014407 w1014412 l1014415 w1014429 l1014432 w1014436 hR; omega)
    clear A1014434
    have l1014438 := L9 (0) (s 3 + q) (by clear * - hs1014437; omega) (by clear * - m3 m4 hs1014242; omega)
    have l1014439 := L8 (0) (s 3 + q - 1) (by clear * - m8 hs1014437; omega) (by clear * - hs1014437; omega)
    have A1014440 := loc2t (s 1 + q)
    have w1014441 := Wc (s 1) (s 1 + q) (by ring)
    have w1014442 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1014443 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_15_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014440 (by clear * - hA m2 hs1014413 hs1014425 hs1014431 hs1014437; omega) (by clear * - hq1 hs1014413; omega); rcases hR with hR | hR | hR | hR; (next => clear * - j1 j7 p7 g1 g7 w1014441 w1014442 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w1014240 l1014407 w1014411 l1014414 w1014441 hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w1014423 l1014426 w1014441 hR; omega)
    clear A1014440
    have l1014444 := L7 (0) (s 1 + q) (by clear * - hs1014443; omega) (by clear * - hs1014443; omega)
    have l1014445 := L7 (0) (s 1 + q - 1) (by clear * - hs1014443; omega) (by clear * - hs1014443; omega)
    have A1014446 := loc2t (s 4 + q)
    have w1014447 := Wc (s 4) (s 4 + q) (by ring)
    have w1014448 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1014449 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m3 m4 m5 hs1014419 hs1014437; omega
    clear A1014446
    have l1014450 := L9 (0) (s 4 + q) (by clear * - hs1014449; omega) (by clear * - hs1014449; omega)
    have l1014451 := L9 (0) (s 4 + q - 1) (by clear * - hs1014449; omega) (by clear * - hs1014449; omega)
    have A1014452 := loc2t (s 8 + q)
    have w1014453 := Wc (s 8) (s 8 + q) (by ring)
    have w1014454 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1014455 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by clear * - m7 m8 hs1014413 hs1014425; omega
    clear A1014452
    have l1014456 := L0 (1) (s 8 + q) (by clear * - hs1014455; omega) (by clear * - hs1014455; omega)
    have l1014457 := L0 (1) (s 8 + q - 1) (by clear * - hs1014455; omega) (by clear * - hs1014455; omega)
    have A1014458 := loc2u (s 0 - q)
    have w1014459 := Wc (s 0 - q) (s 0) (by ring)
    have w1014460 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1014461 : s 0 - q = (s 7 - 1 * K) := by clear * - hs1014425; omega
    clear A1014458
    have l1014462 := L7 (-1) (s 0 - q) (by clear * - hs1014425; omega) (by clear * - hs1014455; omega)
    have l1014463 := L6 (-1) (s 0 - q - 1) (by clear * - hs1014419; omega) (by clear * - hs1014461; omega)
    have A1014464 := loc2u (s 1 - q)
    have w1014465 := Wc (s 1 - q) (s 1) (by ring)
    have w1014466 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1014467 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1014413; omega
    clear A1014464
    have l1014468 := L9 (-1) (s 1 - q) (by clear * - hs1014413; omega) (by clear * - hs1014413 hs1014449; omega)
    have l1014469 := L8 (-1) (s 1 - q - 1) (by clear * - hs1014455; omega) (by clear * - hs1014467; omega)
    have A1014470 := loc2u (s 2 - q)
    have w1014471 := Wc (s 2 - q) (s 2) (by ring)
    have w1014472 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1014473 : s 2 - q = (s 0 + 0 * K) := by clear * - hs1014431; omega
    clear A1014470
    have l1014474 := L0 (0) (s 2 - q) (by clear * - hs1014431; omega) (by clear * - m2 m3 m4 m5 m6 hs1014443; omega)
    have l1014475 := L9 (-1) (s 2 - q - 1) (by clear * - m1 hs1014467; omega) (by clear * - hs1014431; omega)
    have A1014476 := loc2u (s 3 - q)
    have w1014477 := Wc (s 3 - q) (s 3) (by ring)
    have w1014478 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014476 (by clear * - m2 hs1014431; omega) (by clear * - m3 m4 m5 m6 hs1014443; omega); clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1014435 l1014438 w1014477 hR; omega)
  ·
    have l1014479 := L3 (1) (s 9 + q) (by clear * - hs1014413; omega) (by clear * - m3 hs1014413; omega)
    have l1014480 := L2 (1) (s 9 + q - 1) (by clear * - m2 hs1014413; omega) (by clear * - hs1014413; omega)
    have A1014481 := loc2t (s 3 + q)
    have w1014482 := Wc (s 3) (s 3 + q) (by ring)
    have w1014483 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014481 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1014413; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w1014483 hR; omega); (next => clear * - j3 g3 w1014483 hR; omega); (next => clear * - j6 j7 j8 p3 p5 p6 p7 p8 p9 g6 g7 g8 w1014240 w1014241 l1014407 l1014408 w1014412 l1014480 w1014483 hR; omega); (next => clear * - j6 j7 j8 p3 p5 p6 p7 p8 p9 g6 g7 g8 w1014240 w1014241 l1014407 l1014408 w1014412 l1014480 w1014483 hR; omega); (next => clear * - j3 j5 g3 g5 w1014241 l1014408 w1014411 l1014479 w1014483 hR; omega); (next => clear * - j3 j5 g3 g5 w1014241 l1014408 w1014411 l1014479 w1014483 hR; omega); (next => clear * - j7 j8 p3 p7 p8 p9 g7 g8 w1014412 l1014480 w1014483 hR; omega); (next => clear * - j3 j7 p7 g3 g7 w1014482 w1014483 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 g4 g6 g7 w1014240 w1014241 l1014407 l1014408 w1014482 hR; omega); (next => clear * - j3 j8 p8 g3 g8 w1014482 w1014483 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w1014240 l1014407 w1014411 l1014479 w1014482 hR; omega))

theorem sub1014238 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1014239 := loc2t (s 5 + q)
  have w1014240 := Wc (s 5) (s 5 + q) (by ring)
  have w1014241 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs1014242 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) ∨ s 5 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 5 + q ∧ s 5 + q < (s 3 + 1 * K)) ∨ s 5 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by have hR := rT_12_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014239 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w1014241 hR; omega); (next => clear * - j5 g5 w1014241 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j7 p7 g5 g7 w1014240 w1014241 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w1014240 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w1014240 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w1014240 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 p0 g0 g5 w1014240 w1014241 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j5 p2 g2 g5 w1014240 w1014241 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 p5 g5 w1014240 hR; omega); (next => clear * - j5 p5 g5 w1014240 hR; omega)
  clear A1014239
  rcases hs1014242 with hs1014242 | hs1014242 | hs1014242 | hs1014242 | hs1014242 | hs1014242 | hs1014242 | hs1014242 | hs1014242
  ·
    have l1014243 := L6 (0) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
    have l1014244 := L6 (0) (s 5 + q - 1) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
    have A1014245 := loc2u (s 9 - q)
    have w1014246 := Wc (s 9 - q) (s 9) (by ring)
    have w1014247 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs1014248 : ((s 7 + 0 * K) < s 9 - q ∧ s 9 - q < (s 8 + 0 * K)) := by have hR := rU_32_38 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014245 (by clear * - m7 m8 hs1014242; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j7 j8 p7 p8 p9 g5 g7 g8 w1014241 l1014244 w1014247 hR; omega); (next => clear * - j5 j7 j8 p7 p8 p9 g5 g7 g8 w1014241 l1014244 w1014247 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1014247 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1014247 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1014246 hR; omega); (next => clear * - j9 p9 g9 w1014246 hR; omega)
    clear A1014245
    have l1014249 := L7 (0) (s 9 - q) (by clear * - hs1014248; omega) (by clear * - hs1014248; omega)
    have l1014250 := L7 (0) (s 9 - q - 1) (by clear * - hs1014248; omega) (by clear * - hs1014248; omega)
    have A1014251 := loc2t (s 0 + q)
    have w1014252 := Wc (s 0) (s 0 + q) (by ring)
    have w1014253 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014251 (by clear * - hA m0 m1 m2 m3 m4 m9 hlast hs1014242 hs1014248; omega) (by clear * - m0 m1 m2 m3 m4 hs1014242; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w1014252 w1014253 hR; omega); (next => clear * - j0 j7 p7 p0 g0 g7 w1014246 l1014249 w1014252 hR; omega); (next => clear * - j0 j7 p7 p0 g0 g7 w1014246 l1014249 w1014252 hR; omega))
  ·
    have l1014254 := L9 (0) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - m9 hlast hs1014242; omega)
    have l1014255 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs1014242; omega) (by clear * - hs1014242; omega)
    exact sub1014256 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014242
  ·
    have l1014407 := L9 (0) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
    have l1014408 := L9 (0) (s 5 + q - 1) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
    exact sub1014409 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014242
  ·
    have l1014484 := L0 (1) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
    have l1014485 := L0 (1) (s 5 + q - 1) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
    have A1014486 := loc2t (s 8 + q)
    have w1014487 := Wc (s 8) (s 8 + q) (by ring)
    have w1014488 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1014489 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by have hR := rT_22_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014486 (by clear * - m5 m6 m7 hs1014242; omega) (by clear * - hq1 m8 m9 hlast hs1014242; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1014240 l1014484 w1014488 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1014240 l1014484 w1014488 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 p8 g1 g6 g7 w1014240 l1014484 w1014488 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 p8 g1 g6 g7 w1014240 l1014484 w1014488 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j6 j7 j8 p4 p5 p6 p7 p8 g4 g6 g7 g8 w1014240 w1014241 l1014484 l1014485 w1014487 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w1014240 w1014241 l1014484 l1014485 w1014488 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w1014240 w1014241 l1014484 l1014485 w1014488 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 g6 g7 g8 w1014240 w1014241 l1014484 l1014485 w1014487 hR; omega)
    clear A1014486
    have l1014490 := L2 (1) (s 8 + q) (by clear * - hs1014489; omega) (by clear * - hs1014489; omega)
    have l1014491 := L2 (1) (s 8 + q - 1) (by clear * - hs1014489; omega) (by clear * - hs1014489; omega)
    have A1014492 := loc2t (s 0 + q)
    have w1014493 := Wc (s 0) (s 0 + q) (by ring)
    have w1014494 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1014495 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_6_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014492 (by clear * - m8 m9 hlast hs1014489; omega) (by clear * - hq1 hs1014242; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w1014240 l1014484 w1014494 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1014493 w1014494 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014493 w1014494 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1014240 l1014484 w1014494 hR; omega)
    clear A1014492
    have l1014496 := L4 (0) (s 0 + q) (by clear * - hs1014495; omega) (by clear * - hq1 hs1014242; omega)
    have l1014497 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014495; omega) (by clear * - hs1014495; omega)
    have A1014498 := loc2t (s 2 + q)
    have w1014499 := Wc (s 2) (s 2 + q) (by ring)
    have w1014500 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014498 (by clear * - m1 hs1014242 hs1014495; omega) (by clear * - hq1 hs1014489; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j5 p1 p2 p5 g1 g5 w1014240 l1014484 w1014500 hR; omega); (next => clear * - j1 j5 p1 p2 p5 g1 g5 w1014240 l1014484 w1014500 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1014488 l1014491 w1014499 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1014487 l1014490 w1014499 hR; omega); (next => clear * - j1 j6 p1 p2 p6 g1 g6 w1014240 l1014484 w1014500 hR; omega); (next => clear * - j1 j6 p1 p2 p6 g1 g6 w1014240 l1014484 w1014500 hR; omega); (next => clear * - j1 j6 j7 p1 p2 p6 p7 g1 g6 g7 w1014240 l1014484 w1014500 hR; omega))
  ·
    have l1014501 := L1 (1) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - m1 hs1014242; omega)
    have l1014502 := L0 (1) (s 5 + q - 1) (by clear * - m0 hs1014242; omega) (by clear * - hs1014242; omega)
    have A1014503 := loc2u (s 1 - q)
    have w1014504 := Wc (s 1 - q) (s 1) (by ring)
    have w1014505 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1014506 : s 1 - q = (s 5 - 1 * K) := by clear * - hs1014242; omega
    clear A1014503
    have l1014507 := L5 (-1) (s 1 - q) (by clear * - hs1014242; omega) (by clear * - m5 hs1014242; omega)
    have l1014508 := L4 (-1) (s 1 - q - 1) (by clear * - m4 hs1014242; omega) (by clear * - hs1014242; omega)
    have A1014509 := loc2t (s 9 + q)
    have w1014510 := Wc (s 9) (s 9 + q) (by ring)
    have w1014511 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1014512 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) ∨ s 9 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by have hR := rT_24_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014509 (by clear * - m5 m6 m7 m8 hs1014242; omega) (by clear * - hq1 m0 m9 hlast hs1014242; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014501 w1014511 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014501 w1014511 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j6 j7 j8 k2 p2 p3 p5 p6 p7 p8 p9 p0 g3 g6 g7 g8 w1014240 w1014241 l1014501 l1014502 w1014510 w1014511 hR; omega); (next => clear * - j0 j2 j3 j4 j6 j7 j8 k2 k4 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g6 g7 g8 w1014240 w1014241 l1014501 l1014502 w1014510 w1014511 hR; omega)
    clear A1014509
    rcases hs1014512 with hs1014512 | hs1014512 | hs1014512
    ·
      have l1014513 := L2 (1) (s 9 + q) (by clear * - hs1014512; omega) (by clear * - hs1014512; omega)
      have l1014514 := L2 (1) (s 9 + q - 1) (by clear * - hs1014512; omega) (by clear * - hs1014512; omega)
      have A1014515 := loc2t (s 0 + q)
      have w1014516 := Wc (s 0) (s 0 + q) (by ring)
      have w1014517 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1014518 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_6_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014515 (by clear * - m9 hlast hs1014512; omega) (by clear * - hq1 m0 hs1014242; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j6 j7 j8 k2 p2 p6 p7 p8 p9 p0 g6 g7 g8 w1014240 l1014501 w1014510 w1014511 l1014513 l1014514 w1014516 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1014510 l1014513 w1014516 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1014510 l1014513 w1014516 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j6 j7 j8 k2 p2 p5 p6 p7 p8 p9 g6 g7 g8 w1014240 w1014241 l1014501 l1014502 w1014511 l1014514 w1014517 hR; omega)
      clear A1014515
      have l1014519 := L4 (0) (s 0 + q) (by clear * - hs1014518; omega) (by clear * - hq1 m0 hs1014242; omega)
      have l1014520 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014518; omega) (by clear * - hs1014518; omega)
      have A1014521 := loc2t (s 1 + q)
      have w1014522 := Wc (s 1) (s 1 + q) (by ring)
      have w1014523 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_10_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014521 (by clear * - m0 hs1014518; omega) (by clear * - hq1 hs1014506; omega); clear * - j0 j2 j6 j7 j8 k2 p2 p5 p6 p7 p8 p9 p0 g6 g7 g8 w1014240 w1014241 l1014501 l1014502 w1014510 w1014511 l1014513 l1014514 w1014522 hR; omega)
    ·
      have l1014524 := L3 (1) (s 9 + q) (by clear * - hs1014512; omega) (by clear * - m3 hs1014512; omega)
      have l1014525 := L2 (1) (s 9 + q - 1) (by clear * - m2 hs1014512; omega) (by clear * - hs1014512; omega)
      have A1014526 := loc2t (s 0 + q)
      have w1014527 := Wc (s 0) (s 0 + q) (by ring)
      have w1014528 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1014529 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014526 (by clear * - m9 hlast hs1014512; omega) (by clear * - hq1 m0 hs1014242; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1014510 l1014524 w1014527 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j6 j7 j8 k2 p2 p5 p6 p7 p8 p9 g6 g7 g8 w1014240 w1014241 l1014501 l1014502 w1014511 l1014525 w1014528 hR; omega)
      clear A1014526
      have l1014530 := L4 (0) (s 0 + q) (by clear * - hs1014529; omega) (by clear * - hq1 m0 hs1014242; omega)
      have l1014531 := L3 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1014512; omega) (by clear * - hs1014529; omega)
      have A1014532 := loc2t (s 1 + q)
      have w1014533 := Wc (s 1) (s 1 + q) (by ring)
      have w1014534 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1014535 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 hs1014242 hs1014529; omega
      clear A1014532
      have l1014536 := L4 (0) (s 1 + q) (by clear * - hs1014535; omega) (by clear * - hs1014535; omega)
      have l1014537 := L4 (0) (s 1 + q - 1) (by clear * - hs1014535; omega) (by clear * - hs1014535; omega)
      have A1014538 := loc2t (s 2 + q)
      have w1014539 := Wc (s 2) (s 2 + q) (by ring)
      have w1014540 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1014541 : s 2 + q = (s 7 + 0 * K) := by have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014538 (by clear * - m1 hs1014535; omega) (by clear * - hq1 m2 hs1014512; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1014240 l1014501 w1014511 l1014525 w1014533 l1014536 w1014539 hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w1014533 l1014536 w1014539 hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w1014533 l1014536 w1014539 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1014511 l1014525 w1014539 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1014511 l1014525 w1014539 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p2 p6 p7 g6 g7 w1014240 l1014501 w1014540 hR; omega); (next => clear * - j6 j7 p2 p6 p7 g6 g7 w1014240 l1014501 w1014540 hR; omega); (next => clear * - j6 j7 j8 p2 p6 p7 p8 g6 g7 g8 w1014240 l1014501 w1014540 hR; omega)
      clear A1014538
      have l1014542 := L7 (0) (s 2 + q) (by clear * - hs1014541; omega) (by clear * - m7 hs1014541; omega)
      have l1014543 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1014541; omega) (by clear * - hs1014541; omega)
      have A1014544 := loc2t (s 3 + q)
      have w1014545 := Wc (s 3) (s 3 + q) (by ring)
      have w1014546 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014544 (by clear * - m2 hs1014541; omega) (by clear * - hq1 hs1014512; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j3 j6 j7 k2 p2 p3 p5 p6 p7 p0 g3 g6 g7 w1014240 w1014241 l1014501 l1014502 w1014510 l1014524 w1014533 l1014536 w1014545 hR; omega); (next => clear * - j0 j2 j6 j7 j8 k2 p2 p5 p6 p7 p8 p9 p0 g6 g7 g8 w1014240 w1014241 l1014501 l1014502 w1014510 w1014511 l1014524 l1014525 w1014533 l1014536 w1014545 hR; omega); (next => clear * - j0 j2 j6 j7 j8 k2 p2 p5 p6 p7 p8 p9 p0 g6 g7 g8 w1014240 w1014241 l1014501 l1014502 w1014510 w1014511 l1014524 l1014525 w1014533 l1014536 w1014545 hR; omega))
    ·
      have l1014547 := L3 (1) (s 9 + q) (by clear * - hs1014512; omega) (by clear * - hs1014512; omega)
      have l1014548 := L3 (1) (s 9 + q - 1) (by clear * - hs1014512; omega) (by clear * - hs1014512; omega)
      have A1014549 := loc2t (s 0 + q)
      have w1014550 := Wc (s 0) (s 0 + q) (by ring)
      have w1014551 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1014552 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014549 (by clear * - m9 hlast hs1014512; omega) (by clear * - hq1 m0 hs1014242; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1014510 l1014547 w1014550 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j6 j7 j8 k2 p2 p3 p5 p6 p7 p8 p9 g3 g6 g7 g8 w1014240 w1014241 l1014501 l1014502 w1014511 l1014548 w1014551 hR; omega)
      clear A1014549
      have l1014553 := L4 (0) (s 0 + q) (by clear * - hs1014552; omega) (by clear * - hq1 m0 hs1014242; omega)
      have l1014554 := L3 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1014512; omega) (by clear * - hs1014552; omega)
      have A1014555 := loc2t (s 1 + q)
      have w1014556 := Wc (s 1) (s 1 + q) (by ring)
      have w1014557 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_10_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014555 (by clear * - m0 hs1014552; omega) (by clear * - hq1 hs1014506; omega); clear * - j0 j6 j7 j8 p5 p6 p7 p8 p9 p0 g0 g6 g7 g8 w1014240 w1014241 l1014501 l1014502 w1014510 w1014511 l1014547 l1014548 w1014556 hR; omega)
  ·
    have l1014558 := L1 (1) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
    have l1014559 := L1 (1) (s 5 + q - 1) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
    have A1014560 := loc2t (s 8 + q)
    have w1014561 := Wc (s 8) (s 8 + q) (by ring)
    have w1014562 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1014563 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by have hR := rT_24_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014560 (by clear * - m5 m6 m7 hs1014242; omega) (by clear * - hq1 m0 m8 m9 hlast hs1014242; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1014240 l1014558 w1014562 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1014240 l1014558 w1014562 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j6 j7 j8 p4 p5 p6 p7 p8 g4 g6 g7 g8 w1014240 w1014241 l1014558 l1014559 w1014561 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w1014240 w1014241 l1014558 l1014559 w1014562 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w1014240 w1014241 l1014558 l1014559 w1014562 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 g6 g7 g8 w1014240 w1014241 l1014558 l1014559 w1014561 hR; omega)
    clear A1014560
    have l1014564 := L2 (1) (s 8 + q) (by clear * - hs1014563; omega) (by clear * - hs1014563; omega)
    have l1014565 := L2 (1) (s 8 + q - 1) (by clear * - hs1014563; omega) (by clear * - hs1014563; omega)
    have A1014566 := loc2t (s 0 + q)
    have w1014567 := Wc (s 0) (s 0 + q) (by ring)
    have w1014568 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1014569 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_6_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014566 (by clear * - m8 m9 hlast hs1014563; omega) (by clear * - hq1 m0 hs1014242; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j6 j7 j8 k2 p2 p6 p7 p8 g6 g7 g8 w1014240 l1014558 w1014561 l1014564 w1014567 w1014568 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014567 w1014568 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014567 w1014568 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j6 j7 j8 k2 p2 p6 p7 p8 g6 g7 g8 w1014240 l1014558 w1014561 l1014564 w1014567 w1014568 hR; omega)
    clear A1014566
    have l1014570 := L4 (0) (s 0 + q) (by clear * - hs1014569; omega) (by clear * - hq1 m0 hs1014242; omega)
    have l1014571 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014569; omega) (by clear * - hs1014569; omega)
    have A1014572 := loc2t (s 1 + q)
    have w1014573 := Wc (s 1) (s 1 + q) (by ring)
    have w1014574 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1014575 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 hs1014242 hs1014569; omega
    clear A1014572
    have l1014576 := L4 (0) (s 1 + q) (by clear * - hs1014575; omega) (by clear * - hs1014575; omega)
    have l1014577 := L4 (0) (s 1 + q - 1) (by clear * - hs1014575; omega) (by clear * - hs1014575; omega)
    have A1014578 := loc2t (s 2 + q)
    have w1014579 := Wc (s 2) (s 2 + q) (by ring)
    have w1014580 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1014581 : s 2 + q = (s 7 + 0 * K) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014578 (by clear * - hs1014242 hs1014575; omega) (by clear * - hq1 hs1014563; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 j8 p5 p6 p7 p8 g6 g7 g8 w1014240 w1014241 l1014558 l1014559 w1014561 l1014564 w1014579 hR; omega); (next => clear * - j2 j5 p2 g2 g5 w1014241 l1014559 w1014579 hR; omega); (next => clear * - j2 j5 p2 g2 g5 w1014241 l1014559 w1014579 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1014561 l1014564 w1014579 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1014561 l1014564 w1014579 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p2 p6 p7 g6 g7 w1014240 l1014558 w1014580 hR; omega)
    clear A1014578
    have l1014582 := L7 (0) (s 2 + q) (by clear * - hs1014581; omega) (by clear * - hq1 hs1014563; omega)
    have l1014583 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1014581; omega) (by clear * - hs1014581; omega)
    have A1014584 := loc2t (s 3 + q)
    have w1014585 := Wc (s 3) (s 3 + q) (by ring)
    have w1014586 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1014587 : s 3 + q = (s 9 + 0 * K) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014584 (by clear * - m2 hs1014581; omega) (by clear * - hq1 m3 hs1014569; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j6 j7 k2 p2 p3 p5 p6 p7 g3 g6 g7 w1014240 w1014241 l1014558 l1014559 w1014567 w1014568 l1014570 l1014571 w1014585 hR; omega); (next => clear * - j0 j2 j6 j7 j8 k2 p2 p5 p6 p7 p8 g6 g7 g8 w1014240 w1014241 l1014558 l1014559 w1014561 l1014564 w1014567 w1014568 l1014570 l1014571 w1014585 hR; omega); (next => clear * - j0 j2 j6 j7 j8 k2 p2 p5 p6 p7 p8 g6 g7 g8 w1014240 w1014241 l1014558 l1014559 w1014561 l1014564 w1014567 w1014568 l1014570 l1014571 w1014585 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j6 j7 j8 k2 p2 p3 p5 p6 p7 p8 p0 g6 g7 g8 w1014240 w1014241 l1014558 l1014559 w1014561 l1014564 w1014567 l1014570 w1014586 hR; omega)
    clear A1014584
    have l1014588 := L9 (0) (s 3 + q) (by clear * - hs1014587; omega) (by clear * - hq1 m3 hs1014569; omega)
    have l1014589 := L8 (0) (s 3 + q - 1) (by clear * - m8 hs1014587; omega) (by clear * - hs1014587; omega)
    have A1014590 := loc2t (s 4 + q)
    have w1014591 := Wc (s 4) (s 4 + q) (by ring)
    have w1014592 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014590 (by clear * - m3 hs1014587; omega) (by clear * - hq1 hs1014569; omega); clear * - j0 j2 j6 j7 j8 k2 p2 p6 p7 p8 p0 g6 g7 g8 w1014240 l1014558 w1014561 l1014564 w1014567 l1014570 w1014591 hR; omega)
  ·
    have l1014593 := L2 (1) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
    have l1014594 := L2 (1) (s 5 + q - 1) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
    have A1014595 := loc2t (s 0 + q)
    have w1014596 := Wc (s 0) (s 0 + q) (by ring)
    have w1014597 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1014598 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_6_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014595 (by clear * - m5 m6 m7 m8 m9 hlast hs1014242; omega) (by clear * - hq1 m0 m1 hs1014242; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w1014240 l1014593 w1014596 w1014597 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014596 w1014597 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014596 w1014597 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w1014240 l1014593 w1014596 w1014597 hR; omega)
    clear A1014595
    have l1014599 := L4 (0) (s 0 + q) (by clear * - hs1014598; omega) (by clear * - hq1 m0 m1 hs1014242; omega)
    have l1014600 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014598; omega) (by clear * - hs1014598; omega)
    have A1014601 := loc2t (s 1 + q)
    have w1014602 := Wc (s 1) (s 1 + q) (by ring)
    have w1014603 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_10_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014601 (by clear * - m0 hs1014598; omega) (by clear * - hq1 m1 hs1014242; omega); clear * - j2 j5 p2 p5 g2 g5 w1014240 l1014593 w1014602 hR; omega)
  ·
    have l1014604 := L3 (1) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - m3 hs1014242; omega)
    have l1014605 := L2 (1) (s 5 + q - 1) (by clear * - m2 hs1014242; omega) (by clear * - hs1014242; omega)
    have A1014606 := loc2t (s 3 + q)
    have w1014607 := Wc (s 3) (s 3 + q) (by ring)
    have w1014608 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1014609 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014606 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1014242; omega); rcases hR with hR | hR | hR; (next => clear * - j3 g3 w1014608 hR; omega); (next => clear * - j3 g3 w1014608 hR; omega); (next => clear * - hR; omega)
    clear A1014606
    have l1014610 := L4 (0) (s 3 + q) (by clear * - hs1014609; omega) (by clear * - hs1014609; omega)
    have l1014611 := L4 (0) (s 3 + q - 1) (by clear * - hs1014609; omega) (by clear * - hs1014609; omega)
    have A1014612 := loc2t (s 8 + q)
    have w1014613 := Wc (s 8) (s 8 + q) (by ring)
    have w1014614 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_28_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014612 (by clear * - m5 m6 m7 hs1014242; omega) (by clear * - hq1 m0 m1 m2 m8 m9 hlast hs1014242; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1014240 l1014604 w1014614 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1014240 l1014604 w1014614 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w1014240 l1014604 w1014607 l1014610 w1014613 hR; omega))
  ·
    have l1014615 := L3 (1) (s 5 + q) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
    have l1014616 := L3 (1) (s 5 + q - 1) (by clear * - hs1014242; omega) (by clear * - hs1014242; omega)
    have A1014617 := loc2t (s 3 + q)
    have w1014618 := Wc (s 3) (s 3 + q) (by ring)
    have w1014619 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1014620 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014617 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1014242; omega); rcases hR with hR | hR | hR; (next => clear * - j3 g3 w1014619 hR; omega); (next => clear * - j3 g3 w1014619 hR; omega); (next => clear * - hR; omega)
    clear A1014617
    have l1014621 := L4 (0) (s 3 + q) (by clear * - hs1014620; omega) (by clear * - hs1014620; omega)
    have l1014622 := L4 (0) (s 3 + q - 1) (by clear * - hs1014620; omega) (by clear * - hs1014620; omega)
    have A1014623 := loc2t (s 8 + q)
    have w1014624 := Wc (s 8) (s 8 + q) (by ring)
    have w1014625 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_28_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014623 (by clear * - m5 m6 m7 hs1014242; omega) (by clear * - hq1 m0 m1 m2 m8 m9 hlast hs1014242; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1014240 l1014615 w1014625 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1014240 l1014615 w1014625 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 g6 g7 g8 w1014240 w1014241 l1014615 l1014616 w1014624 hR; omega))
theorem sub2007523 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2007496 : s 8 + q = (s 1 + 1 * K))
    (hs2007520 : s 1 - q = (s 8 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2007494 := Wc (s 8) (s 8 + q) (by ring)
  have w2007495 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l2007514 := L1 (1) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - m1 hs2007496; omega)
  have l2007515 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs2007496; omega) (by clear * - hs2007496; omega)
  have w2007518 := Wc (s 1 - q) (s 1) (by ring)
  have w2007519 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l2007521 := L8 (-1) (s 1 - q) (by clear * - hs2007496; omega) (by clear * - m8 hs2007496; omega)
  have l2007522 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs2007496; omega) (by clear * - hs2007520; omega)
  have A2007524 := loc2t (s 5 + q)
  have w2007525 := Wc (s 5) (s 5 + q) (by ring)
  have w2007526 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs2007527 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_12_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007524 (by clear * - hq1 hq2; omega) (by clear * - m5 m6 m7 hs2007496; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w2007526 hR; omega); (next => clear * - j5 g5 w2007526 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j7 p7 g5 g7 w2007525 w2007526 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w2007525 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j9 p9 g5 g9 w2007525 w2007526 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w2007525 w2007526 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007495 l2007515 w2007525 hR; omega)
  clear A2007524
  rcases hs2007527 with hs2007527 | hs2007527 | hs2007527 | hs2007527
  ·
    have l2007528 := L6 (0) (s 5 + q) (by clear * - hs2007527; omega) (by clear * - hs2007527; omega)
    have l2007529 := L6 (0) (s 5 + q - 1) (by clear * - hs2007527; omega) (by clear * - hs2007527; omega)
    have A2007530 := loc2t (s 1 + q)
    have w2007531 := Wc (s 1) (s 1 + q) (by ring)
    have w2007532 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2007533 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007530 (by clear * - hA m1 m2 m3 m4 m7 hs2007496 hs2007527; omega) (by clear * - m1 m2 m3 m4 hs2007527; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j7 p1 p7 p8 g5 g7 w2007495 l2007515 w2007526 l2007529 w2007532 hR; omega); (next => clear * - j1 j5 g1 g5 w2007526 l2007529 w2007531 w2007532 hR; omega); (next => clear * - hR; omega)
    clear A2007530
    have l2007534 := L6 (0) (s 1 + q) (by clear * - hs2007533; omega) (by clear * - hs2007533; omega)
    have l2007535 := L6 (0) (s 1 + q - 1) (by clear * - hs2007533; omega) (by clear * - hs2007533; omega)
    have e0 : v 0 = -1 := by clear * - j0 j9 p1 p9 p0 g0 g9 w2007494 l2007514 w2007531 w2007532 l2007534 l2007535; omega
    have e1 : v 1 = 1 := by clear * - j1 g1 w2007531 w2007532 l2007534 l2007535; omega
    have e2 : v 2 = -1 := by clear * - j0 j9 k2 p1 p9 p0 g2 g9 w2007494 l2007514 w2007531 w2007532 l2007534 l2007535; omega
    have e3 : v 3 = 1 := by clear * - j0 j2 j3 j4 j5 j9 k2 k4 p1 p2 p3 p4 p5 p9 p0 g3 g5 g9 w2007494 l2007514 w2007525 l2007528 w2007531 w2007532 l2007534 l2007535; omega
    have e4 : v 4 = -1 := by clear * - j0 j9 k4 p1 p9 p0 g4 g9 w2007494 l2007514 w2007531 w2007532 l2007534 l2007535; omega
    have e5 : v 5 = 1 := by clear * - j5 g5 w2007525 w2007526 l2007528 l2007529; omega
    have e6 : v 6 = -1 := by clear * - j6 p6 g6 w2007525 l2007528; omega
    have e7 : v 7 = -1 := by clear * - j7 p1 p7 p8 g7 w2007495 l2007515 w2007532 l2007535; omega
    have e8 : v 8 = 2 := by clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g9 w2007494 w2007495 l2007514 l2007515 w2007531 w2007532 l2007534 l2007535; omega
    have e9 : v 9 = -1 := by clear * - j0 j9 k9 p1 p9 p0 g9 w2007494 l2007514 w2007531 w2007532 l2007534 l2007535; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
  ·
    have l2007536 := L8 (0) (s 5 + q) (by clear * - hs2007527; omega) (by clear * - m8 hs2007527; omega)
    have l2007537 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs2007527; omega) (by clear * - hs2007527; omega)
    have A2007538 := loc2t (s 1 + q)
    have w2007539 := Wc (s 1) (s 1 + q) (by ring)
    have w2007540 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2007541 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007538 (by clear * - hA m5 m6 m7 hs2007496 hs2007527; omega) (by clear * - hq1 hs2007496; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j6 j7 p1 p6 p7 p8 g6 g7 w2007495 l2007515 w2007540 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2007539 w2007540 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2007539 w2007540 hR; omega); (next => clear * - hR; omega)
    clear A2007538
    rcases hs2007541 with hs2007541 | hs2007541
    ·
      have l2007542 := L6 (0) (s 1 + q) (by clear * - hs2007541; omega) (by clear * - hs2007541; omega)
      have l2007543 := L6 (0) (s 1 + q - 1) (by clear * - hs2007541; omega) (by clear * - hs2007541; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p9 p0 g0 g9 w2007494 l2007514 w2007539 w2007540 l2007542 l2007543; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2007539 w2007540 l2007542 l2007543; omega
      have e2 : v 2 = -1 := by clear * - j0 j9 k2 p1 p9 p0 g2 g9 w2007494 l2007514 w2007539 w2007540 l2007542 l2007543; omega
      have e3 : v 3 = 1 := by clear * - j0 j2 j3 j4 j7 j9 k2 k4 p1 p2 p3 p4 p5 p7 p9 p0 g3 g7 g9 w2007494 l2007514 w2007526 l2007537 w2007539 w2007540 l2007542 l2007543; omega
      have e4 : v 4 = -1 := by clear * - j0 j9 k4 p1 p9 p0 g4 g9 w2007494 l2007514 w2007539 w2007540 l2007542 l2007543; omega
      have e5 : v 5 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j9 k2 k4 k6 p1 p2 p3 p4 p5 p6 p9 p0 g3 g5 g9 w2007494 l2007514 w2007539 w2007540 l2007542 l2007543; omega
      have e6 : v 6 = -1 := by clear * - j0 j9 k6 p1 p9 p0 g6 g9 w2007494 l2007514 w2007539 w2007540 l2007542 l2007543; omega
      have e7 : v 7 = -1 := by clear * - j7 p1 p7 p8 g7 w2007495 l2007515 w2007540 l2007543; omega
      have e8 : v 8 = 2 := by clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g9 w2007494 w2007495 l2007514 l2007515 w2007539 w2007540 l2007542 l2007543; omega
      have e9 : v 9 = -1 := by clear * - j0 j9 k9 p1 p9 p0 g9 w2007494 l2007514 w2007539 w2007540 l2007542 l2007543; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
    ·
      have l2007544 := L7 (0) (s 1 + q) (by clear * - hs2007541; omega) (by clear * - hs2007541; omega)
      have l2007545 := L7 (0) (s 1 + q - 1) (by clear * - hs2007541; omega) (by clear * - hs2007541; omega)
      have A2007546 := loc2t (s 2 + q)
      have w2007547 := Wc (s 2) (s 2 + q) (by ring)
      have w2007548 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2007549 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 hs2007527 hs2007541; omega
      clear A2007546
      have l2007550 := L7 (0) (s 2 + q) (by clear * - hs2007549; omega) (by clear * - hs2007549; omega)
      have l2007551 := L7 (0) (s 2 + q - 1) (by clear * - hs2007549; omega) (by clear * - hs2007549; omega)
      have A2007552 := loc2t (s 3 + q)
      have w2007553 := Wc (s 3) (s 3 + q) (by ring)
      have w2007554 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2007555 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 hs2007527 hs2007541; omega
      clear A2007552
      have l2007556 := L7 (0) (s 3 + q) (by clear * - hs2007555; omega) (by clear * - hs2007555; omega)
      have l2007557 := L7 (0) (s 3 + q - 1) (by clear * - hs2007555; omega) (by clear * - hs2007555; omega)
      have A2007558 := loc2t (s 4 + q)
      have w2007559 := Wc (s 4) (s 4 + q) (by ring)
      have w2007560 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2007561 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 hs2007527 hs2007541; omega
      clear A2007558
      have l2007562 := L7 (0) (s 4 + q) (by clear * - hs2007561; omega) (by clear * - hs2007561; omega)
      have l2007563 := L7 (0) (s 4 + q - 1) (by clear * - hs2007561; omega) (by clear * - hs2007561; omega)
      have A2007564 := loc2u (s 3 - q)
      have w2007565 := Wc (s 3 - q) (s 3) (by ring)
      have w2007566 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs2007567 : ((s 9 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)) := by have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007564 (by clear * - m1 m2 hs2007496; omega) (by clear * - m3 m4 m5 m6 hs2007541; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j6 j7 p2 p3 p6 p7 g2 g6 g7 w2007525 l2007536 w2007539 l2007544 w2007566 hR; omega); (next => clear * - j2 j6 j7 p2 p3 p6 p7 g2 g6 g7 w2007525 l2007536 w2007539 l2007544 w2007566 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2007539 l2007544 w2007547 l2007550 w2007565 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2007539 l2007544 w2007547 l2007550 w2007565 hR; omega)
      clear A2007564
      have l2007568 := L9 (-1) (s 3 - q) (by clear * - hs2007567; omega) (by clear * - hs2007567; omega)
      have l2007569 := L9 (-1) (s 3 - q - 1) (by clear * - hs2007567; omega) (by clear * - hs2007567; omega)
      have A2007570 := loc2u (s 5 - q)
      have w2007571 := Wc (s 5 - q) (s 5) (by ring)
      have w2007572 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      exfalso; (have hR := rU_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007570 (by clear * - m3 m4 hs2007567; omega) (by clear * - m5 m6 hs2007541; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j6 j7 p2 p3 p6 p7 g2 g6 g7 w2007539 l2007544 w2007566 l2007569 w2007571 hR; omega); (next => clear * - j1 j5 p1 g1 g5 w2007526 l2007537 w2007539 l2007544 w2007571 hR; omega); (next => clear * - j1 j5 p1 g1 g5 w2007526 l2007537 w2007539 l2007544 w2007571 hR; omega))
  ·
    have l2007573 := L8 (0) (s 5 + q) (by clear * - hs2007527; omega) (by clear * - hs2007527; omega)
    have l2007574 := L8 (0) (s 5 + q - 1) (by clear * - hs2007527; omega) (by clear * - hs2007527; omega)
    have A2007575 := loc2t (s 1 + q)
    have w2007576 := Wc (s 1) (s 1 + q) (by ring)
    have w2007577 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2007578 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007575 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2007496; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2007577 hR; omega); (next => clear * - j1 g1 w2007577 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j4 j9 k2 p1 p2 p4 p5 p9 p0 g4 g9 w2007526 l2007574 w2007576 w2007577 hR; omega); (next => clear * - j1 j4 p4 p5 g1 g4 w2007494 l2007514 w2007526 l2007574 w2007577 hR; omega); (next => clear * - j1 j4 p4 p5 g1 g4 w2007494 l2007514 w2007526 l2007574 w2007577 hR; omega); (next => clear * - j0 j9 p1 p5 p9 p0 g0 g9 w2007526 l2007574 w2007577 hR; omega); (next => clear * - j0 j9 p1 p5 p9 p0 g0 g9 w2007526 l2007574 w2007577 hR; omega); (next => clear * - j1 j5 g1 g5 w2007494 l2007514 w2007526 l2007574 w2007577 hR; omega); (next => clear * - j1 j5 g1 g5 w2007494 l2007514 w2007526 l2007574 w2007577 hR; omega); (next => clear * - j0 j5 j6 j9 k6 p1 p6 p9 p0 g5 g9 w2007526 l2007574 w2007577 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2007576 w2007577 hR; omega); (next => clear * - hR; omega)
    clear A2007575
    rcases hs2007578 with hs2007578 | hs2007578
    ·
      have l2007579 := L2 (0) (s 1 + q) (by clear * - hs2007578; omega) (by clear * - hs2007578; omega)
      have l2007580 := L2 (0) (s 1 + q - 1) (by clear * - hs2007578; omega) (by clear * - hs2007578; omega)
      have A2007581 := loc2t (s 3 + q)
      have w2007582 := Wc (s 3) (s 3 + q) (by ring)
      have w2007583 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007581 (by clear * - hA m3 m4 m5 m6 m7 hs2007496 hs2007578; omega) (by clear * - m3 m4 hs2007527; omega); clear * - j0 j9 p1 p3 p9 p0 g0 g9 w2007577 l2007580 w2007583 hR; omega)
    ·
      have l2007584 := L7 (0) (s 1 + q) (by clear * - hs2007578; omega) (by clear * - hs2007578; omega)
      have l2007585 := L7 (0) (s 1 + q - 1) (by clear * - hs2007578; omega) (by clear * - hs2007578; omega)
      have A2007586 := loc2t (s 2 + q)
      have w2007587 := Wc (s 2) (s 2 + q) (by ring)
      have w2007588 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2007589 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007586 (by clear * - m1 hs2007578; omega) (by clear * - m2 m3 m4 hs2007527; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j6 j7 p2 p6 p7 g2 g6 g7 w2007525 l2007573 w2007576 l2007584 w2007587 hR; omega); (next => clear * - j2 j6 j7 p2 p6 p7 g2 g6 g7 w2007525 l2007573 w2007576 l2007584 w2007587 hR; omega)
      clear A2007586
      have l2007590 := L7 (0) (s 2 + q) (by clear * - hs2007589; omega) (by clear * - hs2007589; omega)
      have l2007591 := L7 (0) (s 2 + q - 1) (by clear * - hs2007589; omega) (by clear * - hs2007589; omega)
      have A2007592 := loc2t (s 3 + q)
      have w2007593 := Wc (s 3) (s 3 + q) (by ring)
      have w2007594 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2007595 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007592 (by clear * - m1 m2 hs2007578; omega) (by clear * - m3 m4 hs2007527; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j6 j7 p4 p5 p6 p7 g4 g6 g7 w2007525 w2007526 l2007573 l2007574 w2007593 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j6 j7 p2 p3 p6 p7 g2 g6 g7 w2007525 l2007573 w2007576 l2007584 w2007594 hR; omega)
      clear A2007592
      have l2007596 := L8 (0) (s 3 + q) (by clear * - hs2007595; omega) (by clear * - m3 m4 hs2007527; omega)
      have l2007597 := L7 (0) (s 3 + q - 1) (by clear * - m1 m2 hs2007578; omega) (by clear * - hs2007595; omega)
      have A2007598 := loc2t (s 4 + q)
      have w2007599 := Wc (s 4) (s 4 + q) (by ring)
      have w2007600 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2007601 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - m3 m4 hs2007527 hs2007595; omega
      clear A2007598
      have l2007602 := L8 (0) (s 4 + q) (by clear * - hs2007601; omega) (by clear * - hs2007601; omega)
      have l2007603 := L8 (0) (s 4 + q - 1) (by clear * - hs2007601; omega) (by clear * - hs2007601; omega)
      have A2007604 := loc2u (s 3 - q)
      have w2007605 := Wc (s 3 - q) (s 3) (by ring)
      have w2007606 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007604 (by clear * - m1 m2 hs2007496; omega) (by clear * - m3 m4 m5 m6 hs2007578; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j6 j7 p2 p3 p6 p7 g2 g6 g7 w2007525 l2007573 w2007576 l2007584 w2007606 hR; omega); (next => clear * - j2 j6 j7 p2 p3 p6 p7 g2 g6 g7 w2007525 l2007573 w2007576 l2007584 w2007606 hR; omega); (next => clear * - j2 j4 j6 j7 p2 p3 p4 p5 p6 p7 g2 g4 g6 g7 w2007525 w2007526 l2007573 l2007574 w2007576 l2007584 w2007605 w2007606 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2007576 l2007584 w2007587 l2007590 w2007605 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2007576 l2007584 w2007587 l2007590 w2007605 hR; omega))
  ·
    have l2007607 := L9 (0) (s 5 + q) (by clear * - hs2007527; omega) (by clear * - hs2007527; omega)
    have l2007608 := L9 (0) (s 5 + q - 1) (by clear * - hs2007527; omega) (by clear * - hs2007527; omega)
    have A2007609 := loc2t (s 1 + q)
    have w2007610 := Wc (s 1) (s 1 + q) (by ring)
    have w2007611 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2007612 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 3 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007609 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2007520; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2007611 hR; omega); (next => clear * - j1 g1 w2007611 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p5 p0 g1 g3 g4 w2007526 l2007608 w2007611 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p5 p0 g1 g3 g4 w2007526 l2007608 w2007611 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 p1 p0 g0 g5 w2007526 l2007608 w2007611 hR; omega); (next => clear * - j0 j5 p1 p0 g0 g5 w2007526 l2007608 w2007611 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2007610 w2007611 hR; omega); (next => clear * - j6 j7 j9 p6 p7 p9 g6 g7 g9 w2007494 l2007514 w2007525 l2007607 w2007610 hR; omega)
    clear A2007609
    rcases hs2007612 with hs2007612 | hs2007612 | hs2007612 | hs2007612 | hs2007612
    ·
      have l2007613 := L2 (0) (s 1 + q) (by clear * - hs2007612; omega) (by clear * - hs2007612; omega)
      have l2007614 := L2 (0) (s 1 + q - 1) (by clear * - hs2007612; omega) (by clear * - hs2007612; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p9 p0 g0 g9 w2007494 l2007514 w2007610 w2007611 l2007613 l2007614; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2007610 w2007611 l2007613 l2007614; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w2007610 l2007613; omega
      have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j9 k4 p1 p3 p4 p5 p9 p0 g3 g5 g9 w2007494 l2007514 w2007525 l2007607 w2007610 w2007611 l2007613 l2007614; omega
      have e4 : v 4 = -1 := by clear * - j0 j9 k4 p1 p9 p0 g4 g9 w2007494 l2007514 w2007610 w2007611 l2007613 l2007614; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w2007525 w2007526 l2007607 l2007608; omega
      have e6 : v 6 = -1 := by clear * - j0 j9 k6 p1 p9 p0 g6 g9 w2007494 l2007514 w2007610 w2007611 l2007613 l2007614; omega
      have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p9 p0 g7 g9 w2007494 l2007514 w2007610 w2007611 l2007613 l2007614; omega
      have e8 : v 8 = 2 := by clear * - j6 j7 j8 j9 p1 p6 p7 p8 p9 g6 g7 g9 w2007494 w2007495 l2007514 l2007515 w2007525 l2007607 w2007610 w2007611 l2007613 l2007614; omega
      have e9 : v 9 = -1 := by clear * - j0 j9 k9 p1 p9 p0 g9 w2007494 l2007514 w2007610 w2007611 l2007613 l2007614; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
    ·
      have l2007615 := L3 (0) (s 1 + q) (by clear * - hs2007612; omega) (by clear * - m3 hs2007612; omega)
      have l2007616 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs2007612; omega) (by clear * - hs2007612; omega)
      have A2007617 := loc2t (s 0 + q)
      have w2007618 := Wc (s 0) (s 0 + q) (by ring)
      have w2007619 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2007620 : s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007617 (by clear * - m8 m9 hlast hs2007520; omega) (by clear * - m0 hs2007612; omega); rcases hR with hR | hR | hR; (next => clear * - j1 p1 g1 w2007618 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A2007617
      rcases hs2007620 with hs2007620 | hs2007620
      ·
        have l2007621 := L2 (0) (s 0 + q) (by clear * - hs2007620; omega) (by clear * - m0 hs2007612; omega)
        have l2007622 := L1 (0) (s 0 + q - 1) (by clear * - m8 hs2007496 hs2007527; omega) (by clear * - hs2007620; omega)
        have A2007623 := loc2t (s 2 + q)
        have w2007624 := Wc (s 2) (s 2 + q) (by ring)
        have w2007625 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
        have hs2007626 : s 2 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007623 (by clear * - hA m3 m4 hs2007496 hs2007527 hs2007612 hs2007620; omega) (by clear * - m2 m3 m4 hs2007527; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2007611 l2007616 w2007624 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
        clear A2007623
        rcases hs2007626 with hs2007626 | hs2007626
        ·
          have l2007627 := L9 (0) (s 2 + q) (by clear * - hs2007626; omega) (by clear * - m2 m3 m4 hs2007527; omega)
          have l2007628 := L8 (0) (s 2 + q - 1) (by clear * - m8 hs2007626; omega) (by clear * - hs2007626; omega)
          have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2007611 l2007616 w2007624 l2007627; omega
          have e1 : v 1 = 1 := by clear * - j1 p0 g1 w2007611 l2007616 w2007619 l2007622 w2007624 l2007627; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2007611 l2007616 w2007624 l2007627; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p0 g3 w2007610 l2007615 w2007619 l2007622 w2007624 l2007627; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p1 p0 g4 w2007611 l2007616 w2007624 l2007627; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w2007525 w2007526 l2007607 l2007608; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p1 p0 g6 w2007611 l2007616 w2007624 l2007627; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w2007611 l2007616 w2007624 l2007627; omega
          have e8 : v 8 = 2 := by clear * - j6 j7 j8 j9 p1 p6 p7 p8 p9 p0 g6 g7 g9 w2007494 w2007495 l2007514 l2007515 w2007525 l2007607 w2007611 l2007616 w2007619 l2007622 w2007624 l2007627; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p1 p0 g9 w2007611 l2007616 w2007624 l2007627; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
        ·
          have l2007629 := L9 (0) (s 2 + q) (by clear * - hs2007626; omega) (by clear * - hs2007626; omega)
          have l2007630 := L9 (0) (s 2 + q - 1) (by clear * - hs2007626; omega) (by clear * - hs2007626; omega)
          have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2007611 l2007616 w2007624 l2007629; omega
          have e1 : v 1 = 1 := by clear * - j1 p0 g1 w2007611 l2007616 w2007619 l2007622 w2007624 l2007629; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2007611 l2007616 w2007624 l2007629; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p0 g3 w2007610 l2007615 w2007619 l2007622 w2007624 l2007629; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p1 p0 g4 w2007611 l2007616 w2007624 l2007629; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w2007525 w2007526 l2007607 l2007608; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p1 p0 g6 w2007611 l2007616 w2007624 l2007629; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w2007611 l2007616 w2007624 l2007629; omega
          have e8 : v 8 = 2 := by clear * - j6 j7 j8 j9 p1 p6 p7 p8 p9 p0 g6 g7 g9 w2007494 w2007495 l2007514 l2007515 w2007525 l2007607 w2007611 l2007616 w2007619 l2007622 w2007624 l2007629; omega
          have e9 : v 9 = -1 := by clear * - j0 k9 p1 p0 g9 w2007611 l2007616 w2007624 l2007629; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
      ·
        have l2007631 := L2 (0) (s 0 + q) (by clear * - hs2007620; omega) (by clear * - hs2007620; omega)
        have l2007632 := L2 (0) (s 0 + q - 1) (by clear * - hs2007620; omega) (by clear * - hs2007620; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w2007611 l2007616 w2007619 l2007632; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w2007611 l2007616 w2007619 l2007632; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w2007611 l2007616 w2007619 l2007632; omega
        have e3 : v 3 = 1 := by clear * - j0 j2 j3 k2 p1 p2 p3 g3 w2007610 w2007611 l2007615 l2007616 w2007619 l2007632; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p1 g4 w2007611 l2007616 w2007619 l2007632; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w2007525 w2007526 l2007607 l2007608; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w2007611 l2007616 w2007619 l2007632; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w2007611 l2007616 w2007619 l2007632; omega
        have e8 : v 8 = 2 := by clear * - j0 j2 j6 j7 j8 j9 k2 p1 p2 p6 p7 p8 p9 g6 g7 g9 w2007494 w2007495 l2007514 l2007515 w2007525 l2007607 w2007611 l2007616 w2007619 l2007632; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p1 g9 w2007611 l2007616 w2007619 l2007632; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
    ·
      have l2007633 := L4 (0) (s 1 + q) (by clear * - hs2007612; omega) (by clear * - hs2007612; omega)
      have l2007634 := L4 (0) (s 1 + q - 1) (by clear * - hs2007612; omega) (by clear * - hs2007612; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p5 p0 g0 w2007526 l2007608 w2007611 l2007634; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2007610 w2007611 l2007633 l2007634; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p5 p0 g2 w2007526 l2007608 w2007611 l2007634; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 w2007526 l2007608 w2007611 l2007634; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p1 p5 p0 g4 w2007526 l2007608 w2007611 l2007634; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w2007525 w2007526 l2007607 l2007608; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p1 p5 p0 g6 w2007526 l2007608 w2007611 l2007634; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p5 p0 g7 w2007526 l2007608 w2007611 l2007634; omega
      have e8 : v 8 = 2 := by clear * - j6 j7 j8 j9 p1 p6 p7 p8 p9 g6 g7 g9 w2007494 w2007495 l2007514 l2007515 w2007525 l2007607 w2007610 w2007611 l2007633 l2007634; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p5 p0 g9 w2007526 l2007608 w2007611 l2007634; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
    ·
      have l2007635 := L5 (0) (s 1 + q) (by clear * - hs2007612; omega) (by clear * - m5 hs2007612; omega)
      have l2007636 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs2007612; omega) (by clear * - hs2007612; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p5 p0 g0 w2007526 l2007608 w2007611 l2007636; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 w2007526 l2007608 w2007611 l2007636; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p5 p0 g2 w2007526 l2007608 w2007611 l2007636; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 w2007526 l2007608 w2007611 l2007636; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p1 p5 p0 g4 w2007526 l2007608 w2007611 l2007636; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w2007525 w2007526 l2007607 l2007608; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p1 p5 p0 g6 w2007526 l2007608 w2007611 l2007636; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p5 p0 g7 w2007526 l2007608 w2007611 l2007636; omega
      have e8 : v 8 = 2 := by clear * - j0 j6 j7 j8 j9 k9 p1 p5 p6 p7 p8 p9 p0 g6 g7 g9 w2007495 l2007515 w2007525 w2007526 l2007607 l2007608 w2007611 l2007636; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p5 p0 g9 w2007526 l2007608 w2007611 l2007636; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
    ·
      have l2007637 := L6 (0) (s 1 + q) (by clear * - hs2007612; omega) (by clear * - hs2007612; omega)
      have l2007638 := L6 (0) (s 1 + q - 1) (by clear * - hs2007612; omega) (by clear * - hs2007612; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p9 p0 g0 g9 w2007494 l2007514 w2007610 w2007611 l2007637 l2007638; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2007610 w2007611 l2007637 l2007638; omega
      have e2 : v 2 = -1 := by clear * - j0 j9 k2 p1 p9 p0 g2 g9 w2007494 l2007514 w2007610 w2007611 l2007637 l2007638; omega
      have e3 : v 3 = 1 := by clear * - j0 j2 j3 j4 j5 j9 k2 k4 p1 p2 p3 p4 p5 p9 p0 g3 g5 g9 w2007494 l2007514 w2007525 l2007607 w2007610 w2007611 l2007637 l2007638; omega
      have e4 : v 4 = -1 := by clear * - j0 j9 k4 p1 p9 p0 g4 g9 w2007494 l2007514 w2007610 w2007611 l2007637 l2007638; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w2007525 w2007526 l2007607 l2007608; omega
      have e6 : v 6 = -1 := by clear * - j0 j9 k6 p1 p9 p0 g6 g9 w2007494 l2007514 w2007610 w2007611 l2007637 l2007638; omega
      have e7 : v 7 = -1 := by clear * - j7 p1 p7 p8 g7 w2007495 l2007515 w2007611 l2007638; omega
      have e8 : v 8 = 2 := by clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g9 w2007494 w2007495 l2007514 l2007515 w2007610 w2007611 l2007637 l2007638; omega
      have e9 : v 9 = -1 := by clear * - j6 j9 p6 p9 g6 g9 w2007494 l2007514 w2007525 l2007607 w2007610 l2007637; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74

theorem sub2007516 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2007496 : s 8 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2007494 := Wc (s 8) (s 8 + q) (by ring)
  have w2007495 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l2007514 := L1 (1) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - m1 hs2007496; omega)
  have l2007515 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs2007496; omega) (by clear * - hs2007496; omega)
  have A2007517 := loc2u (s 1 - q)
  have w2007518 := Wc (s 1 - q) (s 1) (by ring)
  have w2007519 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs2007520 : s 1 - q = (s 8 - 1 * K) := by clear * - hs2007496; omega
  clear A2007517
  have l2007521 := L8 (-1) (s 1 - q) (by clear * - hs2007496; omega) (by clear * - m8 hs2007496; omega)
  have l2007522 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs2007496; omega) (by clear * - hs2007520; omega)
  exact sub2007523 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2007496 hs2007520

theorem sub2007723 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2007496 : s 8 + q = (s 3 + 1 * K))
    (hs2007713 : s 3 - q = (s 8 - 1 * K))
    (hs2007720 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2007494 := Wc (s 8) (s 8 + q) (by ring)
  have w2007495 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l2007707 := L3 (1) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - m3 hs2007496; omega)
  have l2007708 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs2007496; omega) (by clear * - hs2007496; omega)
  have w2007711 := Wc (s 3 - q) (s 3) (by ring)
  have w2007712 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l2007714 := L8 (-1) (s 3 - q) (by clear * - hs2007496; omega) (by clear * - m8 hs2007496; omega)
  have l2007715 := L7 (-1) (s 3 - q - 1) (by clear * - m7 hs2007496; omega) (by clear * - hs2007713; omega)
  have w2007718 := Wc (s 1) (s 1 + q) (by ring)
  have w2007719 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2007721 := L4 (0) (s 1 + q) (by clear * - hs2007720; omega) (by clear * - hs2007720; omega)
  have l2007722 := L4 (0) (s 1 + q - 1) (by clear * - hs2007720; omega) (by clear * - hs2007720; omega)
  have A2007724 := loc2t (s 0 + q)
  have w2007725 := Wc (s 0) (s 0 + q) (by ring)
  have w2007726 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2007727 : s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007724 (by clear * - m8 m9 hlast hs2007496; omega) (by clear * - m0 hs2007720; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007725 w2007726 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A2007724
  rcases hs2007727 with hs2007727 | hs2007727
  ·
    have l2007728 := L4 (0) (s 0 + q) (by clear * - hs2007727; omega) (by clear * - m0 hs2007720; omega)
    have l2007729 := L3 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs2007496; omega) (by clear * - hs2007727; omega)
    have A2007730 := loc2t (s 9 + q)
    have w2007731 := Wc (s 9) (s 9 + q) (by ring)
    have w2007732 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs2007733 : ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by clear * - m8 m9 hlast hs2007496 hs2007727; omega
    clear A2007730
    have l2007734 := L3 (1) (s 9 + q) (by clear * - hs2007733; omega) (by clear * - hs2007733; omega)
    have l2007735 := L3 (1) (s 9 + q - 1) (by clear * - hs2007733; omega) (by clear * - hs2007733; omega)
    have A2007736 := loc2u (s 4 - q)
    have w2007737 := Wc (s 4 - q) (s 4) (by ring)
    have w2007738 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2007739 : s 4 - q = (s 0 + 0 * K) := by clear * - hs2007727; omega
    clear A2007736
    have l2007740 := L0 (0) (s 4 - q) (by clear * - hs2007727; omega) (by clear * - hs2007720; omega)
    have l2007741 := L9 (-1) (s 4 - q - 1) (by clear * - hs2007733; omega) (by clear * - hs2007727; omega)
    have A2007742 := loc2u (s 5 - q)
    have w2007743 := Wc (s 5 - q) (s 5) (by ring)
    have w2007744 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2007745 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) ∨ s 5 - q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by have hR := rU_24_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007742 (by clear * - hs2007720; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w2007718 l2007721 w2007743 hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w2007718 l2007721 w2007743 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 p5 g5 w2007743 hR; omega); (next => clear * - j5 p5 g5 w2007743 hR; omega)
    clear A2007742
    rcases hs2007745 with hs2007745 | hs2007745 | hs2007745
    ·
      have l2007746 := L1 (0) (s 5 - q) (by clear * - hs2007720; omega) (by clear * - hs2007745; omega)
      have l2007747 := L1 (0) (s 5 - q - 1) (by clear * - hs2007720; omega) (by clear * - hs2007745; omega)
      have A2007748 := loc2t (s 3 + q)
      have w2007749 := Wc (s 3) (s 3 + q) (by ring)
      have w2007750 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2007751 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007748 (by clear * - m2 hs2007745; omega) (by clear * - hq1 hs2007496; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j5 p2 p3 p5 g2 g5 w2007718 l2007721 w2007750 hR; omega); (next => clear * - j2 j5 p2 p3 p5 g2 g5 w2007718 l2007721 w2007750 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 p7 g3 g7 w2007749 w2007750 hR; omega); (next => clear * - j0 j2 j3 j6 j7 k2 p1 p2 p3 p6 p7 g3 g6 g7 w2007718 w2007719 l2007721 l2007722 w2007726 l2007729 w2007743 l2007746 w2007749 hR; omega)
      clear A2007748
      have l2007752 := L6 (0) (s 3 + q) (by clear * - hs2007751; omega) (by clear * - hs2007751; omega)
      have l2007753 := L6 (0) (s 3 + q - 1) (by clear * - hs2007751; omega) (by clear * - hs2007751; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 j9 p1 p2 p3 p9 p0 g0 g2 g9 w2007494 l2007707 w2007718 w2007719 l2007721 l2007722 w2007749 w2007750 l2007752 l2007753; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2007718 w2007719 l2007721 l2007722; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 p3 g2 w2007718 w2007719 l2007721 l2007722 w2007726 l2007729 w2007749 w2007750 l2007752 l2007753; omega
      have e3 : v 3 = 1 := by clear * - j3 g3 w2007749 w2007750 l2007752 l2007753; omega
      have e4 : v 4 = -1 := by clear * - j2 j4 p2 p3 p4 g2 g4 w2007718 l2007721 w2007749 w2007750 l2007752 l2007753; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w2007718 l2007721 w2007743 l2007746; omega
      have e6 : v 6 = -1 := by clear * - j0 j6 k6 p1 p6 g6 w2007718 w2007719 l2007721 l2007722 w2007726 l2007729 w2007743 l2007746 w2007749 l2007752; omega
      have e7 : v 7 = -1 := by clear * - j7 p3 p7 p8 g7 w2007495 l2007708 w2007750 l2007753; omega
      have e8 : v 8 = 2 := by clear * - j0 j2 j7 j8 j9 p1 p2 p3 p7 p8 p9 p0 g0 g2 g7 g9 w2007494 w2007495 l2007707 l2007708 w2007718 w2007719 l2007721 l2007722 w2007749 w2007750 l2007752 l2007753; omega
      have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2007494 l2007707 w2007726 l2007729; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
    ·
      have l2007754 := L3 (0) (s 5 - q) (by clear * - hs2007745; omega) (by clear * - hs2007733 hs2007745; omega)
      have l2007755 := L2 (0) (s 5 - q - 1) (by clear * - m2 hs2007745; omega) (by clear * - hs2007745; omega)
      have A2007756 := loc2t (s 2 + q)
      have w2007757 := Wc (s 2) (s 2 + q) (by ring)
      have w2007758 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2007759 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - m1 m2 hs2007720 hs2007745; omega
      clear A2007756
      have l2007760 := L4 (0) (s 2 + q) (by clear * - hs2007759; omega) (by clear * - hs2007759; omega)
      have l2007761 := L4 (0) (s 2 + q - 1) (by clear * - hs2007759; omega) (by clear * - hs2007759; omega)
      have A2007762 := loc2t (s 3 + q)
      have w2007763 := Wc (s 3) (s 3 + q) (by ring)
      have w2007764 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2007765 : s 3 + q = (s 5 + 0 * K) := by clear * - hs2007745; omega
      clear A2007762
      have l2007766 := L5 (0) (s 3 + q) (by clear * - hs2007745; omega) (by clear * - m5 hs2007745; omega)
      have l2007767 := L4 (0) (s 3 + q - 1) (by clear * - m1 m2 hs2007720; omega) (by clear * - hs2007745; omega)
      have A2007768 := loc2u (s 8 - q)
      have w2007769 := Wc (s 8 - q) (s 8) (by ring)
      have w2007770 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
      exfalso; (have hR := rU_28_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007768 (by clear * - hq1 hs2007496; omega) (by clear * - hA m0 m1 m8 m9 hlast hs2007496 hs2007745 hs2007759; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007743 l2007754 w2007770 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007743 l2007754 w2007770 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2007719 l2007722 w2007769 hR; omega))
    ·
      have l2007771 := L3 (0) (s 5 - q) (by clear * - hs2007745; omega) (by clear * - hs2007745; omega)
      have l2007772 := L3 (0) (s 5 - q - 1) (by clear * - hs2007745; omega) (by clear * - hs2007745; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p5 p9 p0 g0 g9 w2007494 l2007707 w2007719 l2007722 w2007744 l2007772; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2007718 w2007719 l2007721 l2007722; omega
      have e2 : v 2 = -1 := by clear * - j0 j9 k2 p1 p5 p9 p0 g2 g9 w2007494 l2007707 w2007719 l2007722 w2007744 l2007772; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p5 p9 p0 g1 g3 g9 w2007494 l2007707 w2007719 l2007722 w2007744 l2007772; omega
      have e4 : v 4 = -1 := by clear * - j4 p4 p5 g4 w2007744 l2007772; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w2007743 w2007744 l2007771 l2007772; omega
      have e6 : v 6 = -1 := by clear * - j0 j9 k6 p1 p5 p9 p0 g6 g9 w2007494 l2007707 w2007719 l2007722 w2007744 l2007772; omega
      have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p5 p9 p0 g7 g9 w2007494 l2007707 w2007719 l2007722 w2007744 l2007772; omega
      have e8 : v 8 = 2 := by clear * - j0 j1 j2 j6 j7 j8 j9 k2 p1 p2 p5 p6 p7 p8 p9 p0 g1 g6 g7 g9 w2007494 w2007495 l2007707 l2007708 w2007719 l2007722 w2007743 w2007744 l2007771 l2007772; omega
      have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2007494 l2007707 w2007726 l2007729; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
  ·
    have l2007773 := L4 (0) (s 0 + q) (by clear * - hs2007727; omega) (by clear * - hs2007727; omega)
    have l2007774 := L4 (0) (s 0 + q - 1) (by clear * - hs2007727; omega) (by clear * - hs2007727; omega)
    have A2007775 := loc2t (s 5 + q)
    have w2007776 := Wc (s 5) (s 5 + q) (by ring)
    have w2007777 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2007778 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 8 + 0 * K) ∨ ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) ∨ s 5 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_12_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007775 (by clear * - hq1 hq2; omega) (by clear * - m5 m6 m7 hs2007713; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w2007777 hR; omega); (next => clear * - j5 g5 w2007777 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j7 p7 g5 g7 w2007776 w2007777 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w2007776 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j9 p1 p5 p9 p0 g0 g9 w2007719 l2007722 w2007777 hR; omega); (next => clear * - j0 j9 p1 p5 p9 p0 g0 g9 w2007719 l2007722 w2007777 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2007726 l2007774 w2007776 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2007718 l2007721 w2007776 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w2007718 l2007721 w2007776 hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w2007718 l2007721 w2007776 hR; omega)
    clear A2007775
    rcases hs2007778 with hs2007778 | hs2007778 | hs2007778 | hs2007778 | hs2007778
    ·
      have l2007779 := L6 (0) (s 5 + q) (by clear * - hs2007778; omega) (by clear * - hs2007778; omega)
      have l2007780 := L6 (0) (s 5 + q - 1) (by clear * - hs2007778; omega) (by clear * - hs2007778; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 g0 w2007719 l2007722 w2007726 l2007774; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2007718 w2007719 l2007721 l2007722; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w2007719 l2007722 w2007726 l2007774; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w2007719 l2007722 w2007726 l2007774; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p1 g4 w2007719 l2007722 w2007726 l2007774; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w2007776 w2007777 l2007779 l2007780; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w2007719 l2007722 w2007726 l2007774; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w2007719 l2007722 w2007726 l2007774; omega
      have e8 : v 8 = 2 := by clear * - j0 j1 j2 j7 j8 j9 k2 k9 p1 p2 p5 p7 p8 p9 p0 g1 g7 g9 w2007495 l2007708 w2007719 l2007722 w2007726 l2007774 w2007777 l2007780; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 g9 w2007719 l2007722 w2007726 l2007774; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
    ·
      have l2007781 := L8 (0) (s 5 + q) (by clear * - hs2007778; omega) (by clear * - m8 hs2007778; omega)
      have l2007782 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs2007778; omega) (by clear * - hs2007778; omega)
      have A2007783 := loc2t (s 3 + q)
      have w2007784 := Wc (s 3) (s 3 + q) (by ring)
      have w2007785 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2007786 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007783 (by clear * - hq2 hs2007713 hs2007778; omega) (by clear * - hq1 hs2007713; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j5 p2 p3 p5 g2 g5 w2007718 l2007721 w2007785 hR; omega); (next => clear * - j2 j5 p2 p3 p5 g2 g5 w2007718 l2007721 w2007785 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 p7 g3 g7 w2007784 w2007785 hR; omega); (next => clear * - hR; omega)
      clear A2007783
      rcases hs2007786 with hs2007786 | hs2007786
      ·
        have l2007787 := L6 (0) (s 3 + q) (by clear * - hs2007786; omega) (by clear * - hs2007786; omega)
        have l2007788 := L6 (0) (s 3 + q - 1) (by clear * - hs2007786; omega) (by clear * - hs2007786; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w2007719 l2007722 w2007726 l2007774; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w2007718 w2007719 l2007721 l2007722; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w2007719 l2007722 w2007726 l2007774; omega
        have e3 : v 3 = 1 := by clear * - j3 g3 w2007784 w2007785 l2007787 l2007788; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p1 g4 w2007719 l2007722 w2007726 l2007774; omega
        have e5 : v 5 = 1 := by clear * - j0 j2 j5 j6 k6 p1 p2 p3 p5 p6 g2 g5 w2007718 w2007719 l2007721 l2007722 w2007726 l2007774 w2007785 l2007788; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w2007719 l2007722 w2007726 l2007774; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w2007719 l2007722 w2007726 l2007774; omega
        have e8 : v 8 = 2 := by clear * - j0 j1 j2 j7 j8 j9 k2 k9 p1 p2 p3 p7 p8 p9 p0 g1 g2 g7 g9 w2007495 l2007708 w2007718 w2007719 l2007721 l2007722 w2007726 l2007774 w2007785 l2007788; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p1 g9 w2007719 l2007722 w2007726 l2007774; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
      ·
        have l2007789 := L7 (0) (s 3 + q) (by clear * - hs2007786; omega) (by clear * - hs2007786; omega)
        have l2007790 := L7 (0) (s 3 + q - 1) (by clear * - hs2007786; omega) (by clear * - hs2007786; omega)
        have A2007791 := loc2t (s 4 + q)
        have w2007792 := Wc (s 4) (s 4 + q) (by ring)
        have w2007793 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
        have hs2007794 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m3 hs2007720 hs2007778 hs2007786; omega
        clear A2007791
        have l2007795 := L7 (0) (s 4 + q) (by clear * - hs2007794; omega) (by clear * - hs2007794; omega)
        have l2007796 := L7 (0) (s 4 + q - 1) (by clear * - hs2007794; omega) (by clear * - hs2007794; omega)
        have A2007797 := loc2u (s 1 - q)
        have w2007798 := Wc (s 1 - q) (s 1) (by ring)
        have w2007799 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs2007800 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by have hR := rU_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007797 (by clear * - m0 m8 m9 hlast hs2007778; omega) (by clear * - m5 m6 hs2007496 hs2007720 hs2007786; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j5 p5 g1 g5 w2007718 l2007721 w2007799 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2007718 l2007721 w2007799 hR; omega); (next => clear * - j0 j1 j2 j3 j5 j7 k2 p1 p2 p3 p5 p7 g1 g3 g5 g7 w2007494 l2007707 w2007726 l2007774 w2007776 l2007781 w2007784 l2007789 w2007799 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2007798 w2007799 hR; omega); (next => clear * - hR; omega)
        clear A2007797
        have l2007801 := L7 (-1) (s 1 - q) (by clear * - hs2007800; omega) (by clear * - hs2007800; omega)
        have l2007802 := L7 (-1) (s 1 - q - 1) (by clear * - hs2007800; omega) (by clear * - hs2007800; omega)
        have A2007803 := loc2u (s 2 - q)
        have w2007804 := Wc (s 2 - q) (s 2) (by ring)
        have w2007805 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
        have hs2007806 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 8 - 1 * K)) := by clear * - m1 m2 hs2007496 hs2007800; omega
        clear A2007803
        have l2007807 := L7 (-1) (s 2 - q) (by clear * - hs2007806; omega) (by clear * - hs2007806; omega)
        have l2007808 := L7 (-1) (s 2 - q - 1) (by clear * - hs2007806; omega) (by clear * - hs2007806; omega)
        have A2007809 := loc2u (s 5 - q)
        have w2007810 := Wc (s 5 - q) (s 5) (by ring)
        have w2007811 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
        exfalso; (have hR := rU_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007809 (by clear * - hs2007720; omega) (by clear * - m5 m6 hs2007786; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 p6 p7 g6 g7 w2007798 l2007801 w2007810 hR; omega); (next => clear * - j3 j5 p3 g3 g5 w2007777 l2007782 w2007784 l2007789 w2007810 hR; omega); (next => clear * - j3 j5 p3 g3 g5 w2007777 l2007782 w2007784 l2007789 w2007810 hR; omega))
    ·
      have l2007812 := L9 (0) (s 5 + q) (by clear * - hs2007778; omega) (by clear * - hs2007778; omega)
      have l2007813 := L9 (0) (s 5 + q - 1) (by clear * - hs2007778; omega) (by clear * - hs2007778; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 g0 w2007719 l2007722 w2007726 l2007774; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2007718 w2007719 l2007721 l2007722; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w2007719 l2007722 w2007726 l2007774; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w2007719 l2007722 w2007726 l2007774; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p1 g4 w2007719 l2007722 w2007726 l2007774; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 p0 g5 w2007726 l2007774 w2007776 l2007812; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w2007719 l2007722 w2007726 l2007774; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w2007719 l2007722 w2007726 l2007774; omega
      have e8 : v 8 = 2 := by clear * - j0 j1 j2 j4 j6 j7 j8 j9 k2 k4 p1 p2 p4 p6 p7 p8 p9 g1 g6 g7 g9 w2007494 w2007495 l2007707 l2007708 w2007719 l2007722 w2007726 l2007774 w2007776 l2007812; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 g9 w2007719 l2007722 w2007726 l2007774; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
    ·
      have l2007814 := L1 (1) (s 5 + q) (by clear * - hs2007778; omega) (by clear * - m1 hs2007778; omega)
      have l2007815 := L0 (1) (s 5 + q - 1) (by clear * - m0 hs2007778; omega) (by clear * - hs2007778; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 g0 w2007719 l2007722 w2007726 l2007774; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2007718 w2007719 l2007721 l2007722; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w2007719 l2007722 w2007726 l2007774; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w2007719 l2007722 w2007726 l2007774; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p1 g4 w2007719 l2007722 w2007726 l2007774; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w2007718 l2007721 w2007776 l2007814; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w2007719 l2007722 w2007726 l2007774; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w2007719 l2007722 w2007726 l2007774; omega
      have e8 : v 8 = 2 := by clear * - j0 j1 j2 j6 j7 j8 j9 k2 k9 p1 p2 p6 p7 p8 p9 p0 g1 g6 g7 g9 w2007495 l2007708 w2007718 w2007719 l2007721 l2007722 w2007726 l2007774 w2007776 l2007814; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 g9 w2007719 l2007722 w2007726 l2007774; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
    ·
      have l2007816 := L1 (1) (s 5 + q) (by clear * - hs2007778; omega) (by clear * - hs2007778; omega)
      have l2007817 := L1 (1) (s 5 + q - 1) (by clear * - hs2007778; omega) (by clear * - hs2007778; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 g0 w2007719 l2007722 w2007726 l2007774; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2007718 w2007719 l2007721 l2007722; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w2007719 l2007722 w2007726 l2007774; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w2007719 l2007722 w2007726 l2007774; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p1 g4 w2007719 l2007722 w2007726 l2007774; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w2007718 l2007721 w2007776 l2007816; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w2007719 l2007722 w2007726 l2007774; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w2007719 l2007722 w2007726 l2007774; omega
      have e8 : v 8 = 2 := by clear * - j0 j1 j2 j6 j7 j8 j9 k2 k9 p1 p2 p6 p7 p8 p9 p0 g1 g6 g7 g9 w2007495 l2007708 w2007718 w2007719 l2007721 l2007722 w2007726 l2007774 w2007776 l2007816; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 g9 w2007719 l2007722 w2007726 l2007774; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74

theorem sub2007716 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2007496 : s 8 + q = (s 3 + 1 * K))
    (hs2007713 : s 3 - q = (s 8 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2007494 := Wc (s 8) (s 8 + q) (by ring)
  have w2007495 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l2007707 := L3 (1) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - m3 hs2007496; omega)
  have l2007708 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs2007496; omega) (by clear * - hs2007496; omega)
  have w2007711 := Wc (s 3 - q) (s 3) (by ring)
  have w2007712 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l2007714 := L8 (-1) (s 3 - q) (by clear * - hs2007496; omega) (by clear * - m8 hs2007496; omega)
  have l2007715 := L7 (-1) (s 3 - q - 1) (by clear * - m7 hs2007496; omega) (by clear * - hs2007713; omega)
  have A2007717 := loc2t (s 1 + q)
  have w2007718 := Wc (s 1) (s 1 + q) (by ring)
  have w2007719 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs2007720 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007717 (by clear * - m0 m8 m9 hlast hs2007496; omega) (by clear * - hq1 m1 m2 hs2007496; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p9 p0 g1 g3 g9 w2007494 l2007707 w2007719 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2007718 w2007719 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j9 k4 p1 p4 p5 p9 p0 g5 g9 w2007494 l2007707 w2007719 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2007718 w2007719 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2007718 w2007719 hR; omega); (next => clear * - hR; omega)
  clear A2007717
  rcases hs2007720 with hs2007720 | hs2007720 | hs2007720 | hs2007720
  ·
    have l2007721 := L4 (0) (s 1 + q) (by clear * - hs2007720; omega) (by clear * - hs2007720; omega)
    have l2007722 := L4 (0) (s 1 + q - 1) (by clear * - hs2007720; omega) (by clear * - hs2007720; omega)
    exact sub2007723 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2007496 hs2007713 hs2007720
  ·
    have l2007818 := L5 (0) (s 1 + q) (by clear * - hs2007720; omega) (by clear * - m5 hs2007720; omega)
    have l2007819 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs2007720; omega) (by clear * - hs2007720; omega)
    have A2007820 := loc2t (s 0 + q)
    have w2007821 := Wc (s 0) (s 0 + q) (by ring)
    have w2007822 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2007823 : s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007820 (by clear * - m8 m9 hlast hs2007713; omega) (by clear * - m0 hs2007720; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007821 w2007822 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A2007820
    rcases hs2007823 with hs2007823 | hs2007823
    ·
      have l2007824 := L4 (0) (s 0 + q) (by clear * - hs2007823; omega) (by clear * - m0 hs2007720; omega)
      have l2007825 := L3 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs2007496; omega) (by clear * - hs2007823; omega)
      have A2007826 := loc2t (s 9 + q)
      have w2007827 := Wc (s 9) (s 9 + q) (by ring)
      have w2007828 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      have hs2007829 : ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by clear * - m8 m9 hlast hs2007496 hs2007823; omega
      clear A2007826
      have l2007830 := L3 (1) (s 9 + q) (by clear * - hs2007829; omega) (by clear * - hs2007829; omega)
      have l2007831 := L3 (1) (s 9 + q - 1) (by clear * - hs2007829; omega) (by clear * - hs2007829; omega)
      have A2007832 := loc2u (s 1 - q)
      have w2007833 := Wc (s 1 - q) (s 1) (by ring)
      have w2007834 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs2007835 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by have hR := rU_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007832 (by clear * - hq1 hs2007720; omega) (by clear * - m1 m2 hs2007496; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 j9 k4 p1 p4 p5 p9 p0 g5 g9 w2007494 l2007707 w2007834 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2007833 w2007834 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2007833 w2007834 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w2007718 l2007818 w2007833 hR; omega)
      clear A2007832
      have l2007836 := L6 (-1) (s 1 - q) (by clear * - hs2007835; omega) (by clear * - hs2007835; omega)
      have l2007837 := L6 (-1) (s 1 - q - 1) (by clear * - hs2007835; omega) (by clear * - hs2007835; omega)
      have A2007838 := loc2t (s 3 + q)
      have w2007839 := Wc (s 3) (s 3 + q) (by ring)
      have w2007840 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2007841 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007838 (by clear * - m1 m2 hs2007720; omega) (by clear * - hq1 hs2007713; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j6 p2 p3 p6 g2 g6 w2007833 l2007836 w2007840 hR; omega); (next => clear * - j2 j6 p2 p3 p6 g2 g6 w2007833 l2007836 w2007840 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w2007822 l2007825 w2007834 l2007837 w2007839 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w2007822 l2007825 w2007834 l2007837 w2007839 hR; omega)
      clear A2007838
      have l2007842 := L6 (0) (s 3 + q) (by clear * - hs2007841; omega) (by clear * - hs2007841; omega)
      have l2007843 := L6 (0) (s 3 + q - 1) (by clear * - hs2007841; omega) (by clear * - hs2007841; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p9 p0 g0 g9 w2007494 l2007707 w2007834 l2007837 w2007839 l2007842; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2007833 w2007834 l2007836 l2007837; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w2007833 l2007836 w2007840 l2007843; omega
      have e3 : v 3 = 1 := by clear * - j3 g3 w2007839 w2007840 l2007842 l2007843; omega
      have e4 : v 4 = -1 := by clear * - j0 j9 k4 p1 p9 p0 g4 g9 w2007494 l2007707 w2007834 l2007837 w2007839 l2007842; omega
      have e5 : v 5 = 1 := by clear * - j0 j4 j5 j9 k4 p1 p4 p5 p9 p0 g5 g9 w2007494 l2007707 w2007718 l2007818 w2007833 w2007834 l2007836 l2007837; omega
      have e6 : v 6 = -1 := by clear * - j6 p6 g6 w2007718 l2007818 w2007833 l2007836; omega
      have e7 : v 7 = -1 := by clear * - j7 p3 p7 p8 g7 w2007495 l2007708 w2007840 l2007843; omega
      have e8 : v 8 = 2 := by clear * - j0 j7 j8 j9 p1 p3 p7 p8 p9 p0 g0 g7 g9 w2007494 w2007495 l2007707 l2007708 w2007834 l2007837 w2007839 w2007840 l2007842 l2007843; omega
      have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2007494 l2007707 w2007822 l2007825; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
    ·
      have l2007844 := L4 (0) (s 0 + q) (by clear * - hs2007823; omega) (by clear * - hs2007823; omega)
      have l2007845 := L4 (0) (s 0 + q - 1) (by clear * - hs2007823; omega) (by clear * - hs2007823; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 g0 w2007719 l2007819 w2007822 l2007845; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w2007719 l2007819 w2007822 l2007845; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w2007719 l2007819 w2007822 l2007845; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w2007719 l2007819 w2007822 l2007845; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p1 g4 w2007719 l2007819 w2007822 l2007845; omega
      have e5 : v 5 = 1 := by clear * - j0 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g3 g5 w2007718 w2007719 l2007818 l2007819 w2007822 l2007845; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w2007719 l2007819 w2007822 l2007845; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w2007719 l2007819 w2007822 l2007845; omega
      have e8 : v 8 = 2 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 g9 w2007718 w2007719 l2007818 l2007819 w2007822 l2007845; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 g9 w2007719 l2007819 w2007822 l2007845; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
  ·
    have l2007846 := L6 (0) (s 1 + q) (by clear * - hs2007720; omega) (by clear * - hs2007720; omega)
    have l2007847 := L6 (0) (s 1 + q - 1) (by clear * - hs2007720; omega) (by clear * - hs2007720; omega)
    have A2007848 := loc2t (s 3 + q)
    have w2007849 := Wc (s 3) (s 3 + q) (by ring)
    have w2007850 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2007851 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007848 (by clear * - m1 m2 hs2007720; omega) (by clear * - hq1 hs2007496; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j7 p7 g3 g7 w2007849 w2007850 hR; omega); (next => clear * - j0 j1 j2 j3 j7 j9 k2 p1 p2 p3 p7 p9 p0 g1 g3 g7 g9 w2007494 l2007707 w2007719 l2007847 w2007849 hR; omega)
    clear A2007848
    have l2007852 := L6 (0) (s 3 + q) (by clear * - hs2007851; omega) (by clear * - hs2007851; omega)
    have l2007853 := L6 (0) (s 3 + q - 1) (by clear * - hs2007851; omega) (by clear * - hs2007851; omega)
    have e0 : v 0 = -1 := by clear * - j0 j9 p1 p9 p0 g0 g9 w2007494 l2007707 w2007719 l2007847 w2007849 l2007852; omega
    have e1 : v 1 = 1 := by clear * - j1 g1 w2007718 w2007719 l2007846 l2007847; omega
    have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w2007718 l2007846 w2007850 l2007853; omega
    have e3 : v 3 = 1 := by clear * - j3 g3 w2007849 w2007850 l2007852 l2007853; omega
    have e4 : v 4 = -1 := by clear * - j0 j9 k4 p1 p9 p0 g4 g9 w2007494 l2007707 w2007719 l2007847 w2007849 l2007852; omega
    have e5 : v 5 = 1 := by clear * - j0 j4 j5 j6 j9 k4 k6 p1 p4 p5 p6 p9 p0 g5 g9 w2007494 l2007707 w2007719 l2007847 w2007849 l2007852; omega
    have e6 : v 6 = -1 := by clear * - j0 j9 k6 p1 p9 p0 g6 g9 w2007494 l2007707 w2007719 l2007847 w2007849 l2007852; omega
    have e7 : v 7 = -1 := by clear * - j7 p3 p7 p8 g7 w2007495 l2007708 w2007850 l2007853; omega
    have e8 : v 8 = 2 := by clear * - j0 j7 j8 j9 k7 p1 p7 p8 p9 p0 g7 g9 w2007494 l2007707 w2007719 l2007847 w2007849 l2007852; omega
    have e9 : v 9 = -1 := by clear * - j0 j9 k9 p1 p9 p0 g9 w2007494 l2007707 w2007719 l2007847 w2007849 l2007852; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
  ·
    have l2007854 := L7 (0) (s 1 + q) (by clear * - hs2007720; omega) (by clear * - hs2007720; omega)
    have l2007855 := L7 (0) (s 1 + q - 1) (by clear * - hs2007720; omega) (by clear * - hs2007720; omega)
    have A2007856 := loc2t (s 2 + q)
    have w2007857 := Wc (s 2) (s 2 + q) (by ring)
    have w2007858 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2007859 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 hs2007496 hs2007720; omega
    clear A2007856
    have l2007860 := L7 (0) (s 2 + q) (by clear * - hs2007859; omega) (by clear * - hs2007859; omega)
    have l2007861 := L7 (0) (s 2 + q - 1) (by clear * - hs2007859; omega) (by clear * - hs2007859; omega)
    have A2007862 := loc2t (s 3 + q)
    have w2007863 := Wc (s 3) (s 3 + q) (by ring)
    have w2007864 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2007865 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 hs2007496 hs2007720; omega
    clear A2007862
    have l2007866 := L7 (0) (s 3 + q) (by clear * - hs2007865; omega) (by clear * - hs2007865; omega)
    have l2007867 := L7 (0) (s 3 + q - 1) (by clear * - hs2007865; omega) (by clear * - hs2007865; omega)
    have A2007868 := loc2t (s 5 + q)
    have w2007869 := Wc (s 5) (s 5 + q) (by ring)
    have w2007870 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2007871 : s 5 + q = (s 8 + 0 * K) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007868 (by clear * - m1 m2 m3 m4 hs2007720; omega) (by clear * - hq1 m5 m6 hs2007720; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 p6 p7 g6 g7 w2007869 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 g4 g6 g7 w2007863 l2007866 w2007869 w2007870 hR; omega); (next => clear * - j4 j8 p4 p5 p8 g4 g8 w2007863 l2007866 w2007870 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 g4 g6 g7 w2007863 l2007866 w2007869 w2007870 hR; omega); (next => clear * - j0 j5 p0 g0 g5 w2007869 w2007870 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 g1 g6 g7 w2007718 l2007854 w2007869 hR; omega)
    clear A2007868
    have l2007872 := L8 (0) (s 5 + q) (by clear * - hs2007871; omega) (by clear * - m8 hs2007871; omega)
    have l2007873 := L7 (0) (s 5 + q - 1) (by clear * - m1 m2 m3 m4 hs2007720; omega) (by clear * - hs2007871; omega)
    have A2007874 := loc2t (s 4 + q)
    have w2007875 := Wc (s 4) (s 4 + q) (by ring)
    have w2007876 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2007877 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 hs2007720 hs2007871; omega
    clear A2007874
    have l2007878 := L7 (0) (s 4 + q) (by clear * - hs2007877; omega) (by clear * - hs2007877; omega)
    have l2007879 := L7 (0) (s 4 + q - 1) (by clear * - hs2007877; omega) (by clear * - hs2007877; omega)
    have A2007880 := loc2u (s 1 - q)
    have w2007881 := Wc (s 1 - q) (s 1) (by ring)
    have w2007882 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2007883 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by clear * - m1 m2 m3 hs2007496 hs2007720 hs2007877; omega
    clear A2007880
    have l2007884 := L7 (-1) (s 1 - q) (by clear * - hs2007883; omega) (by clear * - hs2007883; omega)
    have l2007885 := L7 (-1) (s 1 - q - 1) (by clear * - hs2007883; omega) (by clear * - hs2007883; omega)
    have A2007886 := loc2u (s 2 - q)
    have w2007887 := Wc (s 2 - q) (s 2) (by ring)
    have w2007888 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs2007889 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 8 - 1 * K)) := by clear * - hq1 m1 m2 hs2007496 hs2007720; omega
    clear A2007886
    have l2007890 := L7 (-1) (s 2 - q) (by clear * - hs2007889; omega) (by clear * - hs2007889; omega)
    have l2007891 := L7 (-1) (s 2 - q - 1) (by clear * - hs2007889; omega) (by clear * - hs2007889; omega)
    have A2007892 := loc2u (s 5 - q)
    have w2007893 := Wc (s 5 - q) (s 5) (by ring)
    have w2007894 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007892 (by clear * - m3 m4 hs2007496; omega) (by clear * - m5 m6 hs2007720; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j4 j6 j7 p4 p5 p6 p7 g4 g6 g7 w2007863 l2007866 w2007869 l2007872 w2007894 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 g4 g6 g7 w2007863 l2007866 w2007869 l2007872 w2007894 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 g4 g6 g7 w2007863 l2007866 w2007893 w2007894 hR; omega); (next => clear * - j1 j5 p1 g1 g5 w2007718 l2007854 w2007870 l2007873 w2007893 hR; omega); (next => clear * - j1 j5 p1 g1 g5 w2007718 l2007854 w2007870 l2007873 w2007893 hR; omega))

theorem sub2007709 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2007496 : s 8 + q = (s 3 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2007494 := Wc (s 8) (s 8 + q) (by ring)
  have w2007495 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l2007707 := L3 (1) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - m3 hs2007496; omega)
  have l2007708 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs2007496; omega) (by clear * - hs2007496; omega)
  have A2007710 := loc2u (s 3 - q)
  have w2007711 := Wc (s 3 - q) (s 3) (by ring)
  have w2007712 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs2007713 : s 3 - q = (s 8 - 1 * K) := by clear * - hs2007496; omega
  clear A2007710
  have l2007714 := L8 (-1) (s 3 - q) (by clear * - hs2007496; omega) (by clear * - m8 hs2007496; omega)
  have l2007715 := L7 (-1) (s 3 - q - 1) (by clear * - m7 hs2007496; omega) (by clear * - hs2007713; omega)
  exact sub2007716 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2007496 hs2007713

theorem sub2007492 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2007493 := loc2t (s 8 + q)
  have w2007494 := Wc (s 8) (s 8 + q) (by ring)
  have w2007495 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs2007496 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) ∨ s 8 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) ∨ ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) ∨ s 8 + q = (s 5 + 1 * K) ∨ ((s 6 + 1 * K) < s 8 + q ∧ s 8 + q < (s 7 + 1 * K)) := by have hR := rT_18_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007493 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2007495 hR; omega); (next => clear * - j8 g8 w2007495 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p0 g0 g8 w2007494 w2007495 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2007494 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j8 p2 g2 g8 w2007494 w2007495 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j8 p4 g4 g8 w2007494 w2007495 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007495 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007495 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w2007494 hR; omega); (next => clear * - j8 p8 g8 w2007494 hR; omega)
  clear A2007493
  rcases hs2007496 with hs2007496 | hs2007496 | hs2007496 | hs2007496 | hs2007496 | hs2007496 | hs2007496 | hs2007496 | hs2007496
  ·
    have l2007497 := L9 (0) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - hs2007496; omega)
    have l2007498 := L9 (0) (s 8 + q - 1) (by clear * - hs2007496; omega) (by clear * - hs2007496; omega)
    have A2007499 := loc2u (s 1 - q)
    have w2007500 := Wc (s 1 - q) (s 1) (by ring)
    have w2007501 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2007502 : ((s 9 - 1 * K) < s 1 - q ∧ s 1 - q < (s 0 + 0 * K)) := by have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007499 (by clear * - m0 hs2007496; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j8 p1 p0 g0 g8 w2007495 l2007498 w2007501 hR; omega); (next => clear * - j0 j8 p1 p0 g0 g8 w2007495 l2007498 w2007501 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w2007500 hR; omega); (next => clear * - j1 p1 g1 w2007500 hR; omega)
    clear A2007499
    have l2007503 := L9 (-1) (s 1 - q) (by clear * - hs2007502; omega) (by clear * - hs2007502; omega)
    have l2007504 := L9 (-1) (s 1 - q - 1) (by clear * - hs2007502; omega) (by clear * - hs2007502; omega)
    have A2007505 := loc2u (s 5 - q)
    have w2007506 := Wc (s 5 - q) (s 5) (by ring)
    have w2007507 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2007508 : ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by have hR := rU_20_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007505 (by clear * - m1 m2 m3 m4 hs2007502; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007495 l2007498 w2007506 hR; omega); (next => clear * - j1 j5 p1 g1 g5 w2007500 l2007503 w2007506 w2007507 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w2007501 l2007504 w2007506 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007495 l2007498 w2007500 l2007503 w2007506 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007495 l2007498 w2007500 l2007503 w2007506 hR; omega); (next => clear * - j2 j5 p2 g2 g5 w2007506 w2007507 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p1 p3 p4 p5 p0 g3 g5 w2007501 l2007504 w2007506 hR; omega); (next => clear * - j0 j2 j4 j6 j7 k4 p1 p2 p4 p5 p6 p7 p8 p0 g2 g6 g7 w2007495 l2007498 w2007500 w2007501 l2007503 l2007504 w2007506 w2007507 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 p5 g5 w2007506 hR; omega); (next => clear * - j5 p5 g5 w2007506 hR; omega)
    clear A2007505
    have l2007509 := L3 (0) (s 5 - q) (by clear * - hs2007508; omega) (by clear * - hs2007508; omega)
    have l2007510 := L3 (0) (s 5 - q - 1) (by clear * - hs2007508; omega) (by clear * - hs2007508; omega)
    have A2007511 := loc2t (s 0 + q)
    have w2007512 := Wc (s 0) (s 0 + q) (by ring)
    have w2007513 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007511 (by clear * - hA m0 m1 m2 m5 m6 m7 hs2007496 hs2007508; omega) (by clear * - m0 m1 m2 hs2007508; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p2 p3 p0 g1 g3 w2007501 l2007504 w2007512 hR; omega); (next => clear * - j6 j7 p6 p7 p8 p0 g6 g7 w2007495 l2007498 w2007506 l2007509 w2007513 hR; omega); (next => clear * - j1 j6 j7 p1 p5 p6 p7 p8 g1 g6 g7 w2007495 l2007498 w2007500 l2007503 w2007506 w2007507 l2007509 l2007510 w2007512 hR; omega))
  ·
    have l2007514 := L1 (1) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - m1 hs2007496; omega)
    have l2007515 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs2007496; omega) (by clear * - hs2007496; omega)
    exact sub2007516 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2007496
  ·
    have l2007639 := L1 (1) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - hs2007496; omega)
    have l2007640 := L1 (1) (s 8 + q - 1) (by clear * - hs2007496; omega) (by clear * - hs2007496; omega)
    have A2007641 := loc2t (s 5 + q)
    have w2007642 := Wc (s 5) (s 5 + q) (by ring)
    have w2007643 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2007644 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_12_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007641 (by clear * - hq1 hq2; omega) (by clear * - m5 m6 m7 hs2007496; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w2007643 hR; omega); (next => clear * - j5 g5 w2007643 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j7 p7 g5 g7 w2007642 w2007643 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w2007642 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j9 p9 g5 g9 w2007642 w2007643 hR; omega); (next => clear * - j6 j7 j9 p6 p7 p8 p9 g6 g7 g9 w2007494 w2007495 l2007639 l2007640 w2007642 hR; omega); (next => clear * - j0 j5 p0 g0 g5 w2007642 w2007643 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 p8 g1 g6 g7 w2007495 l2007640 w2007642 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007495 l2007640 w2007642 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007495 l2007640 w2007642 hR; omega)
    clear A2007641
    rcases hs2007644 with hs2007644 | hs2007644 | hs2007644
    ·
      have l2007645 := L6 (0) (s 5 + q) (by clear * - hs2007644; omega) (by clear * - hs2007644; omega)
      have l2007646 := L6 (0) (s 5 + q - 1) (by clear * - hs2007644; omega) (by clear * - hs2007644; omega)
      have A2007647 := loc2t (s 1 + q)
      have w2007648 := Wc (s 1) (s 1 + q) (by ring)
      have w2007649 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2007650 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007647 (by clear * - hq1 hq2; omega) (by clear * - m2 m3 m4 hs2007496 hs2007644; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2007649 hR; omega); (next => clear * - j1 g1 w2007649 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j7 p4 p5 p7 p8 g4 g7 w2007495 l2007640 w2007643 l2007646 w2007648 hR; omega); (next => clear * - j1 j4 j7 p4 p5 p7 p8 g1 g4 g7 w2007495 l2007640 w2007643 l2007646 w2007649 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2007648 w2007649 hR; omega); (next => clear * - j1 j7 p5 p7 p8 g1 g7 w2007495 l2007640 w2007643 l2007646 w2007649 hR; omega); (next => clear * - j1 j7 p5 p7 p8 g1 g7 w2007495 l2007640 w2007643 l2007646 w2007649 hR; omega); (next => clear * - j1 j5 j7 p7 p8 g1 g5 g7 w2007495 l2007640 w2007643 l2007646 w2007649 hR; omega); (next => clear * - j1 j5 g1 g5 w2007643 l2007646 w2007648 w2007649 hR; omega); (next => clear * - j1 j7 p7 p8 g1 g7 w2007495 l2007640 w2007649 hR; omega)
      clear A2007647
      have l2007651 := L2 (0) (s 1 + q) (by clear * - hs2007650; omega) (by clear * - hs2007650; omega)
      have l2007652 := L2 (0) (s 1 + q - 1) (by clear * - hs2007650; omega) (by clear * - hs2007650; omega)
      have A2007653 := loc2t (s 2 + q)
      have w2007654 := Wc (s 2) (s 2 + q) (by ring)
      have w2007655 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007653 (by clear * - hA m0 m7 m8 m9 hlast hs2007496 hs2007644; omega) (by clear * - m3 m4 hs2007644 hs2007650; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j5 j7 p7 p8 g1 g5 g7 w2007495 l2007640 w2007643 l2007646 w2007649 l2007652 w2007654 hR; omega); (next => clear * - j1 j7 p7 p8 g1 g7 w2007495 l2007640 w2007649 l2007652 w2007654 hR; omega); (next => clear * - j1 j7 p7 p8 g1 g7 w2007495 l2007640 w2007649 l2007652 w2007654 hR; omega))
    ·
      have l2007656 := L8 (0) (s 5 + q) (by clear * - hs2007644; omega) (by clear * - m8 hs2007644; omega)
      have l2007657 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs2007644; omega) (by clear * - hs2007644; omega)
      have A2007658 := loc2t (s 3 + q)
      have w2007659 := Wc (s 3) (s 3 + q) (by ring)
      have w2007660 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2007661 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007658 (by clear * - hA m2 m5 m6 m7 hs2007496 hs2007644; omega) (by clear * - m3 m4 hs2007644; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j5 p2 p3 p8 g2 g5 w2007495 l2007640 w2007643 l2007657 w2007660 hR; omega); (next => clear * - j2 j5 p2 p3 p8 g2 g5 w2007495 l2007640 w2007643 l2007657 w2007660 hR; omega); (next => clear * - j2 j7 p2 p3 p7 p8 g2 g7 w2007495 l2007640 w2007660 hR; omega); (next => clear * - j2 j7 p2 p3 p7 p8 g2 g7 w2007495 l2007640 w2007660 hR; omega); (next => clear * - hR; omega)
      clear A2007658
      have l2007662 := L7 (0) (s 3 + q) (by clear * - hs2007661; omega) (by clear * - hs2007661; omega)
      have l2007663 := L7 (0) (s 3 + q - 1) (by clear * - hs2007661; omega) (by clear * - hs2007661; omega)
      have A2007664 := loc2t (s 4 + q)
      have w2007665 := Wc (s 4) (s 4 + q) (by ring)
      have w2007666 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2007667 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m3 m4 hs2007644 hs2007661; omega
      clear A2007664
      have l2007668 := L7 (0) (s 4 + q) (by clear * - hs2007667; omega) (by clear * - hs2007667; omega)
      have l2007669 := L7 (0) (s 4 + q - 1) (by clear * - hs2007667; omega) (by clear * - hs2007667; omega)
      have A2007670 := loc2u (s 1 - q)
      have w2007671 := Wc (s 1 - q) (s 1) (by ring)
      have w2007672 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs2007673 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by have hR := rU_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007670 (by clear * - m0 m8 m9 hlast hs2007644; omega) (by clear * - hs2007496; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j5 p8 g1 g5 w2007495 l2007640 w2007643 l2007657 w2007672 hR; omega); (next => clear * - j1 j5 p8 g1 g5 w2007495 l2007640 w2007643 l2007657 w2007672 hR; omega); (next => clear * - j1 j7 p7 p8 g1 g7 w2007495 l2007640 w2007672 hR; omega); (next => clear * - j1 j7 p7 p8 g1 g7 w2007495 l2007640 w2007672 hR; omega); (next => clear * - hR; omega)
      clear A2007670
      have l2007674 := L7 (-1) (s 1 - q) (by clear * - hs2007673; omega) (by clear * - hs2007496; omega)
      have l2007675 := L7 (-1) (s 1 - q - 1) (by clear * - hs2007673; omega) (by clear * - hs2007496; omega)
      have A2007676 := loc2u (s 5 - q)
      have w2007677 := Wc (s 5 - q) (s 5) (by ring)
      have w2007678 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      exfalso; (have hR := rU_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007676 (by clear * - m2 m3 m4 hs2007496; omega) (by clear * - hA m5 m6 hs2007496 hs2007644 hs2007667; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j6 j7 p4 p5 p6 p7 g4 g6 g7 w2007642 l2007656 w2007659 l2007662 w2007678 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 g4 g6 g7 w2007642 l2007656 w2007659 l2007662 w2007678 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 g4 g6 g7 w2007659 l2007662 w2007677 w2007678 hR; omega); (next => clear * - j1 j5 p1 p8 g1 g5 w2007495 l2007640 w2007643 l2007657 w2007677 hR; omega); (next => clear * - j1 j5 p1 p8 g1 g5 w2007495 l2007640 w2007643 l2007657 w2007677 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007495 l2007640 w2007677 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007495 l2007640 w2007677 hR; omega))
    ·
      have l2007679 := L8 (0) (s 5 + q) (by clear * - hs2007644; omega) (by clear * - hs2007644; omega)
      have l2007680 := L8 (0) (s 5 + q - 1) (by clear * - hs2007644; omega) (by clear * - hs2007644; omega)
      have A2007681 := loc2t (s 3 + q)
      have w2007682 := Wc (s 3) (s 3 + q) (by ring)
      have w2007683 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2007684 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007681 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 hs2007644; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2007683 hR; omega); (next => clear * - j3 g3 w2007683 hR; omega); (next => clear * - j2 j6 j7 p2 p3 p5 p6 p7 p8 g2 g6 g7 w2007495 l2007640 w2007642 w2007643 l2007679 l2007680 w2007683 hR; omega); (next => clear * - j2 j6 j7 p2 p3 p5 p6 p7 p8 g2 g6 g7 w2007495 l2007640 w2007642 w2007643 l2007679 l2007680 w2007683 hR; omega); (next => clear * - j2 j5 p2 p3 g2 g5 w2007494 l2007639 w2007643 l2007680 w2007683 hR; omega); (next => clear * - j2 j5 p2 p3 g2 g5 w2007494 l2007639 w2007643 l2007680 w2007683 hR; omega); (next => clear * - j2 j7 p2 p3 p7 p8 g2 g7 w2007495 l2007640 w2007683 hR; omega); (next => clear * - j2 j7 p2 p3 p7 p8 g2 g7 w2007495 l2007640 w2007683 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 g4 g6 g7 w2007642 w2007643 l2007679 l2007680 w2007682 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j6 j7 p2 p3 p6 p7 p8 g2 g6 g7 w2007495 l2007640 w2007642 l2007679 w2007683 hR; omega)
      clear A2007681
      have l2007685 := L8 (0) (s 3 + q) (by clear * - hs2007684; omega) (by clear * - m3 m4 hs2007644; omega)
      have l2007686 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs2007684; omega) (by clear * - hs2007684; omega)
      have A2007687 := loc2t (s 4 + q)
      have w2007688 := Wc (s 4) (s 4 + q) (by ring)
      have w2007689 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2007690 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - m3 m4 hs2007644 hs2007684; omega
      clear A2007687
      have l2007691 := L8 (0) (s 4 + q) (by clear * - hs2007690; omega) (by clear * - hs2007690; omega)
      have l2007692 := L8 (0) (s 4 + q - 1) (by clear * - hs2007690; omega) (by clear * - hs2007690; omega)
      have A2007693 := loc2u (s 1 - q)
      have w2007694 := Wc (s 1 - q) (s 1) (by ring)
      have w2007695 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs2007696 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by have hR := rU_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007693 (by clear * - m0 m9 hlast hs2007644; omega) (by clear * - hs2007496; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j5 g1 g5 w2007494 l2007639 w2007643 l2007680 w2007695 hR; omega); (next => clear * - j1 j5 g1 g5 w2007494 l2007639 w2007643 l2007680 w2007695 hR; omega); (next => clear * - j1 j7 p7 p8 g1 g7 w2007495 l2007640 w2007695 hR; omega); (next => clear * - j1 j7 p7 p8 g1 g7 w2007495 l2007640 w2007695 hR; omega); (next => clear * - hR; omega)
      clear A2007693
      have l2007697 := L7 (-1) (s 1 - q) (by clear * - hs2007696; omega) (by clear * - hs2007496; omega)
      have l2007698 := L7 (-1) (s 1 - q - 1) (by clear * - hs2007696; omega) (by clear * - hs2007496; omega)
      have A2007699 := loc2u (s 3 - q)
      have w2007700 := Wc (s 3 - q) (s 3) (by ring)
      have w2007701 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (have hR := rU_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007699 (by clear * - m2 hs2007496; omega) (by clear * - hA m0 m9 hlast hs2007496 hs2007644 hs2007684; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j6 j7 p2 p3 p6 p7 p8 g2 g6 g7 w2007495 l2007640 w2007642 l2007679 w2007701 hR; omega); (next => clear * - j2 j6 j7 p2 p3 p6 p7 p8 g2 g6 g7 w2007495 l2007640 w2007642 l2007679 w2007701 hR; omega); (next => clear * - j2 j4 j6 j7 p2 p3 p4 p5 p6 p7 p8 g2 g4 g6 g7 w2007495 l2007640 w2007642 w2007643 l2007679 l2007680 w2007700 w2007701 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w2007700 w2007701 hR; omega); (next => clear * - j1 j3 p1 p8 g1 g3 w2007495 l2007640 w2007683 l2007686 w2007700 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w2007495 l2007640 w2007642 w2007643 l2007679 l2007680 w2007700 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w2007495 l2007640 w2007642 w2007643 l2007679 l2007680 w2007700 hR; omega))
  ·
    have l2007702 := L2 (1) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - hs2007496; omega)
    have l2007703 := L2 (1) (s 8 + q - 1) (by clear * - hs2007496; omega) (by clear * - hs2007496; omega)
    have A2007704 := loc2t (s 1 + q)
    have w2007705 := Wc (s 1) (s 1 + q) (by ring)
    have w2007706 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007704 (by clear * - m0 m8 m9 hlast hs2007496; omega) (by clear * - hq1 m1 hs2007496; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2007494 l2007702 w2007706 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2007494 l2007702 w2007706 hR; omega); (next => clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p9 p0 g1 g3 g9 w2007494 l2007702 w2007706 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2007705 w2007706 hR; omega); (next => clear * - j0 j2 j9 p1 p2 p9 p0 g0 g2 g9 w2007494 l2007702 w2007705 w2007706 hR; omega); (next => clear * - j0 j3 j4 j9 k4 p1 p3 p4 p9 p0 g3 g9 w2007494 l2007702 w2007706 hR; omega); (next => clear * - j0 j1 j2 j6 j7 j9 k2 p1 p2 p6 p7 p8 p9 p0 g1 g6 g7 g9 w2007494 w2007495 l2007702 l2007703 w2007706 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2007705 w2007706 hR; omega); (next => clear * - j0 j7 j9 p1 p7 p8 p9 p0 g0 g7 g9 w2007494 w2007495 l2007702 l2007703 w2007706 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2007705 w2007706 hR; omega); (next => clear * - j2 j8 p2 p8 g2 g8 w2007494 l2007702 w2007705 hR; omega))
  ·
    have l2007707 := L3 (1) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - m3 hs2007496; omega)
    have l2007708 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs2007496; omega) (by clear * - hs2007496; omega)
    exact sub2007709 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2007496
  ·
    have l2007895 := L3 (1) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - hs2007496; omega)
    have l2007896 := L3 (1) (s 8 + q - 1) (by clear * - hs2007496; omega) (by clear * - hs2007496; omega)
    have A2007897 := loc2u (s 5 - q)
    have w2007898 := Wc (s 5 - q) (s 5) (by ring)
    have w2007899 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2007900 : s 5 - q = (s 1 + 0 * K) := by have hR := rU_18_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007897 (by clear * - m4 hs2007496; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w2007495 l2007896 w2007898 w2007899 hR; omega); (next => clear * - j4 j8 p4 p5 g4 g8 w2007495 l2007896 w2007899 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w2007495 l2007896 w2007898 w2007899 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w2007898 w2007899 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w2007495 l2007896 w2007898 w2007899 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w2007495 l2007896 w2007898 w2007899 hR; omega); (next => clear * - j2 j5 p2 g2 g5 w2007898 w2007899 hR; omega); (next => clear * - j3 j6 j7 p3 p6 p7 p8 g3 g6 g7 w2007495 l2007896 w2007898 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007495 l2007896 w2007898 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2007495 l2007896 w2007898 hR; omega); (next => clear * - j5 p5 g5 w2007898 hR; omega); (next => clear * - j5 p5 g5 w2007898 hR; omega)
    clear A2007897
    have l2007901 := L1 (0) (s 5 - q) (by clear * - hs2007900; omega) (by clear * - m1 hs2007900; omega)
    have l2007902 := L0 (0) (s 5 - q - 1) (by clear * - m0 hs2007900; omega) (by clear * - hs2007900; omega)
    have A2007903 := loc2t (s 0 + q)
    have w2007904 := Wc (s 0) (s 0 + q) (by ring)
    have w2007905 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2007906 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007903 (by clear * - m8 m9 hlast hs2007496; omega) (by clear * - m0 hs2007900; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007904 w2007905 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j6 j7 k2 p2 p3 p5 p6 p7 p8 g3 g6 g7 w2007495 l2007896 w2007898 w2007899 l2007901 l2007902 w2007905 hR; omega)
    clear A2007903
    have l2007907 := L4 (0) (s 0 + q) (by clear * - hs2007906; omega) (by clear * - m0 hs2007900; omega)
    have l2007908 := L3 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs2007496; omega) (by clear * - hs2007906; omega)
    have A2007909 := loc2t (s 1 + q)
    have w2007910 := Wc (s 1) (s 1 + q) (by ring)
    have w2007911 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2007912 : s 1 + q = (s 5 + 0 * K) := by clear * - hs2007900; omega
    clear A2007909
    have l2007913 := L5 (0) (s 1 + q) (by clear * - hs2007900; omega) (by clear * - m5 hs2007900; omega)
    have l2007914 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs2007900; omega) (by clear * - hs2007900; omega)
    have A2007915 := loc2t (s 2 + q)
    have w2007916 := Wc (s 2) (s 2 + q) (by ring)
    have w2007917 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2007918 : s 2 + q = (s 7 + 0 * K) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007915 (by clear * - m1 hs2007900; omega) (by clear * - hq1 m2 hs2007496; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j6 j7 p3 p6 p7 p8 g3 g6 g7 w2007495 l2007896 w2007916 hR; omega); (next => clear * - j3 j7 p3 p7 p8 g3 g7 w2007495 l2007896 w2007916 hR; omega); (next => clear * - j3 j7 p3 p7 p8 g3 g7 w2007495 l2007896 w2007916 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p2 p6 p7 g6 g7 w2007898 l2007901 w2007917 hR; omega)
    clear A2007915
    have l2007919 := L7 (0) (s 2 + q) (by clear * - hs2007918; omega) (by clear * - hq1 m2 hs2007496; omega)
    have l2007920 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs2007918; omega) (by clear * - hs2007918; omega)
    have A2007921 := loc2t (s 3 + q)
    have w2007922 := Wc (s 3) (s 3 + q) (by ring)
    have w2007923 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2007924 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m2 hs2007496 hs2007918; omega
    clear A2007921
    have l2007925 := L7 (0) (s 3 + q) (by clear * - hs2007924; omega) (by clear * - hs2007924; omega)
    have l2007926 := L7 (0) (s 3 + q - 1) (by clear * - hs2007924; omega) (by clear * - hs2007924; omega)
    have A2007927 := loc2t (s 4 + q)
    have w2007928 := Wc (s 4) (s 4 + q) (by ring)
    have w2007929 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007927 (by clear * - hs2007496 hs2007924; omega) (by clear * - hq1 hs2007906; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j6 j7 j9 k2 p2 p3 p5 p6 p7 p8 p9 p0 g3 g6 g7 g9 w2007494 w2007495 l2007895 l2007896 w2007898 w2007899 l2007901 l2007902 w2007928 hR; omega); (next => clear * - j0 j2 j3 j6 j7 j8 k2 p2 p3 p5 p6 p7 p8 g3 g6 g7 g8 w2007495 l2007896 w2007898 w2007899 l2007901 l2007902 w2007905 l2007908 w2007928 hR; omega); (next => clear * - j0 j2 j3 j6 j7 j8 k2 p2 p3 p5 p6 p7 p8 g3 g6 g7 g8 w2007495 l2007896 w2007898 w2007899 l2007901 l2007902 w2007905 l2007908 w2007928 hR; omega); (next => clear * - j0 j2 j3 j6 j7 k2 p2 p3 p5 p6 p7 p8 p0 g3 g6 g7 w2007495 l2007896 w2007898 w2007899 l2007901 l2007902 w2007928 hR; omega); (next => clear * - j0 j2 j3 j6 j7 k2 p2 p3 p5 p6 p7 p8 p0 g3 g6 g7 w2007495 l2007896 w2007898 w2007899 l2007901 l2007902 w2007928 hR; omega))
  ·
    have l2007930 := L4 (1) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - hs2007496; omega)
    have l2007931 := L4 (1) (s 8 + q - 1) (by clear * - hs2007496; omega) (by clear * - hs2007496; omega)
    have A2007932 := loc2t (s 1 + q)
    have w2007933 := Wc (s 1) (s 1 + q) (by ring)
    have w2007934 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2007935 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007932 (by clear * - m0 m8 m9 hlast hs2007496; omega) (by clear * - hq1 m1 m2 m3 hs2007496; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2007494 l2007930 w2007934 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2007494 l2007930 w2007934 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j9 k2 k4 p1 p2 p3 p4 p5 p9 p0 g1 g3 g5 g9 w2007494 l2007930 w2007934 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2007933 w2007934 hR; omega); (next => clear * - j0 j5 j6 j9 k6 p1 p5 p6 p9 p0 g5 g9 w2007494 l2007930 w2007934 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2007933 w2007934 hR; omega); (next => clear * - hR; omega)
    clear A2007932
    have l2007936 := L7 (0) (s 1 + q) (by clear * - hs2007935; omega) (by clear * - hs2007935; omega)
    have l2007937 := L7 (0) (s 1 + q - 1) (by clear * - hs2007935; omega) (by clear * - hs2007935; omega)
    have A2007938 := loc2t (s 2 + q)
    have w2007939 := Wc (s 2) (s 2 + q) (by ring)
    have w2007940 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2007941 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 hs2007496 hs2007935; omega
    clear A2007938
    have l2007942 := L7 (0) (s 2 + q) (by clear * - hs2007941; omega) (by clear * - hs2007941; omega)
    have l2007943 := L7 (0) (s 2 + q - 1) (by clear * - hs2007941; omega) (by clear * - hs2007941; omega)
    have A2007944 := loc2t (s 3 + q)
    have w2007945 := Wc (s 3) (s 3 + q) (by ring)
    have w2007946 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007944 (by clear * - m1 m2 hs2007935; omega) (by clear * - hq1 m3 hs2007496; omega); clear * - j4 j8 p4 p8 g4 g8 w2007494 l2007930 w2007945 hR; omega)
  ·
    have l2007947 := L5 (1) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - m5 hs2007496; omega)
    have l2007948 := L4 (1) (s 8 + q - 1) (by clear * - m4 hs2007496; omega) (by clear * - hs2007496; omega)
    have A2007949 := loc2t (s 5 + q)
    have w2007950 := Wc (s 5) (s 5 + q) (by ring)
    have w2007951 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2007952 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007949 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2007496; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 g5 w2007951 hR; omega); (next => clear * - j5 g5 w2007951 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w2007950 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w2007950 hR; omega)
    clear A2007949
    have l2007953 := L6 (0) (s 5 + q) (by clear * - hs2007952; omega) (by clear * - hs2007952; omega)
    have l2007954 := L6 (0) (s 5 + q - 1) (by clear * - hs2007952; omega) (by clear * - hs2007952; omega)
    have A2007955 := loc2t (s 0 + q)
    have w2007956 := Wc (s 0) (s 0 + q) (by ring)
    have w2007957 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2007958 : s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007955 (by clear * - m8 m9 hlast hs2007496; omega) (by clear * - m0 m1 m2 m3 m4 hs2007952; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w2007956 w2007957 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A2007955
    rcases hs2007958 with hs2007958 | hs2007958
    ·
      have l2007959 := L6 (0) (s 0 + q) (by clear * - hs2007958; omega) (by clear * - m0 m1 m2 m3 m4 hs2007952; omega)
      have l2007960 := L5 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs2007496; omega) (by clear * - hs2007958; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p9 p0 g0 g9 w2007494 l2007947 w2007950 l2007953 w2007956 l2007959; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j9 k2 k4 p1 p2 p3 p4 p5 p9 p0 g1 g3 g5 g9 w2007494 l2007947 w2007950 l2007953 w2007956 l2007959; omega
      have e2 : v 2 = -1 := by clear * - j0 j9 k2 p9 p0 g2 g9 w2007494 l2007947 w2007950 l2007953 w2007956 l2007959; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j9 k2 k4 p1 p2 p3 p4 p5 p9 p0 g1 g3 g5 g9 w2007494 l2007947 w2007950 l2007953 w2007956 l2007959; omega
      have e4 : v 4 = -1 := by clear * - j0 j9 k4 p9 p0 g4 g9 w2007494 l2007947 w2007950 l2007953 w2007956 l2007959; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w2007950 w2007951 l2007953 l2007954; omega
      have e6 : v 6 = -1 := by clear * - j6 p6 g6 w2007950 l2007953; omega
      have e7 : v 7 = -1 := by clear * - j7 p5 p7 p8 g7 w2007495 l2007948 w2007951 l2007954; omega
      have e8 : v 8 = 2 := by clear * - j0 j7 j8 j9 p5 p7 p8 p9 p0 g0 g7 g9 w2007494 w2007495 l2007947 l2007948 w2007950 w2007951 l2007953 l2007954 w2007956 l2007959; omega
      have e9 : v 9 = -1 := by clear * - j0 j9 k9 p9 p0 g9 w2007494 l2007947 w2007950 l2007953 w2007956 l2007959; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
    ·
      have l2007961 := L6 (0) (s 0 + q) (by clear * - hs2007958; omega) (by clear * - hs2007958; omega)
      have l2007962 := L6 (0) (s 0 + q - 1) (by clear * - hs2007958; omega) (by clear * - hs2007958; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w2007956 w2007957 l2007961 l2007962; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w2007950 l2007953 w2007956 w2007957 l2007961 l2007962; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2007956 w2007957 l2007961 l2007962; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w2007950 l2007953 w2007956 w2007957 l2007961 l2007962; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2007956 w2007957 l2007961 l2007962; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w2007950 w2007951 l2007953 l2007954; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w2007956 w2007957 l2007961 l2007962; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2007956 w2007957 l2007961 l2007962; omega
      have e8 : v 8 = 2 := by clear * - j0 j7 j8 j9 p5 p7 p8 p9 p0 g0 g7 g9 w2007494 w2007495 l2007947 l2007948 w2007950 w2007951 l2007953 l2007954 w2007956 l2007961; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2007956 w2007957 l2007961 l2007962; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T74
  ·
    have l2007963 := L6 (1) (s 8 + q) (by clear * - hs2007496; omega) (by clear * - hs2007496; omega)
    have l2007964 := L6 (1) (s 8 + q - 1) (by clear * - hs2007496; omega) (by clear * - hs2007496; omega)
    have A2007965 := loc2t (s 1 + q)
    have w2007966 := Wc (s 1) (s 1 + q) (by ring)
    have w2007967 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2007968 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007965 (by clear * - m0 m8 m9 hlast hs2007496; omega) (by clear * - hq1 m1 m2 m3 m4 m5 hs2007496; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2007494 l2007963 w2007967 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2007966 w2007967 hR; omega); (next => clear * - hR; omega)
    clear A2007965
    have l2007969 := L7 (0) (s 1 + q) (by clear * - hs2007968; omega) (by clear * - hs2007968; omega)
    have l2007970 := L7 (0) (s 1 + q - 1) (by clear * - hs2007968; omega) (by clear * - hs2007968; omega)
    have A2007971 := loc2t (s 2 + q)
    have w2007972 := Wc (s 2) (s 2 + q) (by ring)
    have w2007973 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2007974 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 hs2007496 hs2007968; omega
    clear A2007971
    have l2007975 := L7 (0) (s 2 + q) (by clear * - hs2007974; omega) (by clear * - hs2007974; omega)
    have l2007976 := L7 (0) (s 2 + q - 1) (by clear * - hs2007974; omega) (by clear * - hs2007974; omega)
    have A2007977 := loc2t (s 3 + q)
    have w2007978 := Wc (s 3) (s 3 + q) (by ring)
    have w2007979 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2007980 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 hs2007496 hs2007968; omega
    clear A2007977
    have l2007981 := L7 (0) (s 3 + q) (by clear * - hs2007980; omega) (by clear * - hs2007980; omega)
    have l2007982 := L7 (0) (s 3 + q - 1) (by clear * - hs2007980; omega) (by clear * - hs2007980; omega)
    have A2007983 := loc2t (s 4 + q)
    have w2007984 := Wc (s 4) (s 4 + q) (by ring)
    have w2007985 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2007986 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 hs2007496 hs2007968; omega
    clear A2007983
    have l2007987 := L7 (0) (s 4 + q) (by clear * - hs2007986; omega) (by clear * - hs2007986; omega)
    have l2007988 := L7 (0) (s 4 + q - 1) (by clear * - hs2007986; omega) (by clear * - hs2007986; omega)
    have A2007989 := loc2t (s 5 + q)
    have w2007990 := Wc (s 5) (s 5 + q) (by ring)
    have w2007991 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007989 (by clear * - m1 m2 m3 m4 hs2007968; omega) (by clear * - hq1 m5 hs2007496; omega); clear * - j6 j7 p6 p7 g6 g7 w2007990 hR; omega)

end J10CycleWords
