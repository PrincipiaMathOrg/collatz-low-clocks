import Collatz.Community.Ledger.J10CycleWordsLoc3

/-!
# `J = 10` cycle words: generated case analysis, part 21

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-+-+-++-, -+-+-+-+++, -+-+-++---, -+-+-++--+, -+-+-++-+-, -+-+-++-++, -+-+-+++--, -+-+-+++-+, -+-+-++++-, -+-+-+++++, -+-++-----, -+-++----+, -+-++---+-, -+-++---++, -+-++--+--, -+-++--+-+, -+-++--++-, -+-++--+++ of the labels `(v 0, …, v 9)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J10CycleWords

set_option maxHeartbeats 4000000

theorem sub2007992 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2007993 := loc2t (s 0 + q)
  have w2007994 := Wc (s 0) (s 0 + q) (by ring)
  have w2007995 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2007996 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2007993 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g8 w2007995 hR; omega); (next => clear * - j1 p1 g1 w2007994 hR; omega); (next => clear * - j1 p1 g1 w2007994 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k6 k9 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 w2007994 w2007995 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007994 w2007995 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2007994 w2007995 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k9 p5 p6 p7 p8 p9 p0 g5 g7 g8 w2007994 w2007995 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2007994 w2007995 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w2007994 w2007995 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2007994 w2007995 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w2007994 w2007995 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g7 w2007994 w2007995 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g7 g8 w2007994 w2007995 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g7 g8 w2007994 w2007995 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 g8 w2007994 w2007995 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g8 w2007994 hR; omega)
  clear A2007993
  rcases hs2007996 with hs2007996 | hs2007996 | hs2007996
  ·
    have l2007997 := L2 (0) (s 0 + q) (by clear * - hs2007996; omega) (by clear * - m2 hs2007996; omega)
    have l2007998 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2007996; omega) (by clear * - hs2007996; omega)
    have A2007999 := loc2u (s 2 - q)
    have w2008000 := Wc (s 2 - q) (s 2) (by ring)
    have w2008001 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs2008002 : s 2 - q = (s 0 + 0 * K) := by clear * - hs2007996; omega
    clear A2007999
    have l2008003 := L0 (0) (s 2 - q) (by clear * - hs2007996; omega) (by clear * - m0 hs2007996; omega)
    have l2008004 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs2007996; omega) (by clear * - hs2007996; omega)
    have A2008005 := loc2t (s 9 + q)
    have w2008006 := Wc (s 9) (s 9 + q) (by ring)
    have w2008007 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs2008008 : ((s 9 + 0 * K) < s 9 + q ∧ s 9 + q < (s 0 + 1 * K)) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008005 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs2007996; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g8 w2008006 w2008007 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 w2007994 l2007997 w2008006 w2008007 hR; omega); (next => clear * - j0 j9 p0 g0 g9 w2008007 hR; omega); (next => clear * - hR; omega)
    clear A2008005
    rcases hs2008008 with hs2008008 | hs2008008
    ·
      have l2008009 := L9 (0) (s 9 + q) (by clear * - hs2008008; omega) (by clear * - hs2008008; omega)
      have l2008010 := L9 (0) (s 9 + q - 1) (by clear * - hs2008008; omega) (by clear * - hs2008008; omega)
      have A2008011 := loc2t (s 2 + q)
      have w2008012 := Wc (s 2) (s 2 + q) (by ring)
      have w2008013 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008011 (by clear * - hA hs2007996 hs2008008; omega) (by clear * - m2 m3 m4 m5 m6 m7 m8 hs2008008; omega); clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 w2007994 l2007997 w2008007 l2008010 w2008012 hR; omega)
    ·
      have l2008014 := L1 (1) (s 9 + q) (by clear * - hs2008008; omega) (by clear * - hs2008008; omega)
      have l2008015 := L1 (1) (s 9 + q - 1) (by clear * - hs2008008; omega) (by clear * - hs2008008; omega)
      have A2008016 := loc2u (s 3 - q)
      have w2008017 := Wc (s 3 - q) (s 3) (by ring)
      have w2008018 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs2008019 : s 3 - q = (s 1 + 0 * K) := by have hR := rU_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008016 (by clear * - m2 hs2007996; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j9 k2 p2 p3 p0 g3 g9 w2008007 l2008015 w2008017 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k6 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 g9 w2007994 l2007997 w2008007 l2008015 w2008018 hR; omega); (next => clear * - j3 p3 g3 w2008017 hR; omega); (next => clear * - j3 p3 g3 w2008017 hR; omega)
      clear A2008016
      have l2008020 := L1 (0) (s 3 - q) (by clear * - hs2008019; omega) (by clear * - hs2008008 hs2008019; omega)
      have l2008021 := L0 (0) (s 3 - q - 1) (by clear * - m2 hs2007996; omega) (by clear * - hs2008019; omega)
      have A2008022 := loc2t (s 1 + q)
      have w2008023 := Wc (s 1) (s 1 + q) (by ring)
      have w2008024 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2008025 : s 1 + q = (s 3 + 0 * K) := by clear * - hs2008019; omega
      clear A2008022
      have l2008026 := L3 (0) (s 1 + q) (by clear * - hs2008019; omega) (by clear * - m3 hs2008019; omega)
      have l2008027 := L2 (0) (s 1 + q - 1) (by clear * - m0 hs2007996; omega) (by clear * - hs2008019; omega)
      have A2008028 := loc2t (s 2 + q)
      have w2008029 := Wc (s 2) (s 2 + q) (by ring)
      have w2008030 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2008031 : s 2 + q = (s 4 + 0 * K) ∨ s 2 + q = (s 6 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008028 (by clear * - hs2008008 hs2008019; omega) (by clear * - hq1 hs2007996; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 p3 g3 w2008029 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 p2 p5 p6 p7 p8 p9 p0 g5 g7 g8 g9 w2007994 l2007997 w2008007 l2008015 w2008029 w2008030 hR; omega); (next => clear * - j1 j5 p1 p2 p5 g1 g5 w2007994 l2007997 w2008029 w2008030 hR; omega); (next => clear * - j0 j3 j4 j5 j9 k4 p2 p3 p4 p5 p0 g3 g5 g9 w2007994 l2007997 w2008007 l2008015 w2008029 w2008030 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p2 p7 p8 p9 g7 g8 w2008007 l2008015 w2008030 hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w2007994 l2007997 w2008029 w2008030 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j9 k4 k6 p2 p3 p4 p5 p6 p7 p0 g3 g5 g7 g9 w2007994 l2007997 w2008007 l2008015 w2008029 w2008030 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w2007994 l2007997 w2008029 w2008030 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k6 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 g9 w2007994 l2007997 w2008029 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 w2007994 w2007995 l2007997 l2007998 w2008007 l2008015 w2008029 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 w2007994 w2007995 l2007997 l2007998 w2008007 l2008015 w2008029 hR; omega)
      clear A2008028
      rcases hs2008031 with hs2008031 | hs2008031
      ·
        have l2008032 := L4 (0) (s 2 + q) (by clear * - hs2008031; omega) (by clear * - m4 hs2008031; omega)
        have l2008033 := L3 (0) (s 2 + q - 1) (by clear * - hs2008008 hs2008019; omega) (by clear * - hs2008031; omega)
        have A2008034 := loc2t (s 4 + q)
        have w2008035 := Wc (s 4) (s 4 + q) (by ring)
        have w2008036 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
        exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008034 (by clear * - hA m4 m5 m6 m7 m8 hs2007996 hs2008008 hs2008031; omega) (by clear * - m4 m5 m6 m7 m8 hs2008008; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j3 j9 k2 p2 p3 p4 p0 g3 g9 w2008007 l2008015 w2008036 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2008029 l2008032 w2008035 w2008036 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 p5 p6 p7 p8 p9 p0 g5 g7 g8 g9 w2007994 l2007997 w2008007 l2008015 w2008029 l2008032 w2008035 hR; omega))
      ·
        have l2008037 := L6 (0) (s 2 + q) (by clear * - hs2008031; omega) (by clear * - m6 hs2008031; omega)
        have l2008038 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs2008031; omega) (by clear * - hs2008031; omega)
        have A2008039 := loc2t (s 6 + q)
        have w2008040 := Wc (s 6) (s 6 + q) (by ring)
        have w2008041 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008039 (by clear * - hA m6 m7 m8 hs2007996 hs2008008 hs2008031; omega) (by clear * - m6 m7 m8 hs2008008; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j3 j4 j5 j9 k2 k4 p2 p3 p4 p5 p6 p0 g3 g5 g9 w2008007 l2008015 w2008030 l2008038 w2008041 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w2008040 w2008041 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w2008007 l2008015 w2008040 hR; omega))
  ·
    have l2008042 := L4 (0) (s 0 + q) (by clear * - hs2007996; omega) (by clear * - m4 hs2007996; omega)
    have l2008043 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2007996; omega) (by clear * - hs2007996; omega)
    have A2008044 := loc2u (s 0 - q)
    have w2008045 := Wc (s 0 - q) (s 0) (by ring)
    have w2008046 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2008047 : s 0 - q = (s 6 - 1 * K) := by have hR := rU_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008044 (by clear * - hq1 hs2007996; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k6 k9 p5 p6 p7 p8 p9 p0 g5 g7 g8 w2007994 l2008042 w2008046 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2008045 w2008046 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w2008045 w2008046 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2008045 w2008046 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w2008045 w2008046 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g7 w2008045 w2008046 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p5 p6 p7 p8 g5 g7 g8 w2007994 l2008042 w2008045 w2008046 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p5 p6 p7 p8 g5 g7 g8 w2007994 l2008042 w2008045 w2008046 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 g8 w2008045 w2008046 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g8 w2008045 hR; omega)
    clear A2008044
    have l2008048 := L6 (-1) (s 0 - q) (by clear * - hs2008047; omega) (by clear * - m6 hs2008047; omega)
    have l2008049 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2008047; omega) (by clear * - hs2008047; omega)
    have A2008050 := loc2t (s 6 + q)
    have w2008051 := Wc (s 6) (s 6 + q) (by ring)
    have w2008052 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2008053 : s 6 + q = (s 0 + 1 * K) := by clear * - hs2008047; omega
    clear A2008050
    have l2008054 := L0 (1) (s 6 + q) (by clear * - hs2008047; omega) (by clear * - m0 hs2008047; omega)
    have l2008055 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs2008047; omega) (by clear * - hs2008047; omega)
    have A2008056 := loc2u (s 4 - q)
    have w2008057 := Wc (s 4 - q) (s 4) (by ring)
    have w2008058 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2008059 : s 4 - q = (s 0 + 0 * K) := by clear * - hs2007996; omega
    clear A2008056
    have l2008060 := L0 (0) (s 4 - q) (by clear * - hs2007996; omega) (by clear * - m0 hs2007996; omega)
    have l2008061 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs2007996; omega) (by clear * - hs2007996; omega)
    have A2008062 := loc2t (s 4 + q)
    have w2008063 := Wc (s 4) (s 4 + q) (by ring)
    have w2008064 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2008065 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008062 (by clear * - hA m0 m1 m2 m3 hs2007996 hs2008053; omega) (by clear * - m4 m5 hs2008053; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p4 p7 g1 g3 g7 w2007994 w2007995 l2008042 l2008043 w2008063 w2008064 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p4 p8 g1 g3 g8 w2007994 w2007995 l2008042 l2008043 w2008063 w2008064 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2007994 l2008042 w2008045 l2008048 w2008063 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 p0 g5 g7 g8 w2007994 w2007995 l2008042 l2008043 w2008063 w2008064 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k9 p5 p6 p7 p8 p9 p0 g5 g7 g8 w2007994 l2008042 w2008063 hR; omega)
    clear A2008062
    rcases hs2008065 with hs2008065 | hs2008065
    ·
      have l2008066 := L6 (0) (s 4 + q) (by clear * - hs2008065; omega) (by clear * - hs2008065; omega)
      have l2008067 := L6 (0) (s 4 + q - 1) (by clear * - hs2008065; omega) (by clear * - hs2008065; omega)
      have A2008068 := loc2t (s 8 + q)
      have w2008069 := Wc (s 8) (s 8 + q) (by ring)
      have w2008070 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs2008071 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008068 (by clear * - m7 hs2008053 hs2008065; omega) (by clear * - m8 m9 hlast hs2007996; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p4 p7 p8 g1 g3 g7 w2007995 l2008043 w2008064 l2008067 w2008070 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p4 p7 p8 g1 g3 g7 w2007995 l2008043 w2008064 l2008067 w2008070 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j8 p2 g2 g8 w2008069 w2008070 hR; omega); (next => clear * - j3 j7 p3 p4 p7 p8 g3 g7 w2008064 l2008067 w2008070 hR; omega); (next => clear * - j3 j7 p3 p4 p7 p8 g3 g7 w2008064 l2008067 w2008070 hR; omega); (next => clear * - j7 j8 p4 p7 p8 g7 g8 w2008064 l2008067 w2008069 hR; omega)
      clear A2008068
      have l2008072 := L1 (1) (s 8 + q) (by clear * - hs2008071; omega) (by clear * - hs2008071; omega)
      have l2008073 := L1 (1) (s 8 + q - 1) (by clear * - hs2008071; omega) (by clear * - hs2008071; omega)
      have A2008074 := loc2t (s 1 + q)
      have w2008075 := Wc (s 1) (s 1 + q) (by ring)
      have w2008076 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2008077 : s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008074 (by clear * - m0 hs2007996; omega) (by clear * - m1 m2 m3 hs2008065; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j7 j8 k2 p2 p3 p4 p7 p8 g3 g7 g8 w2007994 w2007995 l2008042 l2008043 w2008064 l2008067 w2008069 l2008072 w2008075 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 w2007995 l2008043 w2008063 w2008064 l2008066 l2008067 w2008076 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2008063 l2008066 w2008075 w2008076 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2008069 l2008072 w2008075 hR; omega)
      clear A2008074
      have l2008078 := L5 (0) (s 1 + q) (by clear * - hs2008077; omega) (by clear * - m5 hs2008077; omega)
      have l2008079 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs2007996; omega) (by clear * - hs2008077; omega)
      have A2008080 := loc2t (s 2 + q)
      have w2008081 := Wc (s 2) (s 2 + q) (by ring)
      have w2008082 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008080 (by clear * - hA m7 hs2007996 hs2008053 hs2008065 hs2008071; omega) (by clear * - m2 m3 hs2008065; omega); clear * - j7 j8 p2 p7 p8 g7 g8 w2008069 l2008072 w2008082 hR; omega)
    ·
      have l2008083 := L7 (0) (s 4 + q) (by clear * - hs2008065; omega) (by clear * - hs2008065; omega)
      have l2008084 := L7 (0) (s 4 + q - 1) (by clear * - hs2008065; omega) (by clear * - hs2008065; omega)
      have A2008085 := loc2t (s 5 + q)
      have w2008086 := Wc (s 5) (s 5 + q) (by ring)
      have w2008087 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs2008088 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008085 (by clear * - m4 hs2008065; omega) (by clear * - m5 hs2008053; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j9 k6 p6 p7 p9 p0 g7 g9 w2007994 l2008042 w2008063 l2008083 w2008086 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 g5 g7 g8 w2007994 w2007995 l2008042 l2008043 w2008064 l2008084 w2008087 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 g5 g7 g8 w2007994 w2007995 l2008042 l2008043 w2008064 l2008084 w2008087 hR; omega); (next => clear * - j0 j5 j6 j7 k6 p6 p7 p0 g5 g7 w2007994 l2008042 w2008063 l2008083 w2008087 hR; omega)
      clear A2008085
      have l2008089 := L7 (0) (s 5 + q) (by clear * - hs2008088; omega) (by clear * - hs2008088; omega)
      have l2008090 := L7 (0) (s 5 + q - 1) (by clear * - hs2008088; omega) (by clear * - hs2008088; omega)
      have A2008091 := loc2t (s 8 + q)
      have w2008092 := Wc (s 8) (s 8 + q) (by ring)
      have w2008093 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs2008094 : s 8 + q = (s 1 + 1 * K) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008091 (by clear * - m6 hs2008047 hs2008088; omega) (by clear * - m8 m9 hlast hs2007996; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 g5 g7 g8 w2007995 l2008043 w2008063 w2008064 l2008083 l2008084 w2008092 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j9 k6 p5 p6 p7 p8 p9 p0 g5 g7 g9 w2007994 l2008042 w2008063 l2008083 w2008092 w2008093 hR; omega); (next => clear * - j2 j8 p2 g2 g8 w2008092 w2008093 hR; omega); (next => clear * - j3 j8 p3 p4 p8 g3 g8 w2008064 l2008084 w2008092 hR; omega); (next => clear * - j0 j5 j6 j7 j9 k6 p4 p5 p6 p7 p9 p0 g5 g7 g9 w2007994 l2008042 w2008063 w2008064 l2008083 l2008084 w2008092 hR; omega); (next => clear * - j0 j5 j6 j7 j9 k6 p4 p5 p6 p7 p9 p0 g5 g7 g9 w2007994 l2008042 w2008063 w2008064 l2008083 l2008084 w2008092 hR; omega)
      clear A2008091
      have l2008095 := L1 (1) (s 8 + q) (by clear * - hs2008094; omega) (by clear * - m1 hs2008094; omega)
      have l2008096 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs2008094; omega) (by clear * - hs2008094; omega)
      have A2008097 := loc2t (s 1 + q)
      have w2008098 := Wc (s 1) (s 1 + q) (by ring)
      have w2008099 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008097 (by clear * - hA m4 hs2007996 hs2008047 hs2008088 hs2008094; omega) (by clear * - m1 m2 m3 m4 hs2008088; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j7 p1 p7 g1 g7 w2007994 l2008042 w2008063 l2008083 w2008098 hR; omega); (next => clear * - j0 j5 j6 j7 j9 k6 p5 p6 p7 p9 p0 g5 g7 g9 w2007994 l2008042 w2008063 l2008083 w2008092 l2008095 w2008098 hR; omega); (next => clear * - j0 j5 j6 j7 j9 k6 p5 p6 p7 p9 p0 g5 g7 g9 w2007994 l2008042 w2008063 l2008083 w2008092 l2008095 w2008098 hR; omega))
  ·
    have l2008100 := L6 (0) (s 0 + q) (by clear * - hs2007996; omega) (by clear * - m6 hs2007996; omega)
    have l2008101 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs2007996; omega) (by clear * - hs2007996; omega)
    have A2008102 := loc2t (s 6 + q)
    have w2008103 := Wc (s 6) (s 6 + q) (by ring)
    have w2008104 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2008105 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008102 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2007996; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j7 p7 g7 w2008103 hR; omega); (next => clear * - j7 p7 g7 w2008103 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j8 k2 k4 p1 p2 p3 p4 p5 p6 p8 g1 g3 g5 g8 w2007994 w2007995 l2008100 l2008101 w2008103 w2008104 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2008103 hR; omega); (next => clear * - j7 j8 p6 p7 p8 p0 g7 g8 w2007995 l2008101 w2008103 w2008104 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2007994 l2008100 w2008103 hR; omega)
    clear A2008102
    have l2008106 := L6 (0) (s 6 + q) (by clear * - hs2008105; omega) (by clear * - hs2008105; omega)
    have l2008107 := L6 (0) (s 6 + q - 1) (by clear * - hs2008105; omega) (by clear * - hs2008105; omega)
    have A2008108 := loc2t (s 1 + q)
    have w2008109 := Wc (s 1) (s 1 + q) (by ring)
    have w2008110 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2008111 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs2007996 hs2008105; omega
    clear A2008108
    have l2008112 := L6 (0) (s 1 + q) (by clear * - hs2008111; omega) (by clear * - hs2008111; omega)
    have l2008113 := L6 (0) (s 1 + q - 1) (by clear * - hs2008111; omega) (by clear * - hs2008111; omega)
    have A2008114 := loc2t (s 2 + q)
    have w2008115 := Wc (s 2) (s 2 + q) (by ring)
    have w2008116 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2008117 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs2007996 hs2008105; omega
    clear A2008114
    have l2008118 := L6 (0) (s 2 + q) (by clear * - hs2008117; omega) (by clear * - hs2008117; omega)
    have l2008119 := L6 (0) (s 2 + q - 1) (by clear * - hs2008117; omega) (by clear * - hs2008117; omega)
    have A2008120 := loc2t (s 3 + q)
    have w2008121 := Wc (s 3) (s 3 + q) (by ring)
    have w2008122 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2008123 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs2007996 hs2008105; omega
    clear A2008120
    have l2008124 := L6 (0) (s 3 + q) (by clear * - hs2008123; omega) (by clear * - hs2008123; omega)
    have l2008125 := L6 (0) (s 3 + q - 1) (by clear * - hs2008123; omega) (by clear * - hs2008123; omega)
    have A2008126 := loc2t (s 4 + q)
    have w2008127 := Wc (s 4) (s 4 + q) (by ring)
    have w2008128 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2008129 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs2007996 hs2008105; omega
    clear A2008126
    have l2008130 := L6 (0) (s 4 + q) (by clear * - hs2008129; omega) (by clear * - hs2008129; omega)
    have l2008131 := L6 (0) (s 4 + q - 1) (by clear * - hs2008129; omega) (by clear * - hs2008129; omega)
    have A2008132 := loc2t (s 5 + q)
    have w2008133 := Wc (s 5) (s 5 + q) (by ring)
    have w2008134 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2008135 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs2007996 hs2008105; omega
    clear A2008132
    have l2008136 := L6 (0) (s 5 + q) (by clear * - hs2008135; omega) (by clear * - hs2008135; omega)
    have l2008137 := L6 (0) (s 5 + q - 1) (by clear * - hs2008135; omega) (by clear * - hs2008135; omega)
    have A2008138 := loc2t (s 8 + q)
    have w2008139 := Wc (s 8) (s 8 + q) (by ring)
    have w2008140 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_22_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008138 (by clear * - hA m7 hs2007996 hs2008105; omega) (by clear * - m8 m9 hlast hs2007996; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j7 p1 p7 p8 g1 g7 w2008109 l2008112 w2008140 hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w2008109 l2008112 w2008140 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2008109 l2008112 w2008139 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2008115 l2008118 w2008139 hR; omega); (next => clear * - j3 j7 p3 p7 p8 g3 g7 w2008121 l2008124 w2008140 hR; omega); (next => clear * - j3 j7 p3 p7 p8 g3 g7 w2008121 l2008124 w2008140 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2008121 l2008124 w2008139 hR; omega); (next => clear * - j5 j7 j8 p5 p6 p7 p8 g5 g7 g8 w2008104 l2008107 w2008139 hR; omega); (next => clear * - j5 j7 p5 p6 p7 p8 g5 g7 w2008104 l2008107 w2008140 hR; omega); (next => clear * - j5 j7 p5 p6 p7 p8 g5 g7 w2008104 l2008107 w2008140 hR; omega); (next => clear * - j7 j8 p6 p7 p8 g7 g8 w2008104 l2008107 w2008139 hR; omega))
theorem sub3007420 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3007421 := loc2t (s 0 + q)
  have w3007422 := Wc (s 0) (s 0 + q) (by ring)
  have w3007423 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3007424 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007421 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g8 g9 w3007423 hR; omega); (next => clear * - j1 p1 g1 w3007422 hR; omega); (next => clear * - j1 p1 g1 w3007422 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k6 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 g9 w3007422 w3007423 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007422 w3007423 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007422 w3007423 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 p5 p6 p7 p8 p9 p0 g5 g7 g8 g9 w3007422 w3007423 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3007422 w3007423 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3007422 w3007423 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3007423 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3007422 w3007423 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g7 w3007422 w3007423 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g7 g8 w3007422 w3007423 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g7 g8 w3007422 w3007423 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 g8 w3007422 w3007423 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g8 g9 w3007422 hR; omega)
  clear A3007421
  rcases hs3007424 with hs3007424 | hs3007424 | hs3007424
  ·
    have l3007425 := L2 (0) (s 0 + q) (by clear * - hs3007424; omega) (by clear * - m2 hs3007424; omega)
    have l3007426 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3007424; omega) (by clear * - hs3007424; omega)
    have A3007427 := loc2t (s 7 + q)
    have w3007428 := Wc (s 7) (s 7 + q) (by ring)
    have w3007429 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3007430 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007427 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3007424; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3007429 hR; omega); (next => clear * - j7 g7 w3007429 hR; omega); (next => clear * - j8 p8 g8 w3007428 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3007429 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3007428 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w3007428 w3007429 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3007423 l3007426 w3007428 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3007423 l3007426 w3007428 hR; omega)
    clear A3007427
    have l3007431 := L0 (1) (s 7 + q) (by clear * - hs3007430; omega) (by clear * - hs3007430; omega)
    have l3007432 := L0 (1) (s 7 + q - 1) (by clear * - hs3007430; omega) (by clear * - hs3007430; omega)
    have A3007433 := loc2t (s 8 + q)
    have w3007434 := Wc (s 8) (s 8 + q) (by ring)
    have w3007435 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs3007436 : s 8 + q = (s 1 + 1 * K) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007433 (by clear * - m7 hs3007430; omega) (by clear * - m8 m9 hlast hs3007424; omega); rcases hR with hR | hR | hR; (next => clear * - j7 j8 p8 g7 g8 w3007429 l3007432 w3007434 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3007423 l3007426 w3007435 hR; omega)
    clear A3007433
    have l3007437 := L1 (1) (s 8 + q) (by clear * - hs3007436; omega) (by clear * - m1 hs3007436; omega)
    have l3007438 := L0 (1) (s 8 + q - 1) (by clear * - m7 hs3007430; omega) (by clear * - hs3007436; omega)
    have A3007439 := loc2t (s 9 + q)
    have w3007440 := Wc (s 9) (s 9 + q) (by ring)
    have w3007441 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs3007442 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by clear * - m8 m9 hlast hs3007424 hs3007436; omega
    clear A3007439
    have l3007443 := L1 (1) (s 9 + q) (by clear * - hs3007442; omega) (by clear * - hs3007442; omega)
    have l3007444 := L1 (1) (s 9 + q - 1) (by clear * - hs3007442; omega) (by clear * - hs3007442; omega)
    have A3007445 := loc2u (s 1 - q)
    have w3007446 := Wc (s 1 - q) (s 1) (by ring)
    have w3007447 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3007448 : s 1 - q = (s 8 - 1 * K) := by clear * - hs3007436; omega
    clear A3007445
    have l3007449 := L8 (-1) (s 1 - q) (by clear * - hs3007436; omega) (by clear * - hs3007442; omega)
    have l3007450 := L7 (-1) (s 1 - q - 1) (by clear * - hs3007430; omega) (by clear * - hs3007436; omega)
    have A3007451 := loc2u (s 2 - q)
    have w3007452 := Wc (s 2 - q) (s 2) (by ring)
    have w3007453 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs3007454 : s 2 - q = (s 0 + 0 * K) := by clear * - hs3007424; omega
    clear A3007451
    have l3007455 := L0 (0) (s 2 - q) (by clear * - hs3007424; omega) (by clear * - hs3007424 hs3007430; omega)
    have l3007456 := L9 (-1) (s 2 - q - 1) (by clear * - hs3007442; omega) (by clear * - hs3007424; omega)
    have A3007457 := loc2t (s 1 + q)
    have w3007458 := Wc (s 1) (s 1 + q) (by ring)
    have w3007459 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3007460 : s 1 + q = (s 3 + 0 * K) ∨ s 1 + q = (s 5 + 0 * K) := by have hR := rT_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007457 (by clear * - hs3007424 hs3007430; omega) (by clear * - hq1 hs3007436; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 j9 p8 p9 p0 g7 g8 g9 w3007422 w3007423 l3007425 l3007426 w3007429 l3007432 w3007458 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p1 p8 p9 p0 g7 g8 g9 w3007423 l3007426 w3007429 l3007432 w3007458 w3007459 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w3007458 w3007459 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 p1 p5 p6 p7 p8 p9 p0 g5 g7 g8 g9 w3007423 l3007426 w3007458 w3007459 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p1 p8 p9 p0 g7 g8 g9 w3007423 l3007426 w3007429 l3007432 w3007458 w3007459 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w3007458 w3007459 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3007428 l3007431 w3007458 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3007423 l3007426 w3007458 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3007423 l3007426 w3007458 hR; omega)
    clear A3007457
    rcases hs3007460 with hs3007460 | hs3007460
    ·
      have l3007461 := L3 (0) (s 1 + q) (by clear * - hs3007460; omega) (by clear * - m3 hs3007460; omega)
      have l3007462 := L2 (0) (s 1 + q - 1) (by clear * - hs3007424 hs3007430; omega) (by clear * - hs3007460; omega)
      have A3007463 := loc2t (s 3 + q)
      have w3007464 := Wc (s 3) (s 3 + q) (by ring)
      have w3007465 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007463 (by clear * - hA m3 m4 m5 m6 hs3007430 hs3007436 hs3007460; omega) (by clear * - m3 m4 m5 m6 hs3007430; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j7 j8 p3 p8 g7 g8 w3007422 l3007425 w3007429 l3007432 w3007465 hR; omega); (next => clear * - j7 j8 p3 p8 g7 g8 w3007422 l3007425 w3007429 l3007432 w3007465 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 p0 g3 g5 g7 w3007422 l3007425 w3007428 l3007431 w3007465 hR; omega); (next => clear * - j1 j3 p1 p0 g1 g3 w3007423 l3007426 w3007464 w3007465 hR; omega); (next => clear * - j7 j8 j9 p8 p9 p0 g7 g8 g9 w3007423 l3007426 w3007429 l3007432 w3007458 l3007461 w3007464 hR; omega))
    ·
      have l3007466 := L5 (0) (s 1 + q) (by clear * - hs3007460; omega) (by clear * - m5 hs3007460; omega)
      have l3007467 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs3007460; omega) (by clear * - hs3007460; omega)
      have A3007468 := loc2t (s 2 + q)
      have w3007469 := Wc (s 2) (s 2 + q) (by ring)
      have w3007470 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3007471 : s 2 + q = (s 6 + 0 * K) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007468 (by clear * - m1 hs3007460; omega) (by clear * - hq1 hs3007424; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 j9 p8 p9 p0 g7 g8 g9 w3007422 w3007423 l3007425 l3007426 w3007429 l3007432 w3007458 l3007466 w3007469 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w3007428 l3007431 w3007470 hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w3007428 l3007431 w3007470 hR; omega); (next => clear * - j8 j9 p2 p8 p9 p0 g8 g9 w3007423 l3007426 w3007470 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3007422 l3007425 w3007429 l3007432 w3007469 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3007422 l3007425 w3007429 l3007432 w3007469 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 p0 g3 g5 g7 w3007422 l3007425 w3007428 l3007431 w3007469 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 p0 g3 g5 g7 w3007422 l3007425 w3007428 l3007431 w3007469 hR; omega)
      clear A3007468
      have l3007472 := L6 (0) (s 2 + q) (by clear * - hs3007471; omega) (by clear * - m6 hs3007471; omega)
      have l3007473 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs3007471; omega) (by clear * - hs3007471; omega)
      have A3007474 := loc2t (s 5 + q)
      have w3007475 := Wc (s 5) (s 5 + q) (by ring)
      have w3007476 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007474 (by clear * - hA m6 hs3007424 hs3007430 hs3007460 hs3007471; omega) (by clear * - m5 m6 hs3007430; omega); clear * - j7 j8 j9 p8 p9 p0 g7 g8 g9 w3007423 l3007426 w3007429 l3007432 w3007458 l3007466 w3007475 hR; omega)
  ·
    have l3007477 := L4 (0) (s 0 + q) (by clear * - hs3007424; omega) (by clear * - m4 hs3007424; omega)
    have l3007478 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3007424; omega) (by clear * - hs3007424; omega)
    have A3007479 := loc2t (s 4 + q)
    have w3007480 := Wc (s 4) (s 4 + q) (by ring)
    have w3007481 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3007482 : s 4 + q = (s 6 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007479 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3007424; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k6 p4 p5 p6 p7 p8 p9 p0 g5 g7 g8 g9 w3007422 w3007423 l3007477 l3007478 w3007481 hR; omega); (next => clear * - j5 p5 g5 w3007480 hR; omega); (next => clear * - j5 p5 g5 w3007480 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p4 p7 p8 p9 p0 g7 g8 g9 w3007423 l3007478 w3007481 hR; omega); (next => clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w3007422 w3007423 l3007477 l3007478 w3007480 w3007481 hR; omega); (next => clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3007423 l3007478 w3007481 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 g5 g7 g8 w3007422 w3007423 l3007477 l3007478 w3007480 w3007481 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 g5 g7 g8 w3007422 w3007423 l3007477 l3007478 w3007480 w3007481 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 p0 g5 g7 g8 w3007422 w3007423 l3007477 l3007478 w3007480 w3007481 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 p5 p6 p7 p8 p9 p0 g5 g7 g8 g9 w3007422 l3007477 w3007480 hR; omega)
    clear A3007479
    have l3007483 := L6 (0) (s 4 + q) (by clear * - hs3007482; omega) (by clear * - m6 hs3007482; omega)
    have l3007484 := L5 (0) (s 4 + q - 1) (by clear * - m5 hs3007482; omega) (by clear * - hs3007482; omega)
    have A3007485 := loc2t (s 6 + q)
    have w3007486 := Wc (s 6) (s 6 + q) (by ring)
    have w3007487 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3007488 : s 6 + q = (s 2 + 1 * K) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007485 (by clear * - hA m6 m7 m8 m9 hlast hs3007424 hs3007482; omega) (by clear * - m6 m7 m8 m9 hlast hs3007424; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 j9 p4 p6 p7 p8 p9 p0 g7 g8 g9 w3007423 l3007478 w3007481 l3007484 w3007486 w3007487 hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w3007480 l3007483 w3007486 w3007487 hR; omega); (next => clear * - j7 j8 j9 p4 p6 p7 p8 p9 p0 g7 g8 g9 w3007423 l3007478 w3007481 l3007484 w3007486 w3007487 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p4 p6 p7 p8 p9 p0 g7 g8 g9 w3007423 l3007478 w3007481 l3007484 w3007486 w3007487 hR; omega); (next => clear * - j3 j5 p3 p5 p6 g3 g5 w3007480 l3007483 w3007486 w3007487 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3007423 l3007478 w3007486 hR; omega)
    clear A3007485
    have l3007489 := L2 (1) (s 6 + q) (by clear * - hs3007488; omega) (by clear * - m2 hs3007488; omega)
    have l3007490 := L1 (1) (s 6 + q - 1) (by clear * - m1 hs3007488; omega) (by clear * - hs3007488; omega)
    have A3007491 := loc2t (s 2 + q)
    have w3007492 := Wc (s 2) (s 2 + q) (by ring)
    have w3007493 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3007494 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007491 (by clear * - m0 m1 hs3007424; omega) (by clear * - hq1 hs3007488; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 p5 g2 g5 w3007492 w3007493 hR; omega); (next => clear * - j7 j8 j9 p4 p7 p8 p9 p0 g7 g8 g9 w3007423 l3007478 w3007481 l3007484 w3007486 l3007489 w3007492 hR; omega)
    clear A3007491
    have l3007495 := L4 (0) (s 2 + q) (by clear * - hs3007494; omega) (by clear * - hs3007494; omega)
    have l3007496 := L4 (0) (s 2 + q - 1) (by clear * - hs3007494; omega) (by clear * - hs3007494; omega)
    have A3007497 := loc2t (s 1 + q)
    have w3007498 := Wc (s 1) (s 1 + q) (by ring)
    have w3007499 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3007500 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs3007424 hs3007494; omega
    clear A3007497
    have l3007501 := L4 (0) (s 1 + q) (by clear * - hs3007500; omega) (by clear * - hs3007500; omega)
    have l3007502 := L4 (0) (s 1 + q - 1) (by clear * - hs3007500; omega) (by clear * - hs3007500; omega)
    have A3007503 := loc2t (s 3 + q)
    have w3007504 := Wc (s 3) (s 3 + q) (by ring)
    have w3007505 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3007506 : s 3 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007503 (by clear * - m1 m2 hs3007500; omega) (by clear * - m3 hs3007482; omega); rcases hR with hR | hR | hR; (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3007423 l3007478 w3007480 l3007483 w3007504 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j5 p3 p5 g2 g5 w3007493 l3007496 w3007505 hR; omega)
    clear A3007503
    have l3007507 := L5 (0) (s 3 + q) (by clear * - hs3007506; omega) (by clear * - m3 hs3007482; omega)
    have l3007508 := L4 (0) (s 3 + q - 1) (by clear * - m2 hs3007494; omega) (by clear * - hs3007506; omega)
    have A3007509 := loc2t (s 7 + q)
    have w3007510 := Wc (s 7) (s 7 + q) (by ring)
    have w3007511 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3007512 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007509 (by clear * - m6 hs3007488; omega) (by clear * - m7 m8 m9 hlast hs3007424; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3007423 l3007478 w3007510 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3007423 l3007478 w3007510 hR; omega)
    clear A3007509
    have l3007513 := L2 (1) (s 7 + q) (by clear * - hs3007512; omega) (by clear * - hs3007512; omega)
    have l3007514 := L2 (1) (s 7 + q - 1) (by clear * - hs3007512; omega) (by clear * - hs3007512; omega)
    have A3007515 := loc2t (s 8 + q)
    have w3007516 := Wc (s 8) (s 8 + q) (by ring)
    have w3007517 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs3007518 : s 8 + q = (s 3 + 1 * K) := by have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007515 (by clear * - m7 hs3007512; omega) (by clear * - m8 m9 hlast hs3007424; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j7 j8 p7 p8 g2 g7 g8 w3007480 l3007483 w3007493 l3007496 w3007516 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3007423 l3007478 w3007517 hR; omega)
    clear A3007515
    have l3007519 := L3 (1) (s 8 + q) (by clear * - hs3007518; omega) (by clear * - m8 m9 hlast hs3007424; omega)
    have l3007520 := L2 (1) (s 8 + q - 1) (by clear * - m6 m7 hs3007488; omega) (by clear * - hs3007518; omega)
    have A3007521 := loc2t (s 9 + q)
    have w3007522 := Wc (s 9) (s 9 + q) (by ring)
    have w3007523 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs3007524 : ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by clear * - m8 m9 hlast hs3007424 hs3007518; omega
    clear A3007521
    have l3007525 := L3 (1) (s 9 + q) (by clear * - hs3007524; omega) (by clear * - hs3007524; omega)
    have l3007526 := L3 (1) (s 9 + q - 1) (by clear * - hs3007524; omega) (by clear * - hs3007524; omega)
    have A3007527 := loc2u (s 0 - q)
    have w3007528 := Wc (s 0 - q) (s 0) (by ring)
    have w3007529 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_10_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007527 (by clear * - hq1 hs3007424; omega) (by clear * - hA m6 m7 hs3007424 hs3007482 hs3007506 hs3007518; omega); clear * - j0 j3 j5 j6 j7 k6 p3 p5 p6 p7 g3 g5 g7 w3007422 w3007423 l3007477 l3007478 w3007510 l3007513 w3007529 hR; omega)
  ·
    have l3007530 := L6 (0) (s 0 + q) (by clear * - hs3007424; omega) (by clear * - m6 hs3007424; omega)
    have l3007531 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3007424; omega) (by clear * - hs3007424; omega)
    have A3007532 := loc2t (s 6 + q)
    have w3007533 := Wc (s 6) (s 6 + q) (by ring)
    have w3007534 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007532 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3007424; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 j9 p6 p7 p8 p9 p0 g7 g8 g9 w3007423 l3007531 w3007534 hR; omega); (next => clear * - j7 p7 g7 w3007533 hR; omega); (next => clear * - j7 p7 g7 w3007533 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j8 k2 k4 p1 p2 p3 p4 p5 p6 p8 g1 g3 g5 g8 w3007422 w3007423 l3007530 l3007531 w3007533 w3007534 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w3007533 hR; omega); (next => clear * - j7 j8 p6 p7 p8 p0 g7 g8 w3007423 l3007531 w3007533 w3007534 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w3007533 hR; omega))
theorem sub3584 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3585 := loc2t (s 6 + q)
  have w3586 := Wc (s 6) (s 6 + q) (by ring)
  have w3587 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs3588 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) ∨ s 6 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 6 + q ∧ s 6 + q < (s 4 + 1 * K)) := by have hR := rT_14_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3585 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w3587 hR; omega); (next => clear * - j6 g6 w3587 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w3586 w3587 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w3586 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w3586 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w3586 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 p0 g1 g3 g5 g6 w3586 w3587 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 g8 g9 w3586 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j6 p2 g2 g6 w3586 w3587 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3586 hR; omega); (next => clear * - j5 p5 p6 g5 w3587 hR; omega); (next => clear * - j5 p5 p6 g5 w3587 hR; omega); (next => clear * - j6 p6 g6 w3586 hR; omega)
  clear A3585
  rcases hs3588 with hs3588 | hs3588 | hs3588 | hs3588 | hs3588 | hs3588
  ·
    have l3589 := L7 (0) (s 6 + q) (by clear * - hs3588; omega) (by clear * - hs3588; omega)
    have l3590 := L7 (0) (s 6 + q - 1) (by clear * - hs3588; omega) (by clear * - hs3588; omega)
    have A3591 := loc2t (s 4 + q)
    have w3592 := Wc (s 4) (s 4 + q) (by ring)
    have w3593 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3594 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3591 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 hs3588; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 p5 g5 w3592 hR; omega); (next => clear * - j5 p5 g5 w3592 hR; omega); (next => clear * - j4 j6 p6 g4 g6 w3592 w3593 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3592 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3586 l3589 w3592 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3586 l3589 w3592 hR; omega)
    clear A3591
    have l3595 := L4 (0) (s 4 + q) (by clear * - hs3594; omega) (by clear * - hs3594; omega)
    have l3596 := L4 (0) (s 4 + q - 1) (by clear * - hs3594; omega) (by clear * - hs3594; omega)
    have A3597 := loc2t (s 0 + q)
    have w3598 := Wc (s 0) (s 0 + q) (by ring)
    have w3599 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3600 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m5 m8 m9 hlast hs3588 hs3594; omega
    clear A3597
    have l3601 := L4 (0) (s 0 + q) (by clear * - hs3600; omega) (by clear * - hs3600; omega)
    have l3602 := L4 (0) (s 0 + q - 1) (by clear * - hs3600; omega) (by clear * - hs3600; omega)
    have A3603 := loc2t (s 1 + q)
    have w3604 := Wc (s 1) (s 1 + q) (by ring)
    have w3605 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3606 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m5 m8 m9 hlast hs3588 hs3594; omega
    clear A3603
    have l3607 := L4 (0) (s 1 + q) (by clear * - hs3606; omega) (by clear * - hs3606; omega)
    have l3608 := L4 (0) (s 1 + q - 1) (by clear * - hs3606; omega) (by clear * - hs3606; omega)
    have A3609 := loc2t (s 2 + q)
    have w3610 := Wc (s 2) (s 2 + q) (by ring)
    have w3611 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3612 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m5 m8 m9 hlast hs3588 hs3594; omega
    clear A3609
    have l3613 := L4 (0) (s 2 + q) (by clear * - hs3612; omega) (by clear * - hs3612; omega)
    have l3614 := L4 (0) (s 2 + q - 1) (by clear * - hs3612; omega) (by clear * - hs3612; omega)
    have A3615 := loc2t (s 3 + q)
    have w3616 := Wc (s 3) (s 3 + q) (by ring)
    have w3617 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3618 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m5 m8 m9 hlast hs3588 hs3594; omega
    clear A3615
    have l3619 := L4 (0) (s 3 + q) (by clear * - hs3618; omega) (by clear * - hs3618; omega)
    have l3620 := L4 (0) (s 3 + q - 1) (by clear * - hs3618; omega) (by clear * - hs3618; omega)
    have A3621 := loc2t (s 5 + q)
    have w3622 := Wc (s 5) (s 5 + q) (by ring)
    have w3623 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3621 (by clear * - hA m0 m1 m2 m3 m8 m9 hlast hs3588 hs3594; omega) (by clear * - m5 hs3588; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p6 g5 g6 w3623 hR; omega); (next => clear * - j5 j6 p6 g5 g6 w3623 hR; omega); (next => clear * - j5 j6 p6 g5 g6 w3586 l3589 w3623 hR; omega))
  ·
    have l3624 := L1 (1) (s 6 + q) (by clear * - hs3588; omega) (by clear * - m1 hs3588; omega)
    have l3625 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs3588; omega) (by clear * - hs3588; omega)
    have A3626 := loc2t (s 0 + q)
    have w3627 := Wc (s 0) (s 0 + q) (by ring)
    have w3628 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3629 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_4_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3626 (by clear * - m6 m7 m8 m9 hlast hs3588; omega) (by clear * - hq1 m0 hs3588; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w3627 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3586 l3624 w3628 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w3587 l3625 w3628 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w3627 w3628 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3627 w3628 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 p5 p6 g0 g5 w3587 l3625 w3628 hR; omega); (next => clear * - j0 j5 p5 p6 g0 g5 w3587 l3625 w3628 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w3587 l3625 w3628 hR; omega)
    clear A3626
    have l3630 := L4 (0) (s 0 + q) (by clear * - hs3629; omega) (by clear * - m4 hs3629; omega)
    have l3631 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3629; omega) (by clear * - hs3629; omega)
    have A3632 := loc2t (s 1 + q)
    have w3633 := Wc (s 1) (s 1 + q) (by ring)
    have w3634 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3632 (by clear * - m0 hs3629; omega) (by clear * - hq1 hs3588; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j5 p1 p5 p6 g1 g5 w3587 l3625 w3633 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j7 j8 j9 k2 k4 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 g9 w3586 w3587 l3624 l3625 w3633 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j7 j8 j9 k2 k4 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 g9 w3586 w3587 l3624 l3625 w3633 hR; omega))
  ·
    have l3635 := L1 (1) (s 6 + q) (by clear * - hs3588; omega) (by clear * - hs3588; omega)
    have l3636 := L1 (1) (s 6 + q - 1) (by clear * - hs3588; omega) (by clear * - hs3588; omega)
    have A3637 := loc2t (s 0 + q)
    have w3638 := Wc (s 0) (s 0 + q) (by ring)
    have w3639 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3640 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_4_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3637 (by clear * - m6 m7 m8 m9 hlast hs3588; omega) (by clear * - hq1 m0 hs3588; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w3638 hR; omega); (next => clear * - j0 j2 j7 j8 j9 k2 p2 p7 p8 p9 p0 g7 g8 g9 w3586 l3635 w3638 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 k2 k4 p2 p3 p4 p5 p6 g3 g5 g6 w3586 l3635 w3638 w3639 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w3638 w3639 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3638 w3639 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 k2 k4 p2 p3 p4 p5 p6 g3 g5 g6 w3586 l3635 w3638 w3639 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3638 w3639 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3638 w3639 hR; omega)
    clear A3637
    have l3641 := L4 (0) (s 0 + q) (by clear * - hs3640; omega) (by clear * - m4 hs3640; omega)
    have l3642 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3640; omega) (by clear * - hs3640; omega)
    have A3643 := loc2t (s 1 + q)
    have w3644 := Wc (s 1) (s 1 + q) (by ring)
    have w3645 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3646 : s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3643 (by clear * - m0 hs3640; omega) (by clear * - hq1 hs3588; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w3586 l3635 w3644 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j4 j5 j7 j8 j9 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 g9 w3586 w3587 l3635 l3636 w3645 hR; omega)
    clear A3643
    have l3647 := L5 (0) (s 1 + q) (by clear * - hs3646; omega) (by clear * - hq1 hs3588; omega)
    have l3648 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs3640; omega) (by clear * - hs3646; omega)
    have A3649 := loc2t (s 2 + q)
    have w3650 := Wc (s 2) (s 2 + q) (by ring)
    have w3651 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3649 (by clear * - hs3588 hs3646; omega) (by clear * - hq1 m2 m3 hs3640; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j7 j8 j9 k4 p3 p4 p6 p7 p8 p9 p0 g3 g7 g8 g9 w3586 w3587 l3635 l3636 w3638 l3641 w3650 hR; omega); (next => clear * - j2 j6 p2 g2 g6 w3587 l3636 w3650 hR; omega); (next => clear * - j2 j6 p2 g2 g6 w3587 l3636 w3650 hR; omega); (next => clear * - j0 j3 j4 j8 j9 k4 p3 p4 p8 p9 p0 g3 g8 g9 w3638 l3641 w3650 hR; omega); (next => clear * - j0 j3 j4 j8 j9 k4 p3 p4 p8 p9 p0 g3 g8 g9 w3638 l3641 w3650 hR; omega); (next => clear * - j0 j3 j4 j9 k4 p3 p4 p9 p0 g3 g9 w3638 l3641 w3650 hR; omega); (next => clear * - j7 j8 p2 p7 p8 g7 g8 w3586 l3635 w3651 hR; omega); (next => clear * - j7 j8 p2 p7 p8 g7 g8 w3586 l3635 w3651 hR; omega); (next => clear * - j7 j8 j9 p2 p7 p8 p9 g7 g8 g9 w3586 l3635 w3651 hR; omega))
  ·
    have l3652 := L2 (1) (s 6 + q) (by clear * - hs3588; omega) (by clear * - hs3588; omega)
    have l3653 := L2 (1) (s 6 + q - 1) (by clear * - hs3588; omega) (by clear * - hs3588; omega)
    have A3654 := loc2t (s 0 + q)
    have w3655 := Wc (s 0) (s 0 + q) (by ring)
    have w3656 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3654 (by clear * - m6 m7 m8 m9 hlast hs3588; omega) (by clear * - hq1 m0 m1 hs3588; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w3587 l3653 w3655 w3656 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3655 w3656 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3655 w3656 hR; omega); (next => clear * - j3 j7 j8 j9 p3 p7 p8 p9 p0 g3 g7 g8 g9 w3586 l3652 w3656 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w3587 l3653 w3655 w3656 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3655 w3656 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w3587 l3653 w3655 w3656 hR; omega))
  ·
    have l3657 := L3 (1) (s 6 + q) (by clear * - hs3588; omega) (by clear * - m3 hs3588; omega)
    have l3658 := L2 (1) (s 6 + q - 1) (by clear * - m2 hs3588; omega) (by clear * - hs3588; omega)
    have A3659 := loc2t (s 0 + q)
    have w3660 := Wc (s 0) (s 0 + q) (by ring)
    have w3661 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3659 (by clear * - m6 m7 m8 m9 hlast hs3588; omega) (by clear * - hq1 m0 m1 m2 hs3588; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3660 w3661 hR; omega); (next => clear * - j0 j4 j7 j8 j9 k4 p4 p7 p8 p9 p0 g7 g8 g9 w3586 l3657 w3660 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w3587 l3658 w3660 w3661 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3660 w3661 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w3587 l3658 w3660 w3661 hR; omega))
  ·
    have l3662 := L3 (1) (s 6 + q) (by clear * - hs3588; omega) (by clear * - hs3588; omega)
    have l3663 := L3 (1) (s 6 + q - 1) (by clear * - hs3588; omega) (by clear * - hs3588; omega)
    have A3664 := loc2t (s 0 + q)
    have w3665 := Wc (s 0) (s 0 + q) (by ring)
    have w3666 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3664 (by clear * - m6 m7 m8 m9 hlast hs3588; omega) (by clear * - hq1 m0 m1 m2 hs3588; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3665 w3666 hR; omega); (next => clear * - j0 j4 j7 j8 j9 k4 p4 p7 p8 p9 p0 g7 g8 g9 w3586 l3662 w3665 hR; omega); (next => clear * - j0 j4 j5 j6 k4 p4 p5 p6 g5 g6 w3586 l3662 w3665 w3666 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3665 w3666 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3665 w3666 hR; omega))
theorem sub1016158 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016113 : s 0 + q = (s 2 + 0 * K))
    (hs1016120 : s 2 - q = (s 0 + 0 * K))
    (hs1016127 : s 9 + q = (s 1 + 1 * K))
    (hs1016134 : s 1 - q = (s 9 - 1 * K))
    (hs1016141 : s 6 + q = (s 9 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016114 := L2 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m2 hs1016113; omega)
  have l1016115 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016118 := Wc (s 2 - q) (s 2) (by ring)
  have w1016119 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1016121 := L0 (0) (s 2 - q) (by clear * - hs1016113; omega) (by clear * - m0 hs1016113; omega)
  have l1016122 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016125 := Wc (s 9) (s 9 + q) (by ring)
  have w1016126 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1016128 := L1 (1) (s 9 + q) (by clear * - hs1016127; omega) (by clear * - m1 hs1016127; omega)
  have l1016129 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1016127; omega) (by clear * - hs1016127; omega)
  have w1016132 := Wc (s 1 - q) (s 1) (by ring)
  have w1016133 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l1016135 := L9 (-1) (s 1 - q) (by clear * - hs1016134; omega) (by clear * - m9 hlast hs1016127; omega)
  have l1016136 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1016127; omega) (by clear * - hs1016127; omega)
  have w1016139 := Wc (s 6) (s 6 + q) (by ring)
  have w1016140 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1016156 := L9 (0) (s 6 + q) (by clear * - hs1016141; omega) (by clear * - m1 hs1016113 hs1016127 hs1016141; omega)
  have l1016157 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1016141; omega) (by clear * - hs1016141; omega)
  have A1016159 := loc2t (s 5 + q)
  have w1016160 := Wc (s 5) (s 5 + q) (by ring)
  have w1016161 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs1016162 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016159 (by clear * - hA m1 m2 m3 m4 m6 m7 m8 hs1016127 hs1016141; omega) (by clear * - m5 hs1016141; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p6 g5 g6 w1016161 hR; omega); (next => clear * - j5 j6 p6 g5 g6 w1016161 hR; omega); (next => clear * - j5 j8 p6 p8 g5 g8 w1016140 l1016157 w1016161 hR; omega); (next => clear * - j5 j8 p6 p8 g5 g8 w1016140 l1016157 w1016161 hR; omega); (next => clear * - hR; omega)
  clear A1016159
  have l1016163 := L8 (0) (s 5 + q) (by clear * - hs1016162; omega) (by clear * - hs1016162; omega)
  have l1016164 := L8 (0) (s 5 + q - 1) (by clear * - hs1016162; omega) (by clear * - hs1016162; omega)
  have A1016165 := loc2u (s 3 - q)
  have w1016166 := Wc (s 3 - q) (s 3) (by ring)
  have w1016167 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs1016168 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - hA m1 m2 m3 m4 hs1016113 hs1016134 hs1016162; omega
  clear A1016165
  have l1016169 := L0 (0) (s 3 - q) (by clear * - hs1016168; omega) (by clear * - hs1016168; omega)
  have l1016170 := L0 (0) (s 3 - q - 1) (by clear * - hs1016168; omega) (by clear * - hs1016168; omega)
  have A1016171 := loc2t (s 1 + q)
  have w1016172 := Wc (s 1) (s 1 + q) (by ring)
  have w1016173 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1016174 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016171 (by clear * - hA m1 m2 m3 m4 hs1016127 hs1016141 hs1016162; omega) (by clear * - m1 m2 m3 m4 hs1016162; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p2 p3 p0 g1 g3 w1016139 l1016156 w1016166 l1016169 w1016173 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p2 p3 p0 g1 g3 w1016139 l1016156 w1016166 l1016169 w1016173 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 p5 g1 g4 w1016161 l1016164 w1016166 l1016169 w1016172 hR; omega); (next => clear * - j1 j4 p1 p4 p5 g1 g4 w1016161 l1016164 w1016166 l1016169 w1016172 hR; omega)
  clear A1016171
  have l1016175 := L7 (0) (s 1 + q) (by clear * - hs1016174; omega) (by clear * - hs1016174; omega)
  have l1016176 := L7 (0) (s 1 + q - 1) (by clear * - hs1016174; omega) (by clear * - hs1016174; omega)
  have A1016177 := loc2t (s 2 + q)
  have w1016178 := Wc (s 2) (s 2 + q) (by ring)
  have w1016179 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1016180 : s 2 + q = (s 8 + 0 * K) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016177 (by clear * - m1 hs1016174; omega) (by clear * - m2 m3 m4 hs1016162; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 p3 g1 g3 w1016166 l1016169 w1016172 l1016175 w1016178 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p2 p3 g1 g3 w1016166 l1016169 w1016178 w1016179 hR; omega)
  clear A1016177
  have l1016181 := L8 (0) (s 2 + q) (by clear * - hs1016180; omega) (by clear * - m2 m3 m4 hs1016162; omega)
  have l1016182 := L7 (0) (s 2 + q - 1) (by clear * - m1 hs1016174; omega) (by clear * - hs1016180; omega)
  have A1016183 := loc2t (s 3 + q)
  have w1016184 := Wc (s 3) (s 3 + q) (by ring)
  have w1016185 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1016186 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - m2 m3 m4 hs1016162 hs1016180; omega
  clear A1016183
  have l1016187 := L8 (0) (s 3 + q) (by clear * - hs1016186; omega) (by clear * - hs1016186; omega)
  have l1016188 := L8 (0) (s 3 + q - 1) (by clear * - hs1016186; omega) (by clear * - hs1016186; omega)
  have A1016189 := loc2t (s 4 + q)
  have w1016190 := Wc (s 4) (s 4 + q) (by ring)
  have w1016191 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs1016192 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - m2 m3 m4 hs1016162 hs1016180; omega
  clear A1016189
  have l1016193 := L8 (0) (s 4 + q) (by clear * - hs1016192; omega) (by clear * - hs1016192; omega)
  have l1016194 := L8 (0) (s 4 + q - 1) (by clear * - hs1016192; omega) (by clear * - hs1016192; omega)
  have A1016195 := loc2t (s 7 + q)
  have w1016196 := Wc (s 7) (s 7 + q) (by ring)
  have w1016197 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1016198 : s 7 + q = (s 0 + 1 * K) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016195 (by clear * - m6 hs1016141; omega) (by clear * - m3 m4 m9 hlast hs1016162 hs1016168 hs1016174; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p2 p3 p0 g1 g3 w1016166 l1016169 w1016173 l1016176 w1016196 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p7 p0 g1 g3 w1016139 l1016156 w1016166 l1016169 w1016197 hR; omega)
  clear A1016195
  have l1016199 := L0 (1) (s 7 + q) (by clear * - hs1016198; omega) (by clear * - hs1016168 hs1016198; omega)
  have l1016200 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs1016198; omega) (by clear * - hs1016198; omega)
  have A1016201 := loc2t (s 8 + q)
  have w1016202 := Wc (s 8) (s 8 + q) (by ring)
  have w1016203 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs1016204 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by clear * - hA m2 m3 m4 hs1016113 hs1016127 hs1016162 hs1016174; omega
  clear A1016201
  have l1016205 := L0 (1) (s 8 + q) (by clear * - hs1016204; omega) (by clear * - hs1016204; omega)
  have l1016206 := L0 (1) (s 8 + q - 1) (by clear * - hs1016204; omega) (by clear * - hs1016204; omega)
  have A1016207 := loc2u (s 0 - q)
  have w1016208 := Wc (s 0 - q) (s 0) (by ring)
  have w1016209 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs1016210 : s 0 - q = (s 7 - 1 * K) := by clear * - hs1016198; omega
  clear A1016207
  have l1016211 := L7 (-1) (s 0 - q) (by clear * - hs1016198; omega) (by clear * - hs1016204; omega)
  have l1016212 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1016198; omega) (by clear * - hs1016198; omega)
  have A1016213 := loc2u (s 4 - q)
  have w1016214 := Wc (s 4 - q) (s 4) (by ring)
  have w1016215 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs1016216 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by clear * - hA m3 m4 m9 hlast hs1016127 hs1016162 hs1016168; omega
  clear A1016213
  have l1016217 := L0 (0) (s 4 - q) (by clear * - hs1016216; omega) (by clear * - hs1016216; omega)
  have l1016218 := L0 (0) (s 4 - q - 1) (by clear * - hs1016216; omega) (by clear * - hs1016216; omega)
  have A1016219 := loc2u (s 5 - q)
  have w1016220 := Wc (s 5 - q) (s 5) (by ring)
  have w1016221 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have hs1016222 : ((s 0 + 0 * K) < s 5 - q ∧ s 5 - q < (s 1 + 0 * K)) := by clear * - hA m1 m2 m3 m4 hs1016113 hs1016127 hs1016162; omega
  clear A1016219
  have l1016223 := L0 (0) (s 5 - q) (by clear * - hs1016222; omega) (by clear * - hs1016222; omega)
  have l1016224 := L0 (0) (s 5 - q - 1) (by clear * - hs1016222; omega) (by clear * - hs1016222; omega)
  have A1016225 := loc2u (s 6 - q)
  have w1016226 := Wc (s 6 - q) (s 6) (by ring)
  have w1016227 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016225 (by clear * - m3 m4 m5 hs1016168; omega) (by clear * - m6 hs1016174; omega); clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w1016139 l1016156 w1016166 l1016169 w1016226 hR; omega)

theorem sub1016137 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016113 : s 0 + q = (s 2 + 0 * K))
    (hs1016120 : s 2 - q = (s 0 + 0 * K))
    (hs1016127 : s 9 + q = (s 1 + 1 * K))
    (hs1016134 : s 1 - q = (s 9 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016114 := L2 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m2 hs1016113; omega)
  have l1016115 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016118 := Wc (s 2 - q) (s 2) (by ring)
  have w1016119 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1016121 := L0 (0) (s 2 - q) (by clear * - hs1016113; omega) (by clear * - m0 hs1016113; omega)
  have l1016122 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016125 := Wc (s 9) (s 9 + q) (by ring)
  have w1016126 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1016128 := L1 (1) (s 9 + q) (by clear * - hs1016127; omega) (by clear * - m1 hs1016127; omega)
  have l1016129 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1016127; omega) (by clear * - hs1016127; omega)
  have w1016132 := Wc (s 1 - q) (s 1) (by ring)
  have w1016133 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l1016135 := L9 (-1) (s 1 - q) (by clear * - hs1016134; omega) (by clear * - m9 hlast hs1016127; omega)
  have l1016136 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1016127; omega) (by clear * - hs1016127; omega)
  have A1016138 := loc2t (s 6 + q)
  have w1016139 := Wc (s 6) (s 6 + q) (by ring)
  have w1016140 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1016141 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016138 (by clear * - hq1 hq2; omega) (by clear * - m6 m7 m8 hs1016134; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w1016140 hR; omega); (next => clear * - j6 g6 w1016140 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w1016139 w1016140 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1016139 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p0 g1 g6 w1016112 l1016115 w1016139 w1016140 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1016126 l1016129 w1016139 hR; omega)
  clear A1016138
  rcases hs1016141 with hs1016141 | hs1016141 | hs1016141
  ·
    have l1016142 := L7 (0) (s 6 + q) (by clear * - hs1016141; omega) (by clear * - hs1016141; omega)
    have l1016143 := L7 (0) (s 6 + q - 1) (by clear * - hs1016141; omega) (by clear * - hs1016141; omega)
    have A1016144 := loc2t (s 1 + q)
    have w1016145 := Wc (s 1) (s 1 + q) (by ring)
    have w1016146 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1016147 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016144 (by clear * - hA m1 m2 m3 m4 m5 m8 hs1016127 hs1016141; omega) (by clear * - m1 m2 m3 m4 m5 hs1016141; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j8 p1 p8 p9 g6 g8 w1016126 l1016129 w1016140 l1016143 w1016146 hR; omega); (next => clear * - j1 j6 g1 g6 w1016140 l1016143 w1016145 w1016146 hR; omega); (next => clear * - hR; omega)
    clear A1016144
    have l1016148 := L7 (0) (s 1 + q) (by clear * - hs1016147; omega) (by clear * - hs1016147; omega)
    have l1016149 := L7 (0) (s 1 + q - 1) (by clear * - hs1016147; omega) (by clear * - hs1016147; omega)
    have A1016150 := loc2t (s 2 + q)
    have w1016151 := Wc (s 2) (s 2 + q) (by ring)
    have w1016152 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1016153 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs1016141 hs1016147; omega
    clear A1016150
    have l1016154 := L7 (0) (s 2 + q) (by clear * - hs1016153; omega) (by clear * - hs1016153; omega)
    have l1016155 := L7 (0) (s 2 + q - 1) (by clear * - hs1016153; omega) (by clear * - hs1016153; omega)
    have e0 : v 0 = -2 := by clear * - j0 j3 j4 j5 j6 k4 p1 p3 p4 p5 p6 g3 g5 g6 w1016112 l1016115 w1016139 l1016142 w1016145 w1016146 l1016148 l1016149 w1016151 l1016154; omega
    have e1 : v 1 = 1 := by clear * - j1 g1 w1016145 w1016146 l1016148 l1016149; omega
    have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1016145 l1016148 w1016151 l1016154; omega
    have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 k4 p1 p3 p4 p5 p6 g3 g5 g6 w1016112 l1016115 w1016139 l1016142 w1016145 w1016146 l1016148 l1016149 w1016151 l1016154; omega
    have e4 : v 4 = -2 := by clear * - j0 j3 j4 j5 j6 k4 p1 p3 p4 p5 p6 g3 g5 g6 w1016112 l1016115 w1016139 l1016142 w1016145 w1016146 l1016148 l1016149 w1016151 l1016154; omega
    have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 k4 p1 p3 p4 p5 p6 g3 g5 g6 w1016112 l1016115 w1016139 l1016142 w1016145 w1016146 l1016148 l1016149 w1016151 l1016154; omega
    have e6 : v 6 = 1 := by clear * - j6 g6 w1016139 w1016140 l1016142 l1016143; omega
    have e7 : v 7 = -1 := by clear * - j7 p7 g7 w1016139 l1016142; omega
    have e8 : v 8 = -1 := by clear * - j8 p1 p8 p9 g8 w1016126 l1016129 w1016146 l1016149; omega
    have e9 : v 9 = 2 := by clear * - j0 j3 j4 j5 j6 j8 j9 k4 p1 p3 p4 p5 p6 p8 p9 p0 g3 g5 g6 g8 w1016112 l1016115 w1016126 l1016129 w1016139 l1016142 w1016145 w1016146 l1016148 l1016149 w1016151 l1016154; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T2
  ·
    have l1016156 := L9 (0) (s 6 + q) (by clear * - hs1016141; omega) (by clear * - m1 hs1016113 hs1016127 hs1016141; omega)
    have l1016157 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1016141; omega) (by clear * - hs1016141; omega)
    exact sub1016158 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016113 hs1016120 hs1016127 hs1016134 hs1016141
  ·
    have l1016228 := L9 (0) (s 6 + q) (by clear * - hs1016141; omega) (by clear * - hs1016141; omega)
    have l1016229 := L9 (0) (s 6 + q - 1) (by clear * - hs1016141; omega) (by clear * - hs1016141; omega)
    have A1016230 := loc2u (s 6 - q)
    have w1016231 := Wc (s 6 - q) (s 6) (by ring)
    have w1016232 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1016233 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016230 (by clear * - m2 m3 m4 m5 hs1016113; omega) (by clear * - hA m6 m7 m8 hs1016113 hs1016141; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 p0 g1 g3 g5 w1016140 l1016229 w1016232 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 p0 g1 g3 g5 w1016140 l1016229 w1016232 hR; omega); (next => clear * - hR; omega)
    clear A1016230
    have l1016234 := L1 (0) (s 6 - q) (by clear * - hs1016233; omega) (by clear * - hs1016233; omega)
    have l1016235 := L1 (0) (s 6 - q - 1) (by clear * - hs1016233; omega) (by clear * - hs1016233; omega)
    have A1016236 := loc2t (s 2 + q)
    have w1016237 := Wc (s 2) (s 2 + q) (by ring)
    have w1016238 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016236 (by clear * - hA hs1016113 hs1016127 hs1016141 hs1016233; omega) (by clear * - m2 m3 m4 m5 hs1016141; omega); clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p0 g3 g5 g6 w1016111 l1016114 w1016139 l1016228 w1016237 hR; omega)

theorem sub1016130 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016113 : s 0 + q = (s 2 + 0 * K))
    (hs1016120 : s 2 - q = (s 0 + 0 * K))
    (hs1016127 : s 9 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016114 := L2 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m2 hs1016113; omega)
  have l1016115 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016118 := Wc (s 2 - q) (s 2) (by ring)
  have w1016119 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1016121 := L0 (0) (s 2 - q) (by clear * - hs1016113; omega) (by clear * - m0 hs1016113; omega)
  have l1016122 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016125 := Wc (s 9) (s 9 + q) (by ring)
  have w1016126 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1016128 := L1 (1) (s 9 + q) (by clear * - hs1016127; omega) (by clear * - m1 hs1016127; omega)
  have l1016129 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1016127; omega) (by clear * - hs1016127; omega)
  have A1016131 := loc2u (s 1 - q)
  have w1016132 := Wc (s 1 - q) (s 1) (by ring)
  have w1016133 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs1016134 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1016127; omega
  clear A1016131
  have l1016135 := L9 (-1) (s 1 - q) (by clear * - hs1016134; omega) (by clear * - m9 hlast hs1016127; omega)
  have l1016136 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1016127; omega) (by clear * - hs1016127; omega)
  exact sub1016137 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016113 hs1016120 hs1016127 hs1016134

theorem sub1016123 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016113 : s 0 + q = (s 2 + 0 * K))
    (hs1016120 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016114 := L2 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m2 hs1016113; omega)
  have l1016115 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016118 := Wc (s 2 - q) (s 2) (by ring)
  have w1016119 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1016121 := L0 (0) (s 2 - q) (by clear * - hs1016113; omega) (by clear * - m0 hs1016113; omega)
  have l1016122 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1016113; omega) (by clear * - hs1016113; omega)
  have A1016124 := loc2t (s 9 + q)
  have w1016125 := Wc (s 9) (s 9 + q) (by ring)
  have w1016126 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1016127 : s 9 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016124 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs1016113; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1016126 hR; omega); (next => clear * - j9 g9 w1016126 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g9 w1016125 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1016124
  rcases hs1016127 with hs1016127 | hs1016127
  ·
    have l1016128 := L1 (1) (s 9 + q) (by clear * - hs1016127; omega) (by clear * - m1 hs1016127; omega)
    have l1016129 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1016127; omega) (by clear * - hs1016127; omega)
    exact sub1016130 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016113 hs1016120 hs1016127
  ·
    have l1016239 := L1 (1) (s 9 + q) (by clear * - hs1016127; omega) (by clear * - hs1016127; omega)
    have l1016240 := L1 (1) (s 9 + q - 1) (by clear * - hs1016127; omega) (by clear * - hs1016127; omega)
    have A1016241 := loc2u (s 6 - q)
    have w1016242 := Wc (s 6 - q) (s 6) (by ring)
    have w1016243 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1016244 : ((s 3 + 0 * K) < s 6 - q ∧ s 6 - q < (s 4 + 0 * K)) := by have hR := rU_22_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016241 (by clear * - m2 m3 m4 m5 hs1016113; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j7 j8 p1 p7 p8 p9 g1 g7 g8 w1016126 l1016240 w1016242 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1016126 l1016240 w1016242 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1016126 l1016240 w1016242 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1016111 l1016114 w1016242 w1016243 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 p3 p4 p5 p6 p7 p8 p9 g3 g5 g6 g7 g8 w1016111 w1016112 l1016114 l1016115 w1016126 l1016240 w1016242 hR; omega); (next => clear * - j0 j4 j5 j7 j8 k4 p4 p5 p6 p7 p8 p9 g5 g7 g8 w1016111 w1016112 l1016114 l1016115 w1016126 l1016240 w1016242 w1016243 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1016242 hR; omega); (next => clear * - j5 p5 p6 g5 w1016243 hR; omega); (next => clear * - j5 p5 p6 g5 w1016243 hR; omega); (next => clear * - j6 p6 g6 w1016242 hR; omega)
    clear A1016241
    have l1016245 := L3 (0) (s 6 - q) (by clear * - hs1016244; omega) (by clear * - hs1016244; omega)
    have l1016246 := L3 (0) (s 6 - q - 1) (by clear * - hs1016244; omega) (by clear * - hs1016244; omega)
    have A1016247 := loc2t (s 2 + q)
    have w1016248 := Wc (s 2) (s 2 + q) (by ring)
    have w1016249 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1016250 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016247 (by clear * - hA m2 m6 m7 m8 hs1016127 hs1016244; omega) (by clear * - m2 hs1016244; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 p3 g3 w1016248 hR; omega); (next => clear * - j7 j8 p2 p7 p8 p9 g7 g8 w1016126 l1016240 w1016242 l1016245 w1016249 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p1 p2 p5 g1 g5 w1016111 l1016114 w1016248 w1016249 hR; omega); (next => clear * - j0 j4 j5 j7 j8 k4 p4 p5 p7 p8 p9 g5 g7 g8 w1016111 w1016112 l1016114 l1016115 w1016126 l1016240 w1016242 l1016245 w1016248 hR; omega)
    clear A1016247
    have l1016251 := L4 (0) (s 2 + q) (by clear * - hs1016250; omega) (by clear * - hs1016250; omega)
    have l1016252 := L4 (0) (s 2 + q - 1) (by clear * - hs1016250; omega) (by clear * - hs1016250; omega)
    have A1016253 := loc2t (s 3 + q)
    have w1016254 := Wc (s 3) (s 3 + q) (by ring)
    have w1016255 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1016256 : s 3 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016253 (by clear * - m2 hs1016250; omega) (by clear * - hs1016244; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w1016242 l1016245 w1016254 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p1 p2 p3 p5 g1 g5 w1016111 l1016114 w1016249 l1016252 w1016255 hR; omega)
    clear A1016253
    have l1016257 := L5 (0) (s 3 + q) (by clear * - hs1016256; omega) (by clear * - hs1016244; omega)
    have l1016258 := L4 (0) (s 3 + q - 1) (by clear * - m2 hs1016250; omega) (by clear * - hs1016256; omega)
    have A1016259 := loc2t (s 6 + q)
    have w1016260 := Wc (s 6) (s 6 + q) (by ring)
    have w1016261 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016259 (by clear * - hA m2 m6 m7 m8 hs1016113 hs1016127 hs1016244; omega) (by clear * - m6 m7 m8 hs1016127; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j5 p1 p2 p5 p6 g1 g5 w1016249 l1016252 w1016261 hR; omega); (next => clear * - j1 j5 p1 p2 p5 p6 g1 g5 w1016249 l1016252 w1016261 hR; omega); (next => clear * - j5 j6 p2 p5 p6 g5 g6 w1016249 l1016252 w1016260 hR; omega))

theorem sub1016116 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016113 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016114 := L2 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m2 hs1016113; omega)
  have l1016115 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1016113; omega) (by clear * - hs1016113; omega)
  have A1016117 := loc2u (s 2 - q)
  have w1016118 := Wc (s 2 - q) (s 2) (by ring)
  have w1016119 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs1016120 : s 2 - q = (s 0 + 0 * K) := by clear * - hs1016113; omega
  clear A1016117
  have l1016121 := L0 (0) (s 2 - q) (by clear * - hs1016113; omega) (by clear * - m0 hs1016113; omega)
  have l1016122 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1016113; omega) (by clear * - hs1016113; omega)
  exact sub1016123 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016113 hs1016120

theorem sub1016360 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016113 : s 0 + q = (s 4 + 0 * K))
    (hs1016268 : s 4 - q = (s 0 + 0 * K))
    (hs1016275 : s 0 - q = (s 7 - 1 * K))
    (hs1016282 : s 7 + q = (s 0 + 1 * K))
    (hs1016289 : s 4 + q = (s 8 + 0 * K))
    (hs1016343 : s 8 - q = (s 4 + 0 * K))
    (hs1016350 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)))
    (hs1016357 : s 6 + q = (s 9 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016262 := L4 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m4 hs1016113; omega)
  have l1016263 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016266 := Wc (s 4 - q) (s 4) (by ring)
  have w1016267 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1016269 := L0 (0) (s 4 - q) (by clear * - hs1016113; omega) (by clear * - m0 hs1016113; omega)
  have l1016270 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016273 := Wc (s 0 - q) (s 0) (by ring)
  have w1016274 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1016276 := L7 (-1) (s 0 - q) (by clear * - hs1016275; omega) (by clear * - m7 hs1016275; omega)
  have l1016277 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1016275; omega) (by clear * - hs1016275; omega)
  have w1016280 := Wc (s 7) (s 7 + q) (by ring)
  have w1016281 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l1016283 := L0 (1) (s 7 + q) (by clear * - hs1016275; omega) (by clear * - m0 hs1016275; omega)
  have l1016284 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs1016275; omega) (by clear * - hs1016275; omega)
  have w1016287 := Wc (s 4) (s 4 + q) (by ring)
  have w1016288 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1016337 := L8 (0) (s 4 + q) (by clear * - hs1016289; omega) (by clear * - m8 hs1016289; omega)
  have l1016338 := L7 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs1016113 hs1016275; omega) (by clear * - hs1016289; omega)
  have w1016341 := Wc (s 8 - q) (s 8) (by ring)
  have w1016342 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1016344 := L4 (0) (s 8 - q) (by clear * - hs1016289; omega) (by clear * - m4 hs1016289; omega)
  have l1016345 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1016289; omega) (by clear * - hs1016289; omega)
  have w1016348 := Wc (s 5) (s 5 + q) (by ring)
  have w1016349 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1016351 := L8 (0) (s 5 + q) (by clear * - hs1016350; omega) (by clear * - hs1016350; omega)
  have l1016352 := L8 (0) (s 5 + q - 1) (by clear * - hs1016350; omega) (by clear * - hs1016350; omega)
  have w1016355 := Wc (s 6) (s 6 + q) (by ring)
  have w1016356 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1016358 := L9 (0) (s 6 + q) (by clear * - hs1016357; omega) (by clear * - m6 hs1016282; omega)
  have l1016359 := L8 (0) (s 6 + q - 1) (by clear * - m5 hs1016350; omega) (by clear * - hs1016357; omega)
  have A1016361 := loc2u (s 9 - q)
  have w1016362 := Wc (s 9 - q) (s 9) (by ring)
  have w1016363 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have hs1016364 : s 9 - q = (s 6 + 0 * K) := by clear * - hs1016357; omega
  clear A1016361
  have l1016365 := L6 (0) (s 9 - q) (by clear * - hs1016357; omega) (by clear * - m9 hlast hs1016275; omega)
  have l1016366 := L5 (0) (s 9 - q - 1) (by clear * - hs1016350; omega) (by clear * - hs1016357; omega)
  have A1016367 := loc2t (s 9 + q)
  have w1016368 := Wc (s 9) (s 9 + q) (by ring)
  have w1016369 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1016370 : s 9 + q = (s 1 + 1 * K) ∨ s 9 + q = (s 3 + 1 * K) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016367 (by clear * - hA m0 m1 m2 m3 m4 hs1016113 hs1016350; omega) (by clear * - m9 hlast hs1016113; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 p0 g1 g3 g5 g6 w1016274 l1016277 w1016368 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p8 p9 g1 g8 w1016273 l1016276 w1016369 hR; omega); (next => clear * - j2 j5 j6 p2 p5 p6 p9 p0 g2 g5 g6 w1016274 l1016277 w1016287 l1016337 w1016368 w1016369 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p0 g3 g5 g6 w1016273 w1016274 l1016276 l1016277 w1016288 l1016338 w1016368 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p8 p9 g1 g3 g8 w1016112 l1016263 w1016273 l1016276 w1016369 hR; omega)
  clear A1016367
  rcases hs1016370 with hs1016370 | hs1016370
  ·
    have l1016371 := L1 (1) (s 9 + q) (by clear * - hs1016370; omega) (by clear * - m1 hs1016370; omega)
    have l1016372 := L0 (1) (s 9 + q - 1) (by clear * - m7 hs1016282 hs1016350; omega) (by clear * - hs1016370; omega)
    have A1016373 := loc2t (s 1 + q)
    have w1016374 := Wc (s 1) (s 1 + q) (by ring)
    have w1016375 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1016376 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hA m1 m2 m3 hs1016113 hs1016282 hs1016289 hs1016350 hs1016370; omega
    clear A1016373
    have l1016377 := L7 (0) (s 1 + q) (by clear * - hs1016376; omega) (by clear * - hs1016376; omega)
    have l1016378 := L7 (0) (s 1 + q - 1) (by clear * - hs1016376; omega) (by clear * - hs1016376; omega)
    have A1016379 := loc2t (s 2 + q)
    have w1016380 := Wc (s 2) (s 2 + q) (by ring)
    have w1016381 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1016382 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 hs1016289 hs1016376; omega
    clear A1016379
    have l1016383 := L7 (0) (s 2 + q) (by clear * - hs1016382; omega) (by clear * - hs1016382; omega)
    have l1016384 := L7 (0) (s 2 + q - 1) (by clear * - hs1016382; omega) (by clear * - hs1016382; omega)
    have A1016385 := loc2t (s 3 + q)
    have w1016386 := Wc (s 3) (s 3 + q) (by ring)
    have w1016387 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1016388 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 hs1016289 hs1016376; omega
    clear A1016385
    have l1016389 := L7 (0) (s 3 + q) (by clear * - hs1016388; omega) (by clear * - hs1016388; omega)
    have l1016390 := L7 (0) (s 3 + q - 1) (by clear * - hs1016388; omega) (by clear * - hs1016388; omega)
    have A1016391 := loc2t (s 8 + q)
    have w1016392 := Wc (s 8) (s 8 + q) (by ring)
    have w1016393 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1016394 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by clear * - m7 hs1016282 hs1016350 hs1016370; omega
    clear A1016391
    have l1016395 := L0 (1) (s 8 + q) (by clear * - hs1016394; omega) (by clear * - hs1016394; omega)
    have l1016396 := L0 (1) (s 8 + q - 1) (by clear * - hs1016394; omega) (by clear * - hs1016394; omega)
    have A1016397 := loc2u (s 1 - q)
    have w1016398 := Wc (s 1 - q) (s 1) (by ring)
    have w1016399 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1016400 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1016370; omega
    clear A1016397
    have l1016401 := L9 (-1) (s 1 - q) (by clear * - hs1016370; omega) (by clear * - m9 hlast hs1016400; omega)
    have l1016402 := L8 (-1) (s 1 - q - 1) (by clear * - hs1016394; omega) (by clear * - hs1016400; omega)
    have A1016403 := loc2u (s 2 - q)
    have w1016404 := Wc (s 2 - q) (s 2) (by ring)
    have w1016405 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    exfalso; (have hR := rU_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016403 (by clear * - m1 hs1016370; omega) (by clear * - m2 m3 hs1016113; omega); clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p0 g3 g5 g6 w1016273 w1016274 l1016276 l1016277 w1016288 l1016338 w1016404 hR; omega)
  ·
    have l1016406 := L3 (1) (s 9 + q) (by clear * - hs1016370; omega) (by clear * - m9 hlast hs1016113; omega)
    have l1016407 := L2 (1) (s 9 + q - 1) (by clear * - m2 hs1016370; omega) (by clear * - hs1016370; omega)
    have A1016408 := loc2t (s 3 + q)
    have w1016409 := Wc (s 3) (s 3 + q) (by ring)
    have w1016410 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1016411 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hA m3 hs1016113 hs1016275 hs1016289 hs1016350 hs1016370; omega
    clear A1016408
    have l1016412 := L7 (0) (s 3 + q) (by clear * - hs1016411; omega) (by clear * - hs1016411; omega)
    have l1016413 := L7 (0) (s 3 + q - 1) (by clear * - hs1016411; omega) (by clear * - hs1016411; omega)
    have A1016414 := loc2u (s 1 - q)
    have w1016415 := Wc (s 1 - q) (s 1) (by ring)
    have w1016416 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1016417 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by have hR := rU_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016414 (by clear * - m0 hs1016282; omega) (by clear * - m1 m2 hs1016370; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w1016273 l1016276 w1016415 hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w1016273 l1016276 w1016415 hR; omega)
    clear A1016414
    have l1016418 := L7 (-1) (s 1 - q) (by clear * - hs1016417; omega) (by clear * - hs1016417; omega)
    have l1016419 := L7 (-1) (s 1 - q - 1) (by clear * - hs1016417; omega) (by clear * - hs1016417; omega)
    have A1016420 := loc2u (s 3 - q)
    have w1016421 := Wc (s 3 - q) (s 3) (by ring)
    have w1016422 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1016423 : s 3 - q = (s 9 - 1 * K) := by clear * - hs1016370; omega
    clear A1016420
    have l1016424 := L9 (-1) (s 3 - q) (by clear * - hs1016370; omega) (by clear * - m9 hlast hs1016423; omega)
    have l1016425 := L8 (-1) (s 3 - q - 1) (by clear * - hs1016350 hs1016370; omega) (by clear * - hs1016370; omega)
    have A1016426 := loc2u (s 6 - q)
    have w1016427 := Wc (s 6 - q) (s 6) (by ring)
    have w1016428 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1016429 : s 6 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by have hR := rU_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016426 (by clear * - m4 m5 hs1016113; omega) (by clear * - m6 hs1016411; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j4 j5 k4 p1 p4 p5 p6 g1 g3 g5 w1016274 l1016277 w1016410 l1016413 w1016415 l1016418 w1016427 w1016428 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j5 j6 p2 p5 p6 g2 g5 g6 w1016111 l1016262 w1016273 l1016276 w1016415 l1016418 w1016427 hR; omega); (next => clear * - j0 j2 j3 j4 j5 k4 p2 p3 p4 p5 p6 g2 g3 g5 w1016273 w1016274 l1016276 l1016277 w1016415 l1016418 w1016427 w1016428 hR; omega)
    clear A1016426
    rcases hs1016429 with hs1016429 | hs1016429
    ·
      have l1016430 := L1 (0) (s 6 - q) (by clear * - hs1016429; omega) (by clear * - m1 hs1016429; omega)
      have l1016431 := L0 (0) (s 6 - q - 1) (by clear * - m4 m5 hs1016113; omega) (by clear * - hs1016429; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j3 j4 j5 k4 p1 p4 p5 p6 g1 g3 g5 w1016112 l1016263 w1016273 l1016276 w1016288 l1016338 w1016410 l1016413 w1016415 l1016418 w1016428 l1016431; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1016273 l1016276 w1016415 l1016418; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1016410 l1016413 w1016415 l1016418; omega
      have e3 : v 3 = 1 := by clear * - j3 p4 g3 w1016288 l1016338 w1016410 l1016413; omega
      have e4 : v 4 = -2 := by clear * - j1 j3 j4 j5 p1 p4 p5 p6 g1 g3 g5 w1016111 l1016262 w1016273 l1016276 w1016288 l1016338 w1016410 l1016413 w1016415 l1016418 w1016428 l1016431; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1016111 l1016262 w1016428 l1016431; omega
      have e6 : v 6 = 1 := by clear * - j5 j6 p5 p6 g5 g6 w1016111 l1016262 w1016273 l1016276 w1016415 l1016418 w1016427 l1016430; omega
      have e7 : v 7 = -1 := by clear * - j7 p7 g7 w1016415 l1016418 w1016427 l1016430; omega
      have e8 : v 8 = -1 := by clear * - j5 j8 p5 p8 g5 g8 w1016111 l1016262 w1016273 l1016276 w1016348 l1016351; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j3 j4 j5 j9 k4 p1 p4 p5 p6 p9 p0 g1 g3 g5 w1016112 l1016263 w1016273 l1016276 w1016287 w1016288 l1016337 l1016338 w1016348 l1016351 w1016410 l1016413 w1016415 l1016418 w1016428 l1016431; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T2
    ·
      have l1016432 := L1 (0) (s 6 - q) (by clear * - hs1016429; omega) (by clear * - hs1016429; omega)
      have l1016433 := L1 (0) (s 6 - q - 1) (by clear * - hs1016429; omega) (by clear * - hs1016429; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j3 j4 j5 j6 k4 p1 p4 p5 p6 g1 g3 g5 g6 w1016112 l1016263 w1016273 w1016274 l1016276 l1016277 w1016288 l1016338 w1016410 l1016413 w1016415 l1016418; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1016273 l1016276 w1016415 l1016418; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1016410 l1016413 w1016415 l1016418; omega
      have e3 : v 3 = 1 := by clear * - j3 p4 g3 w1016288 l1016338 w1016410 l1016413; omega
      have e4 : v 4 = -2 := by clear * - j3 j4 j5 j6 p4 p5 p6 g3 g5 g6 w1016111 l1016262 w1016273 l1016276 w1016288 l1016338 w1016410 l1016413 w1016415 l1016418 w1016427 l1016432; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1016287 l1016337 w1016348 l1016351; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w1016427 w1016428 l1016432 l1016433; omega
      have e7 : v 7 = -1 := by clear * - j7 p7 g7 w1016415 l1016418 w1016427 l1016432; omega
      have e8 : v 8 = -1 := by clear * - j5 j8 p5 p8 g5 g8 w1016111 l1016262 w1016273 l1016276 w1016348 l1016351; omega
      have e9 : v 9 = 2 := by clear * - j0 j3 j4 j5 j6 j9 k4 p4 p5 p6 p9 p0 g3 g5 g6 w1016273 w1016274 l1016276 l1016277 w1016287 l1016337 w1016348 l1016351 w1016410 l1016413 w1016415 l1016418 w1016427 l1016432; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T2

theorem sub1016353 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016113 : s 0 + q = (s 4 + 0 * K))
    (hs1016268 : s 4 - q = (s 0 + 0 * K))
    (hs1016275 : s 0 - q = (s 7 - 1 * K))
    (hs1016282 : s 7 + q = (s 0 + 1 * K))
    (hs1016289 : s 4 + q = (s 8 + 0 * K))
    (hs1016343 : s 8 - q = (s 4 + 0 * K))
    (hs1016350 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016262 := L4 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m4 hs1016113; omega)
  have l1016263 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016266 := Wc (s 4 - q) (s 4) (by ring)
  have w1016267 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1016269 := L0 (0) (s 4 - q) (by clear * - hs1016113; omega) (by clear * - m0 hs1016113; omega)
  have l1016270 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016273 := Wc (s 0 - q) (s 0) (by ring)
  have w1016274 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1016276 := L7 (-1) (s 0 - q) (by clear * - hs1016275; omega) (by clear * - m7 hs1016275; omega)
  have l1016277 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1016275; omega) (by clear * - hs1016275; omega)
  have w1016280 := Wc (s 7) (s 7 + q) (by ring)
  have w1016281 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l1016283 := L0 (1) (s 7 + q) (by clear * - hs1016275; omega) (by clear * - m0 hs1016275; omega)
  have l1016284 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs1016275; omega) (by clear * - hs1016275; omega)
  have w1016287 := Wc (s 4) (s 4 + q) (by ring)
  have w1016288 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1016337 := L8 (0) (s 4 + q) (by clear * - hs1016289; omega) (by clear * - m8 hs1016289; omega)
  have l1016338 := L7 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs1016113 hs1016275; omega) (by clear * - hs1016289; omega)
  have w1016341 := Wc (s 8 - q) (s 8) (by ring)
  have w1016342 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1016344 := L4 (0) (s 8 - q) (by clear * - hs1016289; omega) (by clear * - m4 hs1016289; omega)
  have l1016345 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1016289; omega) (by clear * - hs1016289; omega)
  have w1016348 := Wc (s 5) (s 5 + q) (by ring)
  have w1016349 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1016351 := L8 (0) (s 5 + q) (by clear * - hs1016350; omega) (by clear * - hs1016350; omega)
  have l1016352 := L8 (0) (s 5 + q - 1) (by clear * - hs1016350; omega) (by clear * - hs1016350; omega)
  have A1016354 := loc2t (s 6 + q)
  have w1016355 := Wc (s 6) (s 6 + q) (by ring)
  have w1016356 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1016357 : s 6 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016354 (by clear * - m5 hs1016350; omega) (by clear * - m6 hs1016275; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w1016287 l1016337 w1016355 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j8 k2 k4 p1 p2 p3 p4 p5 p6 p8 p0 g1 g3 g5 g8 w1016273 l1016276 w1016348 l1016351 w1016356 hR; omega)
  clear A1016354
  have l1016358 := L9 (0) (s 6 + q) (by clear * - hs1016357; omega) (by clear * - m6 hs1016282; omega)
  have l1016359 := L8 (0) (s 6 + q - 1) (by clear * - m5 hs1016350; omega) (by clear * - hs1016357; omega)
  exact sub1016360 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016113 hs1016268 hs1016275 hs1016282 hs1016289 hs1016343 hs1016350 hs1016357

theorem sub1016346 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016113 : s 0 + q = (s 4 + 0 * K))
    (hs1016268 : s 4 - q = (s 0 + 0 * K))
    (hs1016275 : s 0 - q = (s 7 - 1 * K))
    (hs1016282 : s 7 + q = (s 0 + 1 * K))
    (hs1016289 : s 4 + q = (s 8 + 0 * K))
    (hs1016343 : s 8 - q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016262 := L4 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m4 hs1016113; omega)
  have l1016263 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016266 := Wc (s 4 - q) (s 4) (by ring)
  have w1016267 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1016269 := L0 (0) (s 4 - q) (by clear * - hs1016113; omega) (by clear * - m0 hs1016113; omega)
  have l1016270 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016273 := Wc (s 0 - q) (s 0) (by ring)
  have w1016274 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1016276 := L7 (-1) (s 0 - q) (by clear * - hs1016275; omega) (by clear * - m7 hs1016275; omega)
  have l1016277 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1016275; omega) (by clear * - hs1016275; omega)
  have w1016280 := Wc (s 7) (s 7 + q) (by ring)
  have w1016281 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l1016283 := L0 (1) (s 7 + q) (by clear * - hs1016275; omega) (by clear * - m0 hs1016275; omega)
  have l1016284 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs1016275; omega) (by clear * - hs1016275; omega)
  have w1016287 := Wc (s 4) (s 4 + q) (by ring)
  have w1016288 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1016337 := L8 (0) (s 4 + q) (by clear * - hs1016289; omega) (by clear * - m8 hs1016289; omega)
  have l1016338 := L7 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs1016113 hs1016275; omega) (by clear * - hs1016289; omega)
  have w1016341 := Wc (s 8 - q) (s 8) (by ring)
  have w1016342 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1016344 := L4 (0) (s 8 - q) (by clear * - hs1016289; omega) (by clear * - m4 hs1016289; omega)
  have l1016345 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1016289; omega) (by clear * - hs1016289; omega)
  have A1016347 := loc2t (s 5 + q)
  have w1016348 := Wc (s 5) (s 5 + q) (by ring)
  have w1016349 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs1016350 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016347 (by clear * - m4 hs1016289; omega) (by clear * - m5 m6 hs1016275; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p6 p0 g5 g6 w1016274 l1016277 w1016349 hR; omega)
  clear A1016347
  rcases hs1016350 with hs1016350 | hs1016350
  ·
    have l1016351 := L8 (0) (s 5 + q) (by clear * - hs1016350; omega) (by clear * - hs1016350; omega)
    have l1016352 := L8 (0) (s 5 + q - 1) (by clear * - hs1016350; omega) (by clear * - hs1016350; omega)
    exact sub1016353 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016113 hs1016268 hs1016275 hs1016282 hs1016289 hs1016343 hs1016350
  ·
    have l1016434 := L9 (0) (s 5 + q) (by clear * - hs1016350; omega) (by clear * - m5 m6 hs1016275; omega)
    have l1016435 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs1016289; omega) (by clear * - hs1016350; omega)
    have A1016436 := loc2t (s 6 + q)
    have w1016437 := Wc (s 6) (s 6 + q) (by ring)
    have w1016438 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1016439 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - m5 m6 hs1016275 hs1016350; omega
    clear A1016436
    have l1016440 := L9 (0) (s 6 + q) (by clear * - hs1016439; omega) (by clear * - hs1016439; omega)
    have l1016441 := L9 (0) (s 6 + q - 1) (by clear * - hs1016439; omega) (by clear * - hs1016439; omega)
    have A1016442 := loc2u (s 6 - q)
    have w1016443 := Wc (s 6 - q) (s 6) (by ring)
    have w1016444 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1016445 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016442 (by clear * - m4 m5 hs1016113; omega) (by clear * - hA m0 m1 m2 m3 m6 hs1016113 hs1016275; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1016274 l1016277 w1016443 w1016444 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 p0 g1 g3 g5 w1016348 l1016434 w1016444 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j6 p3 p6 p0 g3 g6 w1016112 l1016263 w1016348 l1016434 w1016443 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w1016273 w1016274 l1016276 l1016277 w1016288 l1016338 w1016443 w1016444 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 p0 g3 g5 w1016273 l1016276 w1016288 l1016338 w1016348 l1016434 w1016444 hR; omega); (next => clear * - j0 j4 j5 j6 k4 p4 p5 p6 p0 g5 g6 w1016273 l1016276 w1016288 l1016338 w1016348 l1016434 w1016443 hR; omega)
    clear A1016442
    have l1016446 := L1 (0) (s 6 - q) (by clear * - hs1016445; omega) (by clear * - hs1016445; omega)
    have l1016447 := L1 (0) (s 6 - q - 1) (by clear * - hs1016445; omega) (by clear * - hs1016445; omega)
    have A1016448 := loc2t (s 1 + q)
    have w1016449 := Wc (s 1) (s 1 + q) (by ring)
    have w1016450 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1016451 : s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016448 (by clear * - m0 hs1016113; omega) (by clear * - hs1016445; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w1016443 l1016446 w1016449 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w1016348 l1016434 w1016450 hR; omega)
    clear A1016448
    have l1016452 := L5 (0) (s 1 + q) (by clear * - hs1016451; omega) (by clear * - hs1016445; omega)
    have l1016453 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs1016113; omega) (by clear * - hs1016451; omega)
    have A1016454 := loc2t (s 2 + q)
    have w1016455 := Wc (s 2) (s 2 + q) (by ring)
    have w1016456 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1016457 : s 2 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016454 (by clear * - hs1016445; omega) (by clear * - m2 m3 hs1016289; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j6 p2 g2 g6 w1016444 l1016447 w1016455 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 k2 k4 p2 p3 p4 p5 p6 p0 g3 g5 g6 w1016273 l1016276 w1016348 l1016434 w1016443 l1016446 w1016456 hR; omega)
    clear A1016454
    have l1016458 := L7 (0) (s 2 + q) (by clear * - hs1016457; omega) (by clear * - m2 m3 hs1016289; omega)
    have l1016459 := L6 (0) (s 2 + q - 1) (by clear * - hs1016445; omega) (by clear * - hs1016457; omega)
    have A1016460 := loc2t (s 3 + q)
    have w1016461 := Wc (s 3) (s 3 + q) (by ring)
    have w1016462 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1016463 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m2 m3 hs1016289 hs1016457; omega
    clear A1016460
    have l1016464 := L7 (0) (s 3 + q) (by clear * - hs1016463; omega) (by clear * - hs1016463; omega)
    have l1016465 := L7 (0) (s 3 + q - 1) (by clear * - hs1016463; omega) (by clear * - hs1016463; omega)
    have A1016466 := loc2t (s 8 + q)
    have w1016467 := Wc (s 8) (s 8 + q) (by ring)
    have w1016468 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1016469 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by have hR := rT_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016466 (by clear * - hA m6 hs1016113 hs1016282 hs1016289 hs1016445; omega) (by clear * - m8 hs1016113 hs1016439; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w1016287 l1016337 w1016443 l1016446 w1016467 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 k2 k4 p2 p3 p4 p5 p6 p8 p0 g3 g5 g6 w1016273 l1016276 w1016348 l1016434 w1016443 l1016446 w1016468 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j5 j6 j8 k2 p2 p3 p5 p6 p8 g3 g5 g6 g8 w1016112 l1016263 w1016273 l1016276 w1016287 l1016337 w1016443 l1016446 w1016467 hR; omega); (next => clear * - j0 j2 j3 j5 j6 j8 k2 p2 p3 p5 p6 p8 g3 g5 g6 g8 w1016112 l1016263 w1016273 l1016276 w1016287 l1016337 w1016443 l1016446 w1016467 hR; omega)
    clear A1016466
    have l1016470 := L2 (1) (s 8 + q) (by clear * - hs1016469; omega) (by clear * - hs1016469; omega)
    have l1016471 := L2 (1) (s 8 + q - 1) (by clear * - hs1016469; omega) (by clear * - hs1016469; omega)
    have A1016472 := loc2t (s 9 + q)
    have w1016473 := Wc (s 9) (s 9 + q) (by ring)
    have w1016474 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1016475 : s 9 + q = (s 3 + 1 * K) := by have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016472 (by clear * - m8 hs1016469; omega) (by clear * - hs1016113 hs1016439; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p0 g3 g5 g6 w1016273 w1016274 l1016276 l1016277 w1016288 l1016338 w1016473 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p3 p8 p9 g3 g8 w1016455 l1016458 w1016474 hR; omega)
    clear A1016472
    have l1016476 := L3 (1) (s 9 + q) (by clear * - hs1016475; omega) (by clear * - hs1016113 hs1016439; omega)
    have l1016477 := L2 (1) (s 9 + q - 1) (by clear * - m2 hs1016475; omega) (by clear * - hs1016475; omega)
    have A1016478 := loc2u (s 1 - q)
    have w1016479 := Wc (s 1 - q) (s 1) (by ring)
    have w1016480 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (have hR := rU_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016478 (by clear * - m0 hs1016275; omega) (by clear * - hs1016445 hs1016469; omega); clear * - j0 j2 j3 j4 j5 j6 k2 k4 p2 p3 p4 p5 p6 p0 g3 g5 g6 w1016273 l1016276 w1016348 l1016434 w1016443 l1016446 w1016479 hR; omega)

theorem sub1016339 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016113 : s 0 + q = (s 4 + 0 * K))
    (hs1016268 : s 4 - q = (s 0 + 0 * K))
    (hs1016275 : s 0 - q = (s 7 - 1 * K))
    (hs1016282 : s 7 + q = (s 0 + 1 * K))
    (hs1016289 : s 4 + q = (s 8 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016262 := L4 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m4 hs1016113; omega)
  have l1016263 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016266 := Wc (s 4 - q) (s 4) (by ring)
  have w1016267 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1016269 := L0 (0) (s 4 - q) (by clear * - hs1016113; omega) (by clear * - m0 hs1016113; omega)
  have l1016270 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016273 := Wc (s 0 - q) (s 0) (by ring)
  have w1016274 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1016276 := L7 (-1) (s 0 - q) (by clear * - hs1016275; omega) (by clear * - m7 hs1016275; omega)
  have l1016277 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1016275; omega) (by clear * - hs1016275; omega)
  have w1016280 := Wc (s 7) (s 7 + q) (by ring)
  have w1016281 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l1016283 := L0 (1) (s 7 + q) (by clear * - hs1016275; omega) (by clear * - m0 hs1016275; omega)
  have l1016284 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs1016275; omega) (by clear * - hs1016275; omega)
  have w1016287 := Wc (s 4) (s 4 + q) (by ring)
  have w1016288 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1016337 := L8 (0) (s 4 + q) (by clear * - hs1016289; omega) (by clear * - m8 hs1016289; omega)
  have l1016338 := L7 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs1016113 hs1016275; omega) (by clear * - hs1016289; omega)
  have A1016340 := loc2u (s 8 - q)
  have w1016341 := Wc (s 8 - q) (s 8) (by ring)
  have w1016342 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have hs1016343 : s 8 - q = (s 4 + 0 * K) := by clear * - hs1016289; omega
  clear A1016340
  have l1016344 := L4 (0) (s 8 - q) (by clear * - hs1016289; omega) (by clear * - m4 hs1016289; omega)
  have l1016345 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1016289; omega) (by clear * - hs1016289; omega)
  exact sub1016346 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016113 hs1016268 hs1016275 hs1016282 hs1016289 hs1016343

theorem sub1016285 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016113 : s 0 + q = (s 4 + 0 * K))
    (hs1016268 : s 4 - q = (s 0 + 0 * K))
    (hs1016275 : s 0 - q = (s 7 - 1 * K))
    (hs1016282 : s 7 + q = (s 0 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016262 := L4 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m4 hs1016113; omega)
  have l1016263 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016266 := Wc (s 4 - q) (s 4) (by ring)
  have w1016267 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1016269 := L0 (0) (s 4 - q) (by clear * - hs1016113; omega) (by clear * - m0 hs1016113; omega)
  have l1016270 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016273 := Wc (s 0 - q) (s 0) (by ring)
  have w1016274 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1016276 := L7 (-1) (s 0 - q) (by clear * - hs1016275; omega) (by clear * - m7 hs1016275; omega)
  have l1016277 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1016275; omega) (by clear * - hs1016275; omega)
  have w1016280 := Wc (s 7) (s 7 + q) (by ring)
  have w1016281 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l1016283 := L0 (1) (s 7 + q) (by clear * - hs1016275; omega) (by clear * - m0 hs1016275; omega)
  have l1016284 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs1016275; omega) (by clear * - hs1016275; omega)
  have A1016286 := loc2t (s 4 + q)
  have w1016287 := Wc (s 4) (s 4 + q) (by ring)
  have w1016288 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs1016289 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016286 (by clear * - hA m0 m1 m2 m3 hs1016113 hs1016275; omega) (by clear * - m4 m5 m6 hs1016275; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p4 p8 g1 g3 g8 w1016112 l1016263 w1016273 l1016276 w1016288 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w1016274 l1016277 w1016287 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w1016274 l1016277 w1016287 hR; omega)
  clear A1016286
  rcases hs1016289 with hs1016289 | hs1016289
  ·
    have l1016290 := L7 (0) (s 4 + q) (by clear * - hs1016289; omega) (by clear * - hs1016289; omega)
    have l1016291 := L7 (0) (s 4 + q - 1) (by clear * - hs1016289; omega) (by clear * - hs1016289; omega)
    have A1016292 := loc2t (s 6 + q)
    have w1016293 := Wc (s 6) (s 6 + q) (by ring)
    have w1016294 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1016295 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016292 (by clear * - m4 m5 hs1016289; omega) (by clear * - m6 hs1016275; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w1016287 l1016290 w1016293 hR; omega); (next => clear * - j5 j6 j8 p5 p6 p8 g5 g6 g8 w1016287 l1016290 w1016293 hR; omega); (next => clear * - j5 j6 j8 p5 p6 p8 g5 g6 g8 w1016287 l1016290 w1016293 hR; omega); (next => clear * - j5 j8 p5 p6 p8 g5 g8 w1016287 l1016290 w1016294 hR; omega); (next => clear * - hR; omega)
    clear A1016292
    have l1016296 := L9 (0) (s 6 + q) (by clear * - hs1016295; omega) (by clear * - hs1016295; omega)
    have l1016297 := L9 (0) (s 6 + q - 1) (by clear * - hs1016295; omega) (by clear * - hs1016295; omega)
    have A1016298 := loc2u (s 6 - q)
    have w1016299 := Wc (s 6 - q) (s 6) (by ring)
    have w1016300 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1016301 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016298 (by clear * - m8 hs1016113 hs1016289 hs1016295; omega) (by clear * - m6 hs1016289; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1016112 l1016263 w1016287 w1016288 l1016290 l1016291 w1016300 hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1016112 l1016263 w1016287 w1016288 l1016290 l1016291 w1016300 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j6 p3 p0 g3 g6 w1016112 l1016263 w1016294 l1016297 w1016299 hR; omega); (next => clear * - j3 j5 p3 p4 p5 p6 g3 g5 w1016287 w1016288 l1016290 l1016291 w1016300 hR; omega); (next => clear * - j3 j5 p3 p4 p5 p6 g3 g5 w1016287 w1016288 l1016290 l1016291 w1016300 hR; omega); (next => clear * - j5 j6 p4 p5 p6 g5 g6 w1016287 w1016288 l1016290 l1016291 w1016299 hR; omega)
    clear A1016298
    have l1016302 := L1 (0) (s 6 - q) (by clear * - hs1016301; omega) (by clear * - hs1016301; omega)
    have l1016303 := L1 (0) (s 6 - q - 1) (by clear * - hs1016301; omega) (by clear * - hs1016301; omega)
    have A1016304 := loc2t (s 1 + q)
    have w1016305 := Wc (s 1) (s 1 + q) (by ring)
    have w1016306 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1016307 : s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016304 (by clear * - m0 hs1016113; omega) (by clear * - hs1016301; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w1016299 l1016302 w1016305 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 w1016112 l1016263 w1016287 w1016288 l1016290 l1016291 w1016306 hR; omega)
    clear A1016304
    have l1016308 := L5 (0) (s 1 + q) (by clear * - hs1016307; omega) (by clear * - hs1016301; omega)
    have l1016309 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs1016113; omega) (by clear * - hs1016307; omega)
    have A1016310 := loc2t (s 2 + q)
    have w1016311 := Wc (s 2) (s 2 + q) (by ring)
    have w1016312 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1016313 : s 2 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016310 (by clear * - hs1016301; omega) (by clear * - m2 m3 hs1016289; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j6 p2 g2 g6 w1016300 l1016303 w1016311 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p2 p5 p6 g5 g6 w1016287 l1016290 w1016299 l1016302 w1016312 hR; omega)
    clear A1016310
    have l1016314 := L7 (0) (s 2 + q) (by clear * - hs1016313; omega) (by clear * - m2 m3 hs1016289; omega)
    have l1016315 := L6 (0) (s 2 + q - 1) (by clear * - hs1016301; omega) (by clear * - hs1016313; omega)
    have A1016316 := loc2t (s 3 + q)
    have w1016317 := Wc (s 3) (s 3 + q) (by ring)
    have w1016318 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1016319 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m2 m3 hs1016289 hs1016313; omega
    clear A1016316
    have l1016320 := L7 (0) (s 3 + q) (by clear * - hs1016319; omega) (by clear * - hs1016319; omega)
    have l1016321 := L7 (0) (s 3 + q - 1) (by clear * - hs1016319; omega) (by clear * - hs1016319; omega)
    have A1016322 := loc2t (s 8 + q)
    have w1016323 := Wc (s 8) (s 8 + q) (by ring)
    have w1016324 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1016325 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by have hR := rT_25_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016322 (by clear * - hA hs1016113 hs1016275 hs1016289 hs1016313; omega) (by clear * - m8 hs1016113 hs1016295; omega); rcases hR with hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 p8 g5 g6 w1016287 l1016290 w1016299 l1016302 w1016324 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j5 j6 j8 k2 p2 p3 p5 p6 p8 g3 g5 g6 g8 w1016111 w1016112 l1016262 l1016263 w1016287 l1016290 w1016299 l1016302 w1016323 hR; omega); (next => clear * - j0 j2 j3 j5 j6 j8 k2 p2 p3 p5 p6 p8 g3 g5 g6 g8 w1016111 w1016112 l1016262 l1016263 w1016287 l1016290 w1016299 l1016302 w1016323 hR; omega)
    clear A1016322
    have l1016326 := L2 (1) (s 8 + q) (by clear * - hs1016325; omega) (by clear * - hs1016325; omega)
    have l1016327 := L2 (1) (s 8 + q - 1) (by clear * - hs1016325; omega) (by clear * - hs1016325; omega)
    have A1016328 := loc2t (s 9 + q)
    have w1016329 := Wc (s 9) (s 9 + q) (by ring)
    have w1016330 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1016331 : s 9 + q = (s 3 + 1 * K) := by have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016328 (by clear * - m8 hs1016325; omega) (by clear * - hs1016113 hs1016295; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j5 j6 p3 p4 p5 p6 p0 g3 g5 g6 w1016274 l1016277 w1016287 w1016288 l1016290 l1016291 w1016329 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p3 p8 p9 g3 g8 w1016311 l1016314 w1016330 hR; omega)
    clear A1016328
    have l1016332 := L3 (1) (s 9 + q) (by clear * - hs1016331; omega) (by clear * - hs1016113 hs1016295; omega)
    have l1016333 := L2 (1) (s 9 + q - 1) (by clear * - m8 hs1016325; omega) (by clear * - hs1016331; omega)
    have A1016334 := loc2u (s 1 - q)
    have w1016335 := Wc (s 1 - q) (s 1) (by ring)
    have w1016336 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (have hR := rU_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016334 (by clear * - m0 hs1016275; omega) (by clear * - hs1016301 hs1016325; omega); clear * - j5 j6 p5 p6 g5 g6 w1016287 l1016290 w1016299 l1016302 w1016335 hR; omega)
  ·
    have l1016337 := L8 (0) (s 4 + q) (by clear * - hs1016289; omega) (by clear * - m8 hs1016289; omega)
    have l1016338 := L7 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs1016113 hs1016275; omega) (by clear * - hs1016289; omega)
    exact sub1016339 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016113 hs1016268 hs1016275 hs1016282 hs1016289

theorem sub1016278 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016113 : s 0 + q = (s 4 + 0 * K))
    (hs1016268 : s 4 - q = (s 0 + 0 * K))
    (hs1016275 : s 0 - q = (s 7 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016262 := L4 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m4 hs1016113; omega)
  have l1016263 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016266 := Wc (s 4 - q) (s 4) (by ring)
  have w1016267 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1016269 := L0 (0) (s 4 - q) (by clear * - hs1016113; omega) (by clear * - m0 hs1016113; omega)
  have l1016270 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016273 := Wc (s 0 - q) (s 0) (by ring)
  have w1016274 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1016276 := L7 (-1) (s 0 - q) (by clear * - hs1016275; omega) (by clear * - m7 hs1016275; omega)
  have l1016277 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1016275; omega) (by clear * - hs1016275; omega)
  have A1016279 := loc2t (s 7 + q)
  have w1016280 := Wc (s 7) (s 7 + q) (by ring)
  have w1016281 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1016282 : s 7 + q = (s 0 + 1 * K) := by clear * - hs1016275; omega
  clear A1016279
  have l1016283 := L0 (1) (s 7 + q) (by clear * - hs1016275; omega) (by clear * - m0 hs1016275; omega)
  have l1016284 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs1016275; omega) (by clear * - hs1016275; omega)
  exact sub1016285 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016113 hs1016268 hs1016275 hs1016282

theorem sub1016271 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016113 : s 0 + q = (s 4 + 0 * K))
    (hs1016268 : s 4 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016262 := L4 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m4 hs1016113; omega)
  have l1016263 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1016113; omega) (by clear * - hs1016113; omega)
  have w1016266 := Wc (s 4 - q) (s 4) (by ring)
  have w1016267 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1016269 := L0 (0) (s 4 - q) (by clear * - hs1016113; omega) (by clear * - m0 hs1016113; omega)
  have l1016270 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1016113; omega) (by clear * - hs1016113; omega)
  have A1016272 := loc2u (s 0 - q)
  have w1016273 := Wc (s 0 - q) (s 0) (by ring)
  have w1016274 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs1016275 : s 0 - q = (s 7 - 1 * K) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016272 (by clear * - hq1 hs1016113; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k7 k8 p5 p6 p7 p8 p9 p0 g5 g6 g9 w1016111 l1016262 w1016274 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1016273 w1016274 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w1016273 w1016274 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1016273 w1016274 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1016111 l1016262 w1016273 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 w1016273 w1016274 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1016274 hR; omega); (next => clear * - j9 p9 p0 g9 w1016274 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g9 w1016273 hR; omega)
  clear A1016272
  rcases hs1016275 with hs1016275 | hs1016275
  ·
    have l1016276 := L7 (-1) (s 0 - q) (by clear * - hs1016275; omega) (by clear * - m7 hs1016275; omega)
    have l1016277 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1016275; omega) (by clear * - hs1016275; omega)
    exact sub1016278 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016113 hs1016268 hs1016275
  ·
    have l1016481 := L8 (-1) (s 0 - q) (by clear * - hs1016275; omega) (by clear * - m8 hs1016275; omega)
    have l1016482 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1016275; omega) (by clear * - hs1016275; omega)
    have A1016483 := loc2t (s 4 + q)
    have w1016484 := Wc (s 4) (s 4 + q) (by ring)
    have w1016485 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1016486 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016483 (by clear * - hA m0 m1 m2 m3 hs1016113 hs1016275; omega) (by clear * - hq1 hs1016113; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1016111 l1016262 w1016484 w1016485 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 k8 p5 p6 p7 p8 p9 p0 g5 g6 g9 w1016111 l1016262 w1016484 hR; omega)
    clear A1016483
    have l1016487 := L8 (0) (s 4 + q) (by clear * - hs1016486; omega) (by clear * - hs1016486; omega)
    have l1016488 := L8 (0) (s 4 + q - 1) (by clear * - hs1016486; omega) (by clear * - hs1016486; omega)
    have A1016489 := loc2t (s 7 + q)
    have w1016490 := Wc (s 7) (s 7 + q) (by ring)
    have w1016491 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1016492 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016489 (by clear * - m4 m5 m6 hs1016486; omega) (by clear * - m7 hs1016275; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1016484 l1016487 w1016491 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1016484 l1016487 w1016491 hR; omega); (next => clear * - hR; omega)
    clear A1016489
    have l1016493 := L9 (0) (s 7 + q) (by clear * - hs1016492; omega) (by clear * - hs1016492; omega)
    have l1016494 := L9 (0) (s 7 + q - 1) (by clear * - hs1016492; omega) (by clear * - hs1016492; omega)
    have A1016495 := loc2t (s 8 + q)
    have w1016496 := Wc (s 8) (s 8 + q) (by ring)
    have w1016497 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1016498 : s 8 + q = (s 0 + 1 * K) := by clear * - hs1016275; omega
    clear A1016495
    have l1016499 := L0 (1) (s 8 + q) (by clear * - hs1016275; omega) (by clear * - m0 hs1016275; omega)
    have l1016500 := L9 (0) (s 8 + q - 1) (by clear * - m7 hs1016492; omega) (by clear * - hs1016275; omega)
    have A1016501 := loc2u (s 2 - q)
    have w1016502 := Wc (s 2 - q) (s 2) (by ring)
    have w1016503 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1016504 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by have hR := rU_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016501 (by clear * - m0 m1 hs1016275; omega) (by clear * - m2 m3 hs1016113; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1016484 w1016485 l1016487 l1016488 w1016491 l1016494 w1016502 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1016484 w1016485 l1016487 l1016488 w1016491 l1016494 w1016502 hR; omega)
    clear A1016501
    have l1016505 := L8 (-1) (s 2 - q) (by clear * - hs1016504; omega) (by clear * - hs1016504; omega)
    have l1016506 := L8 (-1) (s 2 - q - 1) (by clear * - hs1016504; omega) (by clear * - hs1016504; omega)
    have A1016507 := loc2u (s 1 - q)
    have w1016508 := Wc (s 1 - q) (s 1) (by ring)
    have w1016509 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1016510 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)) := by clear * - m0 m1 hs1016275 hs1016504; omega
    clear A1016507
    have l1016511 := L8 (-1) (s 1 - q) (by clear * - hs1016510; omega) (by clear * - hs1016510; omega)
    have l1016512 := L8 (-1) (s 1 - q - 1) (by clear * - hs1016510; omega) (by clear * - hs1016510; omega)
    have A1016513 := loc2u (s 6 - q)
    have w1016514 := Wc (s 6 - q) (s 6) (by ring)
    have w1016515 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    exfalso; (have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016513 (by clear * - m4 m5 hs1016113; omega) (by clear * - m6 m7 hs1016486; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j5 p1 p2 p5 p6 g1 g5 w1016484 l1016487 w1016503 l1016506 w1016515 hR; omega); (next => clear * - j1 j5 p1 p2 p5 p6 g1 g5 w1016484 l1016487 w1016503 l1016506 w1016515 hR; omega); (next => clear * - j5 j6 p2 p5 p6 g5 g6 w1016484 l1016487 w1016503 l1016506 w1016514 hR; omega); (next => clear * - j2 j6 p2 g2 g6 w1016514 w1016515 hR; omega); (next => clear * - j2 j5 p5 p6 g2 g5 w1016484 l1016487 w1016503 l1016506 w1016515 hR; omega); (next => clear * - j2 j5 p5 p6 g2 g5 w1016484 l1016487 w1016503 l1016506 w1016515 hR; omega); (next => clear * - j5 j6 p4 p5 p6 g5 g6 w1016484 w1016485 l1016487 l1016488 w1016514 hR; omega))

theorem sub1016264 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016113 : s 0 + q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016262 := L4 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m4 hs1016113; omega)
  have l1016263 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1016113; omega) (by clear * - hs1016113; omega)
  have A1016265 := loc2u (s 4 - q)
  have w1016266 := Wc (s 4 - q) (s 4) (by ring)
  have w1016267 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs1016268 : s 4 - q = (s 0 + 0 * K) := by clear * - hs1016113; omega
  clear A1016265
  have l1016269 := L0 (0) (s 4 - q) (by clear * - hs1016113; omega) (by clear * - m0 hs1016113; omega)
  have l1016270 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1016113; omega) (by clear * - hs1016113; omega)
  exact sub1016271 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016113 hs1016268

theorem sub1016109 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1016110 := loc2t (s 0 + q)
  have w1016111 := Wc (s 0) (s 0 + q) (by ring)
  have w1016112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1016113 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016110 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g9 w1016112 hR; omega); (next => clear * - j1 p1 g1 w1016111 hR; omega); (next => clear * - j1 p1 g1 w1016111 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k7 k8 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g9 w1016111 w1016112 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1016111 w1016112 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1016111 w1016112 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 k8 p5 p6 p7 p8 p9 p0 g5 g6 g9 w1016111 w1016112 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1016111 w1016112 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w1016111 w1016112 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w1016111 w1016112 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w1016111 w1016112 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 w1016111 w1016112 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1016112 hR; omega); (next => clear * - j9 p9 p0 g9 w1016112 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g9 w1016111 hR; omega)
  clear A1016110
  rcases hs1016113 with hs1016113 | hs1016113 | hs1016113 | hs1016113
  ·
    have l1016114 := L2 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m2 hs1016113; omega)
    have l1016115 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1016113; omega) (by clear * - hs1016113; omega)
    exact sub1016116 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016113
  ·
    have l1016262 := L4 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m4 hs1016113; omega)
    have l1016263 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1016113; omega) (by clear * - hs1016113; omega)
    exact sub1016264 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016113
  ·
    have l1016516 := L7 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m7 hs1016113; omega)
    have l1016517 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs1016113; omega) (by clear * - hs1016113; omega)
    have A1016518 := loc2u (s 0 - q)
    have w1016519 := Wc (s 0 - q) (s 0) (by ring)
    have w1016520 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016518 (by clear * - hq1 hs1016113; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w1016111 w1016112 l1016516 l1016517 w1016520 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w1016111 w1016112 l1016516 l1016517 w1016520 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w1016112 l1016517 w1016519 w1016520 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 p0 g1 g3 g5 g6 w1016112 l1016517 w1016519 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 p0 g1 g3 g5 g6 w1016112 l1016517 w1016519 hR; omega))
  ·
    have l1016521 := L8 (0) (s 0 + q) (by clear * - hs1016113; omega) (by clear * - m8 hs1016113; omega)
    have l1016522 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1016113; omega) (by clear * - hs1016113; omega)
    have A1016523 := loc2t (s 7 + q)
    have w1016524 := Wc (s 7) (s 7 + q) (by ring)
    have w1016525 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1016526 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016523 (by clear * - m0 m1 m2 m3 m4 m5 m6 hs1016113; omega) (by clear * - hq1 m7 hs1016113; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 g7 w1016111 w1016112 l1016521 l1016522 w1016525 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 g7 w1016111 w1016112 l1016521 l1016522 w1016525 hR; omega); (next => clear * - hR; omega)
    clear A1016523
    have l1016527 := L9 (0) (s 7 + q) (by clear * - hs1016526; omega) (by clear * - hs1016526; omega)
    have l1016528 := L9 (0) (s 7 + q - 1) (by clear * - hs1016526; omega) (by clear * - hs1016526; omega)
    have A1016529 := loc2t (s 4 + q)
    have w1016530 := Wc (s 4) (s 4 + q) (by ring)
    have w1016531 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1016532 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016529 (by clear * - m0 m1 m2 m3 hs1016113; omega) (by clear * - m4 m5 m6 hs1016526; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1016525 l1016528 w1016530 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1016525 l1016528 w1016530 hR; omega)
    clear A1016529
    have l1016533 := L8 (0) (s 4 + q) (by clear * - hs1016532; omega) (by clear * - hs1016532; omega)
    have l1016534 := L8 (0) (s 4 + q - 1) (by clear * - hs1016532; omega) (by clear * - hs1016532; omega)
    have A1016535 := loc2t (s 1 + q)
    have w1016536 := Wc (s 1) (s 1 + q) (by ring)
    have w1016537 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1016538 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by clear * - m0 m1 m2 m3 hs1016113 hs1016532; omega
    clear A1016535
    have l1016539 := L8 (0) (s 1 + q) (by clear * - hs1016538; omega) (by clear * - hs1016538; omega)
    have l1016540 := L8 (0) (s 1 + q - 1) (by clear * - hs1016538; omega) (by clear * - hs1016538; omega)
    have A1016541 := loc2t (s 2 + q)
    have w1016542 := Wc (s 2) (s 2 + q) (by ring)
    have w1016543 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1016544 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 hs1016532 hs1016538; omega
    clear A1016541
    have l1016545 := L8 (0) (s 2 + q) (by clear * - hs1016544; omega) (by clear * - hs1016544; omega)
    have l1016546 := L8 (0) (s 2 + q - 1) (by clear * - hs1016544; omega) (by clear * - hs1016544; omega)
    have A1016547 := loc2t (s 3 + q)
    have w1016548 := Wc (s 3) (s 3 + q) (by ring)
    have w1016549 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1016550 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 hs1016532 hs1016538; omega
    clear A1016547
    have l1016551 := L8 (0) (s 3 + q) (by clear * - hs1016550; omega) (by clear * - hs1016550; omega)
    have l1016552 := L8 (0) (s 3 + q - 1) (by clear * - hs1016550; omega) (by clear * - hs1016550; omega)
    have A1016553 := loc2t (s 8 + q)
    have w1016554 := Wc (s 8) (s 8 + q) (by ring)
    have w1016555 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016553 (by clear * - m7 hs1016526; omega) (by clear * - hq1 hs1016113; omega); clear * - j5 j6 p5 p6 p7 g5 g6 w1016525 l1016528 w1016530 l1016533 w1016554 hR; omega)
theorem sub2008141 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2008142 := loc2t (s 0 + q)
  have w2008143 := Wc (s 0) (s 0 + q) (by ring)
  have w2008144 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2008145 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008142 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g8 w2008144 hR; omega); (next => clear * - j1 p1 g1 w2008143 hR; omega); (next => clear * - j1 p1 g1 w2008143 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k7 k9 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g8 w2008143 w2008144 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2008143 w2008144 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2008143 w2008144 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 k9 p5 p6 p7 p8 p9 p0 g5 g6 g8 w2008143 w2008144 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2008143 w2008144 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w2008143 w2008144 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w2008143 w2008144 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w2008143 w2008144 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 w2008143 w2008144 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g6 g8 w2008143 w2008144 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g6 g8 w2008143 w2008144 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g6 g8 w2008143 w2008144 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g8 w2008143 hR; omega)
  clear A2008142
  rcases hs2008145 with hs2008145 | hs2008145 | hs2008145
  ·
    have l2008146 := L2 (0) (s 0 + q) (by clear * - hs2008145; omega) (by clear * - m2 hs2008145; omega)
    have l2008147 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2008145; omega) (by clear * - hs2008145; omega)
    have A2008148 := loc2u (s 2 - q)
    have w2008149 := Wc (s 2 - q) (s 2) (by ring)
    have w2008150 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs2008151 : s 2 - q = (s 0 + 0 * K) := by clear * - hs2008145; omega
    clear A2008148
    have l2008152 := L0 (0) (s 2 - q) (by clear * - hs2008145; omega) (by clear * - m0 hs2008145; omega)
    have l2008153 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs2008145; omega) (by clear * - hs2008145; omega)
    have A2008154 := loc2t (s 9 + q)
    have w2008155 := Wc (s 9) (s 9 + q) (by ring)
    have w2008156 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs2008157 : ((s 9 + 0 * K) < s 9 + q ∧ s 9 + q < (s 0 + 1 * K)) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008154 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs2008145; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g8 w2008155 w2008156 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g8 w2008143 l2008146 w2008155 w2008156 hR; omega); (next => clear * - j0 j9 p0 g0 g9 w2008156 hR; omega); (next => clear * - hR; omega)
    clear A2008154
    rcases hs2008157 with hs2008157 | hs2008157
    ·
      have l2008158 := L9 (0) (s 9 + q) (by clear * - hs2008157; omega) (by clear * - hs2008157; omega)
      have l2008159 := L9 (0) (s 9 + q - 1) (by clear * - hs2008157; omega) (by clear * - hs2008157; omega)
      have A2008160 := loc2t (s 2 + q)
      have w2008161 := Wc (s 2) (s 2 + q) (by ring)
      have w2008162 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008160 (by clear * - hA hs2008145 hs2008157; omega) (by clear * - m2 m3 m4 m5 m6 m7 m8 hs2008157; omega); clear * - j0 j3 j4 j5 j6 j7 j8 k4 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g8 w2008143 l2008146 w2008156 l2008159 w2008161 hR; omega)
    ·
      have l2008163 := L1 (1) (s 9 + q) (by clear * - hs2008157; omega) (by clear * - hs2008157; omega)
      have l2008164 := L1 (1) (s 9 + q - 1) (by clear * - hs2008157; omega) (by clear * - hs2008157; omega)
      have A2008165 := loc2u (s 3 - q)
      have w2008166 := Wc (s 3 - q) (s 3) (by ring)
      have w2008167 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs2008168 : s 3 - q = (s 1 + 0 * K) := by have hR := rU_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008165 (by clear * - m2 hs2008145; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j9 k2 p2 p3 p0 g3 g9 w2008156 l2008164 w2008166 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g8 g9 w2008143 l2008146 w2008156 l2008164 w2008167 hR; omega); (next => clear * - j3 p3 g3 w2008166 hR; omega); (next => clear * - j3 p3 g3 w2008166 hR; omega)
      clear A2008165
      have l2008169 := L1 (0) (s 3 - q) (by clear * - hs2008168; omega) (by clear * - hs2008157 hs2008168; omega)
      have l2008170 := L0 (0) (s 3 - q - 1) (by clear * - m2 hs2008145; omega) (by clear * - hs2008168; omega)
      have A2008171 := loc2t (s 1 + q)
      have w2008172 := Wc (s 1) (s 1 + q) (by ring)
      have w2008173 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2008174 : s 1 + q = (s 3 + 0 * K) := by clear * - hs2008168; omega
      clear A2008171
      have l2008175 := L3 (0) (s 1 + q) (by clear * - hs2008168; omega) (by clear * - m3 hs2008168; omega)
      have l2008176 := L2 (0) (s 1 + q - 1) (by clear * - m0 hs2008145; omega) (by clear * - hs2008168; omega)
      have A2008177 := loc2t (s 2 + q)
      have w2008178 := Wc (s 2) (s 2 + q) (by ring)
      have w2008179 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2008180 : s 2 + q = (s 4 + 0 * K) ∨ s 2 + q = (s 7 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008177 (by clear * - hs2008157 hs2008168; omega) (by clear * - hq1 hs2008145; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 p3 g3 w2008178 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 p2 p5 p6 p7 p8 p9 p0 g5 g6 g8 g9 w2008143 l2008146 w2008156 l2008164 w2008178 w2008179 hR; omega); (next => clear * - j1 j5 p1 p2 p5 g1 g5 w2008143 l2008146 w2008178 w2008179 hR; omega); (next => clear * - j0 j3 j4 j5 j9 k4 p2 p3 p4 p5 p0 g3 g5 g9 w2008143 l2008146 w2008156 l2008164 w2008178 w2008179 hR; omega); (next => clear * - j1 j6 p1 p2 p6 g1 g6 w2008143 l2008146 w2008178 w2008179 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p2 p3 p4 p5 p6 g3 g5 g6 w2008143 w2008144 l2008146 l2008147 w2008178 w2008179 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j9 k4 k7 p2 p3 p4 p5 p6 p7 p0 g3 g5 g6 g9 w2008143 l2008146 w2008156 l2008164 w2008178 w2008179 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w2008143 l2008146 w2008178 w2008179 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g8 g9 w2008143 l2008146 w2008178 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g8 w2008143 w2008144 l2008146 l2008147 w2008156 l2008164 w2008178 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g8 w2008143 w2008144 l2008146 l2008147 w2008156 l2008164 w2008178 hR; omega)
      clear A2008177
      rcases hs2008180 with hs2008180 | hs2008180
      ·
        have l2008181 := L4 (0) (s 2 + q) (by clear * - hs2008180; omega) (by clear * - m4 hs2008180; omega)
        have l2008182 := L3 (0) (s 2 + q - 1) (by clear * - hs2008157 hs2008168; omega) (by clear * - hs2008180; omega)
        have A2008183 := loc2t (s 4 + q)
        have w2008184 := Wc (s 4) (s 4 + q) (by ring)
        have w2008185 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
        exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008183 (by clear * - hA m4 m5 m6 m7 m8 hs2008145 hs2008157 hs2008180; omega) (by clear * - m4 m5 m6 m7 m8 hs2008157; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j3 j9 k2 p2 p3 p4 p0 g3 g9 w2008156 l2008164 w2008185 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2008178 l2008181 w2008184 w2008185 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 p5 p6 p7 p8 p9 p0 g5 g6 g8 g9 w2008143 l2008146 w2008156 l2008164 w2008178 l2008181 w2008184 hR; omega))
      ·
        have l2008186 := L7 (0) (s 2 + q) (by clear * - hs2008180; omega) (by clear * - m7 hs2008180; omega)
        have l2008187 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs2008180; omega) (by clear * - hs2008180; omega)
        have A2008188 := loc2t (s 7 + q)
        have w2008189 := Wc (s 7) (s 7 + q) (by ring)
        have w2008190 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008188 (by clear * - hA m2 m3 m4 m5 m6 hs2008145 hs2008180; omega) (by clear * - m7 m8 hs2008157; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j4 j5 j6 j9 k4 p4 p5 p6 p7 p0 g5 g6 g9 w2008156 l2008164 w2008166 l2008169 w2008190 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p7 g3 g5 g6 w2008144 l2008147 w2008178 l2008186 w2008189 w2008190 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j9 k4 p2 p3 p4 p5 p6 p0 g3 g5 g6 g9 w2008143 l2008146 w2008156 l2008164 w2008178 w2008179 l2008186 l2008187 w2008189 hR; omega))
  ·
    have l2008191 := L4 (0) (s 0 + q) (by clear * - hs2008145; omega) (by clear * - m4 hs2008145; omega)
    have l2008192 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2008145; omega) (by clear * - hs2008145; omega)
    have A2008193 := loc2u (s 0 - q)
    have w2008194 := Wc (s 0 - q) (s 0) (by ring)
    have w2008195 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2008196 : s 0 - q = (s 7 - 1 * K) := by have hR := rU_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008193 (by clear * - hq1 hs2008145; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k7 k9 p5 p6 p7 p8 p9 p0 g5 g6 g8 w2008143 l2008191 w2008195 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2008194 w2008195 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w2008194 w2008195 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2008143 l2008191 w2008194 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2008143 l2008191 w2008194 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 w2008194 w2008195 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 g5 g6 g8 w2008143 l2008191 w2008194 w2008195 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 g5 g6 g8 w2008143 l2008191 w2008194 w2008195 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g6 g8 w2008194 w2008195 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g8 w2008194 hR; omega)
    clear A2008193
    have l2008197 := L7 (-1) (s 0 - q) (by clear * - hs2008196; omega) (by clear * - m7 hs2008196; omega)
    have l2008198 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs2008196; omega) (by clear * - hs2008196; omega)
    have A2008199 := loc2t (s 4 + q)
    have w2008200 := Wc (s 4) (s 4 + q) (by ring)
    have w2008201 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2008202 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008199 (by clear * - hA m0 m1 m2 m3 hs2008145 hs2008196; omega) (by clear * - m4 m5 m6 hs2008196; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j8 p8 g4 g8 w2008200 w2008201 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 g5 g6 g8 w2008143 w2008144 l2008191 l2008192 w2008200 w2008201 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w2008195 l2008198 w2008200 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w2008195 l2008198 w2008200 hR; omega)
    clear A2008199
    have l2008203 := L7 (0) (s 4 + q) (by clear * - hs2008202; omega) (by clear * - hs2008202; omega)
    have l2008204 := L7 (0) (s 4 + q - 1) (by clear * - hs2008202; omega) (by clear * - hs2008202; omega)
    have A2008205 := loc2t (s 5 + q)
    have w2008206 := Wc (s 5) (s 5 + q) (by ring)
    have w2008207 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2008208 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008205 (by clear * - m4 hs2008202; omega) (by clear * - m5 m6 hs2008196; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 j9 p6 p9 p0 g6 g9 w2008195 l2008198 w2008206 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 g5 g6 g8 w2008143 w2008144 l2008191 l2008192 w2008201 l2008204 w2008207 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 g5 g6 g8 w2008143 w2008144 l2008191 l2008192 w2008201 l2008204 w2008207 hR; omega); (next => clear * - j5 j6 p6 p0 g5 g6 w2008195 l2008198 w2008207 hR; omega)
    clear A2008205
    have l2008209 := L7 (0) (s 5 + q) (by clear * - hs2008208; omega) (by clear * - hs2008208; omega)
    have l2008210 := L7 (0) (s 5 + q - 1) (by clear * - hs2008208; omega) (by clear * - hs2008208; omega)
    have A2008211 := loc2t (s 7 + q)
    have w2008212 := Wc (s 7) (s 7 + q) (by ring)
    have w2008213 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2008214 : s 7 + q = (s 0 + 1 * K) := by clear * - hs2008196; omega
    clear A2008211
    have l2008215 := L0 (1) (s 7 + q) (by clear * - hs2008214; omega) (by clear * - m0 hs2008196; omega)
    have l2008216 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs2008196; omega) (by clear * - hs2008196; omega)
    have A2008217 := loc2t (s 8 + q)
    have w2008218 := Wc (s 8) (s 8 + q) (by ring)
    have w2008219 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2008220 : s 8 + q = (s 1 + 1 * K) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008217 (by clear * - m7 hs2008196; omega) (by clear * - m8 m9 hlast hs2008145; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 g5 g6 g8 w2008144 l2008192 w2008200 w2008201 l2008203 l2008204 w2008218 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j9 p5 p6 p8 p9 p0 g5 g6 g9 w2008195 l2008198 w2008200 l2008203 w2008218 w2008219 hR; omega); (next => clear * - j2 j8 p2 g2 g8 w2008218 w2008219 hR; omega); (next => clear * - j3 j8 p3 p4 p8 g3 g8 w2008201 l2008204 w2008218 hR; omega); (next => clear * - j5 j6 j9 p4 p5 p6 p9 p0 g5 g6 g9 w2008195 l2008198 w2008200 w2008201 l2008203 l2008204 w2008218 hR; omega); (next => clear * - j5 j6 j9 p4 p5 p6 p9 p0 g5 g6 g9 w2008195 l2008198 w2008200 w2008201 l2008203 l2008204 w2008218 hR; omega)
    clear A2008217
    have l2008221 := L1 (1) (s 8 + q) (by clear * - hs2008220; omega) (by clear * - m1 hs2008220; omega)
    have l2008222 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs2008220; omega) (by clear * - hs2008220; omega)
    have A2008223 := loc2t (s 1 + q)
    have w2008224 := Wc (s 1) (s 1 + q) (by ring)
    have w2008225 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008223 (by clear * - hA m4 hs2008145 hs2008196 hs2008208 hs2008220; omega) (by clear * - m1 m2 m3 m4 hs2008208; omega); clear * - j5 j6 j9 p5 p6 p9 p0 g5 g6 g9 w2008195 l2008198 w2008200 l2008203 w2008218 l2008221 w2008224 hR; omega)
  ·
    have l2008226 := L7 (0) (s 0 + q) (by clear * - hs2008145; omega) (by clear * - m7 hs2008145; omega)
    have l2008227 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs2008145; omega) (by clear * - hs2008145; omega)
    have A2008228 := loc2t (s 4 + q)
    have w2008229 := Wc (s 4) (s 4 + q) (by ring)
    have w2008230 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2008231 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008228 (by clear * - m0 m1 m2 m3 hs2008145; omega) (by clear * - hq1 m4 m5 m6 hs2008145; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j8 p8 g4 g8 w2008229 w2008230 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p9 p0 g5 g6 g9 w2008144 l2008227 w2008229 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w2008144 l2008227 w2008229 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w2008144 l2008227 w2008229 hR; omega)
    clear A2008228
    have l2008232 := L7 (0) (s 4 + q) (by clear * - hs2008231; omega) (by clear * - hs2008231; omega)
    have l2008233 := L7 (0) (s 4 + q - 1) (by clear * - hs2008231; omega) (by clear * - hs2008231; omega)
    have A2008234 := loc2t (s 1 + q)
    have w2008235 := Wc (s 1) (s 1 + q) (by ring)
    have w2008236 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2008237 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 hs2008145 hs2008231; omega
    clear A2008234
    have l2008238 := L7 (0) (s 1 + q) (by clear * - hs2008237; omega) (by clear * - hs2008237; omega)
    have l2008239 := L7 (0) (s 1 + q - 1) (by clear * - hs2008237; omega) (by clear * - hs2008237; omega)
    have A2008240 := loc2t (s 2 + q)
    have w2008241 := Wc (s 2) (s 2 + q) (by ring)
    have w2008242 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2008243 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 hs2008231 hs2008237; omega
    clear A2008240
    have l2008244 := L7 (0) (s 2 + q) (by clear * - hs2008243; omega) (by clear * - hs2008243; omega)
    have l2008245 := L7 (0) (s 2 + q - 1) (by clear * - hs2008243; omega) (by clear * - hs2008243; omega)
    have A2008246 := loc2t (s 3 + q)
    have w2008247 := Wc (s 3) (s 3 + q) (by ring)
    have w2008248 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2008249 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 hs2008231 hs2008237; omega
    clear A2008246
    have l2008250 := L7 (0) (s 3 + q) (by clear * - hs2008249; omega) (by clear * - hs2008249; omega)
    have l2008251 := L7 (0) (s 3 + q - 1) (by clear * - hs2008249; omega) (by clear * - hs2008249; omega)
    have A2008252 := loc2t (s 5 + q)
    have w2008253 := Wc (s 5) (s 5 + q) (by ring)
    have w2008254 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2008255 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008252 (by clear * - m1 m2 m3 m4 hs2008237; omega) (by clear * - hq1 m5 m6 hs2008145; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 j9 p6 p9 p0 g6 g9 w2008144 l2008227 w2008253 hR; omega); (next => clear * - j4 j8 p5 p8 g4 g8 w2008230 l2008233 w2008254 hR; omega); (next => clear * - j4 j8 p5 p8 g4 g8 w2008230 l2008233 w2008254 hR; omega); (next => clear * - j5 j6 p6 p0 g5 g6 w2008144 l2008227 w2008254 hR; omega)
    clear A2008252
    have l2008256 := L7 (0) (s 5 + q) (by clear * - hs2008255; omega) (by clear * - hs2008255; omega)
    have l2008257 := L7 (0) (s 5 + q - 1) (by clear * - hs2008255; omega) (by clear * - hs2008255; omega)
    have A2008258 := loc2t (s 7 + q)
    have w2008259 := Wc (s 7) (s 7 + q) (by ring)
    have w2008260 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008258 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2008145; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2008229 l2008232 w2008260 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2008229 l2008232 w2008260 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2008229 l2008232 w2008259 w2008260 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w2008144 l2008227 w2008229 l2008232 w2008259 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w2008144 l2008227 w2008229 l2008232 w2008259 hR; omega))
theorem sub3007556 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3007539 : s 0 + q = (s 2 + 0 * K))
    (hs3007546 : s 2 - q = (s 0 + 0 * K))
    (hs3007553 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3007537 := Wc (s 0) (s 0 + q) (by ring)
  have w3007538 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3007540 := L2 (0) (s 0 + q) (by clear * - hs3007539; omega) (by clear * - m2 hs3007539; omega)
  have l3007541 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3007539; omega) (by clear * - hs3007539; omega)
  have w3007544 := Wc (s 2 - q) (s 2) (by ring)
  have w3007545 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3007547 := L0 (0) (s 2 - q) (by clear * - hs3007539; omega) (by clear * - m0 hs3007539; omega)
  have l3007548 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3007539; omega) (by clear * - hs3007539; omega)
  have w3007551 := Wc (s 8) (s 8 + q) (by ring)
  have w3007552 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3007554 := L0 (1) (s 8 + q) (by clear * - hs3007553; omega) (by clear * - hs3007553; omega)
  have l3007555 := L0 (1) (s 8 + q - 1) (by clear * - hs3007553; omega) (by clear * - hs3007553; omega)
  have A3007557 := loc2t (s 9 + q)
  have w3007558 := Wc (s 9) (s 9 + q) (by ring)
  have w3007559 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs3007560 : s 9 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007557 (by clear * - m8 hs3007553; omega) (by clear * - m9 hlast hs3007539; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g6 w3007552 l3007555 w3007558 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3007557
  rcases hs3007560 with hs3007560 | hs3007560
  ·
    have l3007561 := L1 (1) (s 9 + q) (by clear * - hs3007560; omega) (by clear * - m1 hs3007560; omega)
    have l3007562 := L0 (1) (s 9 + q - 1) (by clear * - m8 hs3007553; omega) (by clear * - hs3007560; omega)
    have A3007563 := loc2u (s 1 - q)
    have w3007564 := Wc (s 1 - q) (s 1) (by ring)
    have w3007565 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3007566 : s 1 - q = (s 9 - 1 * K) := by clear * - hs3007560; omega
    clear A3007563
    have l3007567 := L9 (-1) (s 1 - q) (by clear * - hs3007560; omega) (by clear * - m1 hs3007539; omega)
    have l3007568 := L8 (-1) (s 1 - q - 1) (by clear * - hs3007553; omega) (by clear * - hs3007560; omega)
    have A3007569 := loc2u (s 0 - q)
    have w3007570 := Wc (s 0 - q) (s 0) (by ring)
    have w3007571 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3007572 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 7 - 1 * K) := by have hR := rU_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007569 (by clear * - hq1 hs3007539; omega) (by clear * - hs3007553; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 k4 k7 p3 p4 p5 p6 p7 p8 g3 g5 g6 w3007537 l3007540 w3007552 l3007555 w3007571 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w3007538 l3007541 w3007570 w3007571 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007570 w3007571 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 k7 p5 p6 p7 p8 g5 g6 w3007552 l3007555 w3007571 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w3007538 l3007541 w3007570 w3007571 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3007570 w3007571 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w3007538 l3007541 w3007570 w3007571 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 g3 g5 g6 w3007537 l3007540 w3007570 w3007571 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g6 w3007552 l3007555 w3007571 hR; omega)
    clear A3007569
    rcases hs3007572 with hs3007572 | hs3007572
    ·
      have l3007573 := L4 (-1) (s 0 - q) (by clear * - hs3007572; omega) (by clear * - m4 hs3007572; omega)
      have l3007574 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3007572; omega) (by clear * - hs3007572; omega)
      have A3007575 := loc2t (s 4 + q)
      have w3007576 := Wc (s 4) (s 4 + q) (by ring)
      have w3007577 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3007578 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3007572; omega
      clear A3007575
      have l3007579 := L0 (1) (s 4 + q) (by clear * - hs3007572; omega) (by clear * - m4 m5 m6 m7 hs3007553; omega)
      have l3007580 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs3007572; omega) (by clear * - hs3007572; omega)
      have A3007581 := loc2t (s 5 + q)
      have w3007582 := Wc (s 5) (s 5 + q) (by ring)
      have w3007583 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3007584 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs3007553 hs3007572; omega
      clear A3007581
      have l3007585 := L0 (1) (s 5 + q) (by clear * - hs3007584; omega) (by clear * - hs3007584; omega)
      have l3007586 := L0 (1) (s 5 + q - 1) (by clear * - hs3007584; omega) (by clear * - hs3007584; omega)
      have A3007587 := loc2t (s 6 + q)
      have w3007588 := Wc (s 6) (s 6 + q) (by ring)
      have w3007589 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007587 (by clear * - m4 m5 hs3007572; omega) (by clear * - m6 m7 hs3007553; omega); clear * - j5 j6 p5 p6 g5 g6 w3007570 l3007573 w3007588 hR; omega)
    ·
      have l3007590 := L7 (-1) (s 0 - q) (by clear * - hs3007572; omega) (by clear * - hs3007553; omega)
      have l3007591 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3007572; omega) (by clear * - hs3007572; omega)
      have A3007592 := loc2t (s 2 + q)
      have w3007593 := Wc (s 2) (s 2 + q) (by ring)
      have w3007594 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3007595 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007592 (by clear * - hA m2 m3 m4 m5 m6 hs3007539 hs3007572; omega) (by clear * - m2 m3 m4 m5 m6 hs3007572; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3007551 l3007554 w3007594 hR; omega); (next => clear * - j2 j8 p8 g2 g8 w3007593 w3007594 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p0 g3 g5 g6 w3007537 l3007540 w3007571 l3007591 w3007593 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p0 g3 g5 g6 w3007537 l3007540 w3007571 l3007591 w3007593 hR; omega)
      clear A3007592
      have l3007596 := L8 (0) (s 2 + q) (by clear * - hs3007595; omega) (by clear * - hs3007595; omega)
      have l3007597 := L8 (0) (s 2 + q - 1) (by clear * - hs3007595; omega) (by clear * - hs3007595; omega)
      have A3007598 := loc2t (s 4 + q)
      have w3007599 := Wc (s 4) (s 4 + q) (by ring)
      have w3007600 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007598 (by clear * - m2 m3 hs3007595; omega) (by clear * - m4 m5 m6 hs3007572; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 k7 p2 p5 p6 p7 p8 g5 g6 g8 w3007538 l3007541 w3007551 l3007554 w3007594 l3007597 w3007599 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3007571 l3007591 w3007599 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3007571 l3007591 w3007599 hR; omega))
  ·
    have l3007601 := L1 (1) (s 9 + q) (by clear * - hs3007560; omega) (by clear * - hs3007560; omega)
    have l3007602 := L1 (1) (s 9 + q - 1) (by clear * - hs3007560; omega) (by clear * - hs3007560; omega)
    have A3007603 := loc2u (s 1 - q)
    have w3007604 := Wc (s 1 - q) (s 1) (by ring)
    have w3007605 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3007606 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)) := by clear * - hs3007553 hs3007560; omega
    clear A3007603
    have l3007607 := L8 (-1) (s 1 - q) (by clear * - hs3007553; omega) (by clear * - hs3007560; omega)
    have l3007608 := L8 (-1) (s 1 - q - 1) (by clear * - hs3007553; omega) (by clear * - hs3007560; omega)
    have A3007609 := loc2u (s 0 - q)
    have w3007610 := Wc (s 0 - q) (s 0) (by ring)
    have w3007611 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3007612 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 7 - 1 * K) := by have hR := rU_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007609 (by clear * - hq1 hs3007539; omega) (by clear * - hs3007553; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 k4 k7 p3 p4 p5 p6 p7 p8 g3 g5 g6 w3007537 l3007540 w3007552 l3007555 w3007611 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w3007538 l3007541 w3007610 w3007611 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007610 w3007611 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 k7 p5 p6 p7 p8 g5 g6 w3007552 l3007555 w3007611 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3007610 w3007611 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3007610 w3007611 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3007610 w3007611 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 g3 g5 g6 w3007537 l3007540 w3007610 w3007611 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g6 w3007552 l3007555 w3007611 hR; omega)
    clear A3007609
    rcases hs3007612 with hs3007612 | hs3007612
    ·
      have l3007613 := L4 (-1) (s 0 - q) (by clear * - hs3007612; omega) (by clear * - m4 hs3007612; omega)
      have l3007614 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3007612; omega) (by clear * - hs3007612; omega)
      have A3007615 := loc2t (s 4 + q)
      have w3007616 := Wc (s 4) (s 4 + q) (by ring)
      have w3007617 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3007618 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3007612; omega
      clear A3007615
      have l3007619 := L0 (1) (s 4 + q) (by clear * - hs3007612; omega) (by clear * - m4 m5 m6 m7 hs3007553; omega)
      have l3007620 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs3007612; omega) (by clear * - hs3007612; omega)
      have A3007621 := loc2t (s 5 + q)
      have w3007622 := Wc (s 5) (s 5 + q) (by ring)
      have w3007623 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3007624 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs3007553 hs3007618; omega
      clear A3007621
      have l3007625 := L0 (1) (s 5 + q) (by clear * - hs3007624; omega) (by clear * - hs3007624; omega)
      have l3007626 := L0 (1) (s 5 + q - 1) (by clear * - hs3007624; omega) (by clear * - hs3007624; omega)
      have A3007627 := loc2t (s 6 + q)
      have w3007628 := Wc (s 6) (s 6 + q) (by ring)
      have w3007629 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007627 (by clear * - m5 hs3007624; omega) (by clear * - m6 m7 hs3007553; omega); clear * - j5 j6 p5 p6 g5 g6 w3007610 l3007613 w3007628 hR; omega)
    ·
      have l3007630 := L7 (-1) (s 0 - q) (by clear * - hs3007612; omega) (by clear * - hs3007553; omega)
      have l3007631 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3007612; omega) (by clear * - hs3007612; omega)
      have A3007632 := loc2t (s 2 + q)
      have w3007633 := Wc (s 2) (s 2 + q) (by ring)
      have w3007634 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3007635 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007632 (by clear * - hA hs3007539 hs3007553 hs3007560 hs3007612; omega) (by clear * - m2 m3 m4 m5 m6 hs3007612; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3007551 l3007554 w3007634 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3007537 l3007540 w3007633 w3007634 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p0 g3 g5 g6 w3007537 l3007540 w3007611 l3007631 w3007633 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p0 g3 g5 g6 w3007537 l3007540 w3007611 l3007631 w3007633 hR; omega)
      clear A3007632
      have l3007636 := L8 (0) (s 2 + q) (by clear * - hs3007635; omega) (by clear * - hs3007635; omega)
      have l3007637 := L8 (0) (s 2 + q - 1) (by clear * - hs3007635; omega) (by clear * - hs3007635; omega)
      have A3007638 := loc2t (s 4 + q)
      have w3007639 := Wc (s 4) (s 4 + q) (by ring)
      have w3007640 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007638 (by clear * - m2 m3 hs3007635; omega) (by clear * - m4 m5 m6 hs3007612; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 p9 g5 g6 g8 w3007538 l3007541 w3007551 l3007554 w3007559 l3007602 w3007639 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3007611 l3007631 w3007639 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3007611 l3007631 w3007639 hR; omega))

theorem sub3007549 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3007539 : s 0 + q = (s 2 + 0 * K))
    (hs3007546 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3007537 := Wc (s 0) (s 0 + q) (by ring)
  have w3007538 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3007540 := L2 (0) (s 0 + q) (by clear * - hs3007539; omega) (by clear * - m2 hs3007539; omega)
  have l3007541 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3007539; omega) (by clear * - hs3007539; omega)
  have w3007544 := Wc (s 2 - q) (s 2) (by ring)
  have w3007545 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3007547 := L0 (0) (s 2 - q) (by clear * - hs3007539; omega) (by clear * - m0 hs3007539; omega)
  have l3007548 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3007539; omega) (by clear * - hs3007539; omega)
  have A3007550 := loc2t (s 8 + q)
  have w3007551 := Wc (s 8) (s 8 + q) (by ring)
  have w3007552 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs3007553 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007550 (by clear * - hq1 hq2; omega) (by clear * - m8 m9 hlast hs3007539; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w3007552 hR; omega); (next => clear * - j8 g8 w3007552 hR; omega); (next => clear * - j9 p9 g9 w3007551 hR; omega); (next => clear * - j1 j8 p1 p0 g1 g8 w3007538 l3007541 w3007551 w3007552 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3007538 l3007541 w3007552 hR; omega)
  clear A3007550
  rcases hs3007553 with hs3007553 | hs3007553
  ·
    have l3007554 := L0 (1) (s 8 + q) (by clear * - hs3007553; omega) (by clear * - hs3007553; omega)
    have l3007555 := L0 (1) (s 8 + q - 1) (by clear * - hs3007553; omega) (by clear * - hs3007553; omega)
    exact sub3007556 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3007539 hs3007546 hs3007553
  ·
    have l3007641 := L1 (1) (s 8 + q) (by clear * - hs3007553; omega) (by clear * - m8 m9 hlast hs3007539; omega)
    have l3007642 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs3007553; omega) (by clear * - hs3007553; omega)
    have A3007643 := loc2t (s 9 + q)
    have w3007644 := Wc (s 9) (s 9 + q) (by ring)
    have w3007645 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs3007646 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by clear * - m8 m9 hlast hs3007539 hs3007553; omega
    clear A3007643
    have l3007647 := L1 (1) (s 9 + q) (by clear * - hs3007646; omega) (by clear * - hs3007646; omega)
    have l3007648 := L1 (1) (s 9 + q - 1) (by clear * - hs3007646; omega) (by clear * - hs3007646; omega)
    have A3007649 := loc2u (s 1 - q)
    have w3007650 := Wc (s 1 - q) (s 1) (by ring)
    have w3007651 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3007652 : s 1 - q = (s 8 - 1 * K) := by clear * - hs3007553; omega
    clear A3007649
    have l3007653 := L8 (-1) (s 1 - q) (by clear * - hs3007652; omega) (by clear * - hs3007646; omega)
    have l3007654 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs3007553; omega) (by clear * - hs3007553; omega)
    have A3007655 := loc2u (s 0 - q)
    have w3007656 := Wc (s 0 - q) (s 0) (by ring)
    have w3007657 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3007658 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 7 - 1 * K) := by have hR := rU_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007655 (by clear * - hq1 hs3007539; omega) (by clear * - m0 hs3007553; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 k4 k7 p3 p4 p5 p6 p7 p8 g3 g5 g6 w3007537 l3007540 w3007552 l3007642 w3007657 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w3007538 l3007541 w3007656 w3007657 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007656 w3007657 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 k7 p5 p6 p7 p8 g5 g6 w3007552 l3007642 w3007657 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3007656 w3007657 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3007656 w3007657 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3007656 w3007657 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 g3 g5 g6 w3007537 l3007540 w3007656 w3007657 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g6 w3007552 l3007642 w3007657 hR; omega)
    clear A3007655
    rcases hs3007658 with hs3007658 | hs3007658
    ·
      have l3007659 := L4 (-1) (s 0 - q) (by clear * - hs3007658; omega) (by clear * - m4 hs3007658; omega)
      have l3007660 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3007658; omega) (by clear * - hs3007658; omega)
      have A3007661 := loc2t (s 4 + q)
      have w3007662 := Wc (s 4) (s 4 + q) (by ring)
      have w3007663 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3007664 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3007658; omega
      clear A3007661
      have l3007665 := L0 (1) (s 4 + q) (by clear * - hs3007664; omega) (by clear * - m4 m5 m6 m7 hs3007553; omega)
      have l3007666 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs3007658; omega) (by clear * - hs3007658; omega)
      have A3007667 := loc2t (s 5 + q)
      have w3007668 := Wc (s 5) (s 5 + q) (by ring)
      have w3007669 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3007670 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs3007553 hs3007658; omega
      clear A3007667
      have l3007671 := L0 (1) (s 5 + q) (by clear * - hs3007670; omega) (by clear * - hs3007670; omega)
      have l3007672 := L0 (1) (s 5 + q - 1) (by clear * - hs3007670; omega) (by clear * - hs3007670; omega)
      have A3007673 := loc2t (s 6 + q)
      have w3007674 := Wc (s 6) (s 6 + q) (by ring)
      have w3007675 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007673 (by clear * - m4 m5 hs3007658; omega) (by clear * - m6 m7 hs3007553; omega); clear * - j5 j6 p5 p6 g5 g6 w3007656 l3007659 w3007674 hR; omega)
    ·
      have l3007676 := L7 (-1) (s 0 - q) (by clear * - hs3007658; omega) (by clear * - m0 hs3007553; omega)
      have l3007677 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3007658; omega) (by clear * - hs3007658; omega)
      have A3007678 := loc2t (s 2 + q)
      have w3007679 := Wc (s 2) (s 2 + q) (by ring)
      have w3007680 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3007681 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007678 (by clear * - hA m2 m3 m4 m5 m6 hs3007539 hs3007658; omega) (by clear * - m2 m3 m4 m5 m6 hs3007658; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p2 p8 p9 p0 g8 g9 w3007538 l3007541 w3007680 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3007537 l3007540 w3007679 w3007680 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p0 g3 g5 g6 w3007537 l3007540 w3007657 l3007677 w3007679 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p0 g3 g5 g6 w3007537 l3007540 w3007657 l3007677 w3007679 hR; omega)
      clear A3007678
      have l3007682 := L8 (0) (s 2 + q) (by clear * - hs3007681; omega) (by clear * - hs3007681; omega)
      have l3007683 := L8 (0) (s 2 + q - 1) (by clear * - hs3007681; omega) (by clear * - hs3007681; omega)
      have A3007684 := loc2t (s 4 + q)
      have w3007685 := Wc (s 4) (s 4 + q) (by ring)
      have w3007686 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007684 (by clear * - m2 m3 hs3007681; omega) (by clear * - m4 m5 m6 hs3007658; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 g5 g6 g8 w3007537 w3007538 l3007540 l3007541 w3007551 l3007641 w3007679 l3007682 w3007685 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3007657 l3007677 w3007685 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3007657 l3007677 w3007685 hR; omega))

theorem sub3007542 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3007539 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3007537 := Wc (s 0) (s 0 + q) (by ring)
  have w3007538 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3007540 := L2 (0) (s 0 + q) (by clear * - hs3007539; omega) (by clear * - m2 hs3007539; omega)
  have l3007541 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3007539; omega) (by clear * - hs3007539; omega)
  have A3007543 := loc2u (s 2 - q)
  have w3007544 := Wc (s 2 - q) (s 2) (by ring)
  have w3007545 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs3007546 : s 2 - q = (s 0 + 0 * K) := by clear * - hs3007539; omega
  clear A3007543
  have l3007547 := L0 (0) (s 2 - q) (by clear * - hs3007539; omega) (by clear * - m0 hs3007539; omega)
  have l3007548 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3007539; omega) (by clear * - hs3007539; omega)
  exact sub3007549 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3007539 hs3007546

theorem sub3007535 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3007536 := loc2t (s 0 + q)
  have w3007537 := Wc (s 0) (s 0 + q) (by ring)
  have w3007538 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3007539 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007536 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g8 g9 w3007538 hR; omega); (next => clear * - j1 p1 g1 w3007537 hR; omega); (next => clear * - j1 p1 g1 w3007537 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g8 g9 w3007537 w3007538 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007537 w3007538 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007537 w3007538 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 p5 p6 p7 p8 p9 p0 g5 g6 g8 g9 w3007537 w3007538 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3007537 w3007538 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3007537 w3007538 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w3007537 w3007538 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w3007537 w3007538 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 w3007537 w3007538 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g6 g8 w3007537 w3007538 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g6 g8 w3007537 w3007538 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g6 g8 w3007537 w3007538 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g8 g9 w3007537 hR; omega)
  clear A3007536
  rcases hs3007539 with hs3007539 | hs3007539 | hs3007539
  ·
    have l3007540 := L2 (0) (s 0 + q) (by clear * - hs3007539; omega) (by clear * - m2 hs3007539; omega)
    have l3007541 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3007539; omega) (by clear * - hs3007539; omega)
    exact sub3007542 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3007539
  ·
    have l3007687 := L4 (0) (s 0 + q) (by clear * - hs3007539; omega) (by clear * - m4 hs3007539; omega)
    have l3007688 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3007539; omega) (by clear * - hs3007539; omega)
    have A3007689 := loc2t (s 4 + q)
    have w3007690 := Wc (s 4) (s 4 + q) (by ring)
    have w3007691 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3007692 : s 4 + q = (s 7 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007689 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3007539; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k7 p4 p5 p6 p7 p8 p9 p0 g5 g6 g8 g9 w3007537 w3007538 l3007687 l3007688 w3007691 hR; omega); (next => clear * - j5 p5 g5 w3007690 hR; omega); (next => clear * - j5 p5 g5 w3007690 hR; omega); (next => clear * - j0 j1 j2 j3 j6 k2 p1 p2 p3 p4 p6 g1 g3 g6 w3007537 w3007538 l3007687 l3007688 w3007690 w3007691 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3007690 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3007538 l3007688 w3007691 hR; omega); (next => clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p4 p8 g1 g3 g8 w3007537 w3007538 l3007687 l3007688 w3007690 w3007691 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 g5 g6 g8 w3007537 w3007538 l3007687 l3007688 w3007690 w3007691 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 p0 g5 g6 g8 w3007537 w3007538 l3007687 l3007688 w3007690 w3007691 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 p5 p6 p7 p8 p9 p0 g5 g6 g8 g9 w3007537 l3007687 w3007690 hR; omega)
    clear A3007689
    have l3007693 := L7 (0) (s 4 + q) (by clear * - hs3007692; omega) (by clear * - m7 hs3007692; omega)
    have l3007694 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs3007692; omega) (by clear * - hs3007692; omega)
    have A3007695 := loc2t (s 7 + q)
    have w3007696 := Wc (s 7) (s 7 + q) (by ring)
    have w3007697 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3007698 : s 7 + q = (s 2 + 1 * K) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007695 (by clear * - hA m4 m5 m6 hs3007539 hs3007692; omega) (by clear * - m7 m8 m9 hlast hs3007539; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w3007537 l3007687 w3007697 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w3007537 l3007687 w3007697 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w3007690 l3007693 w3007696 w3007697 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w3007690 l3007693 w3007696 w3007697 hR; omega); (next => clear * - j5 j6 p4 p5 p6 g5 g6 w3007690 w3007691 l3007693 l3007694 w3007696 hR; omega); (next => clear * - j5 j6 p4 p5 p6 g5 g6 w3007690 w3007691 l3007693 l3007694 w3007696 hR; omega)
    clear A3007695
    have l3007699 := L2 (1) (s 7 + q) (by clear * - hs3007698; omega) (by clear * - m2 hs3007698; omega)
    have l3007700 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs3007698; omega) (by clear * - hs3007698; omega)
    have A3007701 := loc2t (s 2 + q)
    have w3007702 := Wc (s 2) (s 2 + q) (by ring)
    have w3007703 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3007704 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007701 (by clear * - m0 m1 hs3007539; omega) (by clear * - m2 m3 hs3007692; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p2 p5 p6 p7 g5 g6 w3007697 l3007700 w3007703 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w3007702 w3007703 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j6 p6 g2 g6 w3007702 w3007703 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3007690 l3007693 w3007696 l3007699 w3007702 hR; omega)
    clear A3007701
    have l3007705 := L5 (0) (s 2 + q) (by clear * - hs3007704; omega) (by clear * - hs3007704; omega)
    have l3007706 := L5 (0) (s 2 + q - 1) (by clear * - hs3007704; omega) (by clear * - hs3007704; omega)
    have A3007707 := loc2u (s 0 - q)
    have w3007708 := Wc (s 0 - q) (s 0) (by ring)
    have w3007709 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_10_13 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007707 (by clear * - hq1 hs3007539; omega) (by clear * - hA hs3007539 hs3007692 hs3007698 hs3007704; omega); rcases hR with hR | hR | hR | hR; (next => clear * - j3 j5 p3 p5 g3 g5 w3007538 l3007688 w3007702 l3007705 w3007709 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3007708 w3007709 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w3007702 l3007705 w3007708 w3007709 hR; omega); (next => clear * - j0 j2 j3 j4 j5 k4 p2 p3 p4 p5 p7 g2 g3 g5 w3007697 l3007700 w3007702 l3007705 w3007708 w3007709 hR; omega))
  ·
    have l3007710 := L7 (0) (s 0 + q) (by clear * - hs3007539; omega) (by clear * - m7 hs3007539; omega)
    have l3007711 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3007539; omega) (by clear * - hs3007539; omega)
    have A3007712 := loc2t (s 7 + q)
    have w3007713 := Wc (s 7) (s 7 + q) (by ring)
    have w3007714 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007712 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3007539; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p7 p8 p9 p0 g8 g9 w3007538 l3007711 w3007714 hR; omega); (next => clear * - j8 p8 g8 w3007713 hR; omega); (next => clear * - j8 p8 g8 w3007713 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 p0 g1 g3 g5 g6 w3007537 w3007538 l3007710 l3007711 w3007713 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 p0 g1 g3 g5 g6 w3007537 w3007538 l3007710 l3007711 w3007713 hR; omega))
theorem sub3667 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3668 := loc2t (s 0 + q)
  have w3669 := Wc (s 0) (s 0 + q) (by ring)
  have w3670 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3671 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3668 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k8 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 w3670 hR; omega); (next => clear * - j1 p1 g1 w3669 hR; omega); (next => clear * - j1 p1 g1 w3669 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k8 k9 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 w3669 w3670 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3669 w3670 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3669 w3670 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k8 k9 p5 p6 p7 p8 p9 p0 g5 g6 g7 w3669 w3670 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3669 w3670 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3669 w3670 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w3669 w3670 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w3669 w3670 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 g7 w3669 w3670 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 g7 w3669 w3670 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j9 k2 k4 p1 p2 p3 p4 p5 p6 p7 p9 p0 g1 g3 g5 g6 g7 g9 w3669 w3670 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g6 g7 w3669 w3670 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g6 g7 w3669 w3670 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k8 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 w3669 hR; omega)
  clear A3668
  rcases hs3671 with hs3671 | hs3671
  ·
    have l3672 := L2 (0) (s 0 + q) (by clear * - hs3671; omega) (by clear * - m2 hs3671; omega)
    have l3673 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3671; omega) (by clear * - hs3671; omega)
    have A3674 := loc2t (s 7 + q)
    have w3675 := Wc (s 7) (s 7 + q) (by ring)
    have w3676 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3677 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3674 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3671; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3676 hR; omega); (next => clear * - j7 g7 w3676 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w3675 w3676 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3675 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 p3 p4 p5 p6 p7 p0 g3 g5 g6 g7 w3669 l3672 w3675 w3676 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 g8 g9 w3669 l3672 w3675 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p2 p8 p9 p0 g8 g9 w3669 l3672 w3675 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p2 p8 p9 p0 g8 g9 w3669 l3672 w3675 hR; omega)
    clear A3674
    have l3678 := L8 (0) (s 7 + q) (by clear * - hs3677; omega) (by clear * - hs3677; omega)
    have l3679 := L8 (0) (s 7 + q - 1) (by clear * - hs3677; omega) (by clear * - hs3677; omega)
    have A3680 := loc2t (s 2 + q)
    have w3681 := Wc (s 2) (s 2 + q) (by ring)
    have w3682 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3680 (by clear * - hA m0 m1 m9 hlast hs3671 hs3677; omega) (by clear * - m2 m3 m4 m5 m6 hs3677; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 k4 p2 p3 p4 p5 p6 p7 g3 g5 g6 g7 w3669 w3670 l3672 l3673 w3681 w3682 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j9 k4 p3 p4 p5 p6 p7 p9 p0 g3 g5 g6 g7 g9 w3669 l3672 w3675 l3678 w3681 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 p2 p3 p4 p5 p6 p7 g3 g5 g6 g7 w3669 w3670 l3672 l3673 w3675 l3678 w3681 w3682 hR; omega))
  ·
    have l3683 := L4 (0) (s 0 + q) (by clear * - hs3671; omega) (by clear * - m4 hs3671; omega)
    have l3684 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3671; omega) (by clear * - hs3671; omega)
    have A3685 := loc2t (s 4 + q)
    have w3686 := Wc (s 4) (s 4 + q) (by ring)
    have w3687 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3688 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3685 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3671; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 p5 g5 w3686 hR; omega); (next => clear * - j5 p5 g5 w3686 hR; omega); (next => clear * - j0 j1 j2 j3 j6 k2 p1 p2 p3 p4 p6 g1 g3 g6 w3669 w3670 l3683 l3684 w3686 w3687 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3686 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3686 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3686 hR; omega); (next => clear * - j5 j6 j7 j9 p4 p5 p6 p7 p9 p0 g5 g6 g7 g9 w3670 l3684 w3686 w3687 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k8 p4 p5 p6 p7 p8 g5 g6 g7 w3669 w3670 l3683 l3684 w3686 w3687 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k8 p4 p5 p6 p7 p8 p0 g5 g6 g7 w3669 w3670 l3683 l3684 w3686 w3687 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k8 k9 p5 p6 p7 p8 p9 p0 g5 g6 g7 w3669 l3683 w3686 hR; omega)
    clear A3685
    have l3689 := L4 (0) (s 4 + q) (by clear * - hs3688; omega) (by clear * - hs3688; omega)
    have l3690 := L4 (0) (s 4 + q - 1) (by clear * - hs3688; omega) (by clear * - hs3688; omega)
    have A3691 := loc2t (s 1 + q)
    have w3692 := Wc (s 1) (s 1 + q) (by ring)
    have w3693 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3694 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs3671 hs3688; omega
    clear A3691
    have l3695 := L4 (0) (s 1 + q) (by clear * - hs3694; omega) (by clear * - hs3694; omega)
    have l3696 := L4 (0) (s 1 + q - 1) (by clear * - hs3694; omega) (by clear * - hs3694; omega)
    have A3697 := loc2t (s 2 + q)
    have w3698 := Wc (s 2) (s 2 + q) (by ring)
    have w3699 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3700 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs3671 hs3688; omega
    clear A3697
    have l3701 := L4 (0) (s 2 + q) (by clear * - hs3700; omega) (by clear * - hs3700; omega)
    have l3702 := L4 (0) (s 2 + q - 1) (by clear * - hs3700; omega) (by clear * - hs3700; omega)
    have A3703 := loc2t (s 3 + q)
    have w3704 := Wc (s 3) (s 3 + q) (by ring)
    have w3705 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3706 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs3671 hs3688; omega
    clear A3703
    have l3707 := L4 (0) (s 3 + q) (by clear * - hs3706; omega) (by clear * - hs3706; omega)
    have l3708 := L4 (0) (s 3 + q - 1) (by clear * - hs3706; omega) (by clear * - hs3706; omega)
    have A3709 := loc2t (s 6 + q)
    have w3710 := Wc (s 6) (s 6 + q) (by ring)
    have w3711 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3709 (by clear * - hA m5 hs3671 hs3688; omega) (by clear * - m6 m7 m8 m9 hlast hs3671; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j5 p1 p5 p6 g1 g5 w3692 l3695 w3711 hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w3692 l3695 w3711 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3692 l3695 w3710 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 g3 g5 g6 w3687 l3690 w3710 hR; omega); (next => clear * - j3 j5 p3 p4 p5 p6 g3 g5 w3687 l3690 w3711 hR; omega); (next => clear * - j3 j5 p3 p4 p5 p6 g3 g5 w3687 l3690 w3711 hR; omega); (next => clear * - j5 j6 p4 p5 p6 g5 g6 w3687 l3690 w3710 hR; omega))
theorem sub1016570 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016560 : s 0 + q = (s 2 + 0 * K))
    (hs1016567 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016558 := Wc (s 0) (s 0 + q) (by ring)
  have w1016559 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016561 := L2 (0) (s 0 + q) (by clear * - hs1016560; omega) (by clear * - m2 hs1016560; omega)
  have l1016562 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1016560; omega) (by clear * - hs1016560; omega)
  have w1016565 := Wc (s 2 - q) (s 2) (by ring)
  have w1016566 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1016568 := L0 (0) (s 2 - q) (by clear * - hs1016560; omega) (by clear * - m0 hs1016560; omega)
  have l1016569 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1016560; omega) (by clear * - hs1016560; omega)
  have A1016571 := loc2t (s 9 + q)
  have w1016572 := Wc (s 9) (s 9 + q) (by ring)
  have w1016573 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1016574 : s 9 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016571 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs1016560; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1016573 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 w1016572 w1016573 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 k8 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 w1016558 l1016561 w1016572 w1016573 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1016571
  rcases hs1016574 with hs1016574 | hs1016574
  ·
    have l1016575 := L1 (1) (s 9 + q) (by clear * - hs1016574; omega) (by clear * - m1 hs1016574; omega)
    have l1016576 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1016574; omega) (by clear * - hs1016574; omega)
    have A1016577 := loc2u (s 1 - q)
    have w1016578 := Wc (s 1 - q) (s 1) (by ring)
    have w1016579 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1016580 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1016574; omega
    clear A1016577
    have l1016581 := L9 (-1) (s 1 - q) (by clear * - hs1016574; omega) (by clear * - m9 hlast hs1016574; omega)
    have l1016582 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1016580; omega) (by clear * - hs1016574; omega)
    have A1016583 := loc2t (s 5 + q)
    have w1016584 := Wc (s 5) (s 5 + q) (by ring)
    have w1016585 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1016586 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_12_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016583 (by clear * - hq1 hq2; omega) (by clear * - m5 m6 m7 m8 hs1016574; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w1016585 hR; omega); (next => clear * - j5 g5 w1016585 hR; omega); (next => clear * - j5 j6 p6 g5 g6 w1016585 hR; omega); (next => clear * - j5 j6 p6 g5 g6 w1016585 hR; omega); (next => clear * - j5 j6 j7 p6 p7 g5 g6 g7 w1016585 hR; omega); (next => clear * - j5 j6 j7 p6 p7 g5 g6 g7 w1016585 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 k8 p6 p7 p8 p9 p0 g6 g7 w1016573 l1016576 w1016584 hR; omega); (next => clear * - j0 j6 j7 j8 k8 p6 p7 p8 p9 p0 g6 g7 w1016573 l1016576 w1016584 hR; omega); (next => clear * - j1 j5 p1 p0 g1 g5 w1016559 l1016562 w1016584 w1016585 hR; omega); (next => clear * - hR; omega)
    clear A1016583
    rcases hs1016586 with hs1016586 | hs1016586
    ·
      have l1016587 := L8 (0) (s 5 + q) (by clear * - hs1016586; omega) (by clear * - hs1016586; omega)
      have l1016588 := L8 (0) (s 5 + q - 1) (by clear * - hs1016586; omega) (by clear * - hs1016586; omega)
      have A1016589 := loc2t (s 1 + q)
      have w1016590 := Wc (s 1) (s 1 + q) (by ring)
      have w1016591 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1016592 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016589 (by clear * - hA m1 m2 m3 m4 hs1016580 hs1016586; omega) (by clear * - m1 m2 m3 m4 hs1016586; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 k8 p1 p6 p7 p8 g5 g6 g7 w1016559 l1016562 w1016585 l1016588 w1016590 w1016591 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p1 p6 p9 g5 g6 w1016573 l1016576 w1016585 l1016588 w1016591 hR; omega); (next => clear * - j5 j6 p1 p6 p9 g5 g6 w1016573 l1016576 w1016585 l1016588 w1016591 hR; omega); (next => clear * - j6 j7 p1 p6 p7 p9 g6 g7 w1016573 l1016576 w1016584 l1016587 w1016591 hR; omega); (next => clear * - j6 j7 p1 p6 p7 p9 g6 g7 w1016573 l1016576 w1016584 l1016587 w1016591 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k8 p6 p7 p8 p9 g5 g6 g7 w1016559 l1016562 w1016573 l1016576 w1016585 l1016588 w1016590 hR; omega)
      clear A1016589
      have l1016593 := L6 (0) (s 1 + q) (by clear * - hs1016592; omega) (by clear * - m6 hs1016592; omega)
      have l1016594 := L5 (0) (s 1 + q - 1) (by clear * - hA m1 m2 m3 m4 hs1016580 hs1016586; omega) (by clear * - hs1016592; omega)
      have A1016595 := loc2t (s 2 + q)
      have w1016596 := Wc (s 2) (s 2 + q) (by ring)
      have w1016597 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1016598 : s 2 + q = (s 8 + 0 * K) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016595 (by clear * - m1 hs1016592; omega) (by clear * - m2 m3 m4 hs1016586; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 g3 g5 g6 w1016558 w1016559 l1016561 l1016562 w1016590 l1016593 w1016596 hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w1016590 l1016593 w1016596 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1016558 l1016561 w1016590 l1016593 w1016596 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p2 g1 g5 w1016585 l1016588 w1016591 l1016594 w1016597 hR; omega)
      clear A1016595
      have l1016599 := L8 (0) (s 2 + q) (by clear * - hs1016598; omega) (by clear * - m2 m3 m4 hs1016586; omega)
      have l1016600 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs1016598; omega) (by clear * - hs1016598; omega)
      have A1016601 := loc2t (s 3 + q)
      have w1016602 := Wc (s 3) (s 3 + q) (by ring)
      have w1016603 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1016604 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - m2 m3 m4 hs1016586 hs1016598; omega
      clear A1016601
      have l1016605 := L8 (0) (s 3 + q) (by clear * - hs1016604; omega) (by clear * - hs1016604; omega)
      have l1016606 := L8 (0) (s 3 + q - 1) (by clear * - hs1016604; omega) (by clear * - hs1016604; omega)
      have A1016607 := loc2t (s 4 + q)
      have w1016608 := Wc (s 4) (s 4 + q) (by ring)
      have w1016609 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1016610 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - m2 m3 m4 hs1016586 hs1016598; omega
      clear A1016607
      have l1016611 := L8 (0) (s 4 + q) (by clear * - hs1016610; omega) (by clear * - hs1016610; omega)
      have l1016612 := L8 (0) (s 4 + q - 1) (by clear * - hs1016610; omega) (by clear * - hs1016610; omega)
      have A1016613 := loc2t (s 6 + q)
      have w1016614 := Wc (s 6) (s 6 + q) (by ring)
      have w1016615 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016613 (by clear * - hA hs1016560 hs1016574 hs1016592 hs1016598 hs1016604; omega) (by clear * - m6 m7 hs1016574 hs1016604; omega); clear * - j3 j5 j6 p3 p6 g3 g5 g6 w1016558 l1016561 w1016585 l1016588 w1016602 l1016605 w1016614 hR; omega)
    ·
      have l1016616 := L0 (1) (s 5 + q) (by clear * - hs1016586; omega) (by clear * - hs1016586; omega)
      have l1016617 := L0 (1) (s 5 + q - 1) (by clear * - hs1016586; omega) (by clear * - hs1016586; omega)
      have A1016618 := loc2t (s 6 + q)
      have w1016619 := Wc (s 6) (s 6 + q) (by ring)
      have w1016620 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016618 (by clear * - m5 hs1016586; omega) (by clear * - m6 m7 m8 hs1016574; omega); clear * - j5 j6 p6 g5 g6 w1016585 l1016617 w1016619 hR; omega)
  ·
    have l1016621 := L1 (1) (s 9 + q) (by clear * - hs1016574; omega) (by clear * - hs1016574; omega)
    have l1016622 := L1 (1) (s 9 + q - 1) (by clear * - hs1016574; omega) (by clear * - hs1016574; omega)
    have A1016623 := loc2u (s 0 - q)
    have w1016624 := Wc (s 0 - q) (s 0) (by ring)
    have w1016625 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1016626 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_6_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016623 (by clear * - hq1 hs1016560; omega) (by clear * - m0 hs1016574; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 k8 p3 p4 p5 p6 p7 p8 p9 g3 g5 g6 g7 w1016558 w1016559 l1016561 l1016562 w1016573 l1016622 w1016625 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1016559 l1016562 w1016624 w1016625 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1016624 w1016625 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 k8 p5 p6 p7 p8 p9 g5 g6 g7 w1016559 l1016562 w1016573 l1016622 w1016624 w1016625 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1016624 w1016625 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w1016624 w1016625 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1016624 w1016625 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 g3 g5 g6 w1016558 l1016561 w1016624 w1016625 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 p3 p4 p5 p6 p7 g3 g5 g6 g7 w1016558 l1016561 w1016624 w1016625 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 p3 p4 p5 p6 p7 g3 g5 g6 g7 w1016558 l1016561 w1016624 w1016625 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 k8 p3 p4 p5 p6 p7 p8 g3 g5 g6 g7 w1016558 l1016561 w1016624 w1016625 hR; omega)
    clear A1016623
    rcases hs1016626 with hs1016626 | hs1016626
    ·
      have l1016627 := L4 (-1) (s 0 - q) (by clear * - hs1016626; omega) (by clear * - m4 hs1016626; omega)
      have l1016628 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs1016626; omega) (by clear * - hs1016626; omega)
      have A1016629 := loc2t (s 4 + q)
      have w1016630 := Wc (s 4) (s 4 + q) (by ring)
      have w1016631 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1016632 : s 4 + q = (s 0 + 1 * K) := by clear * - hs1016626; omega
      clear A1016629
      have l1016633 := L0 (1) (s 4 + q) (by clear * - hs1016626; omega) (by clear * - m0 hs1016626; omega)
      have l1016634 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs1016632; omega) (by clear * - hs1016626; omega)
      have A1016635 := loc2t (s 7 + q)
      have w1016636 := Wc (s 7) (s 7 + q) (by ring)
      have w1016637 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1016638 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016635 (by clear * - m4 m5 m6 hs1016626; omega) (by clear * - m7 m8 hs1016574; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1016624 l1016627 w1016637 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1016624 l1016627 w1016637 hR; omega); (next => clear * - hR; omega)
      clear A1016635
      have l1016639 := L1 (1) (s 7 + q) (by clear * - hs1016638; omega) (by clear * - hs1016638; omega)
      have l1016640 := L1 (1) (s 7 + q - 1) (by clear * - hs1016638; omega) (by clear * - hs1016638; omega)
      have A1016641 := loc2t (s 2 + q)
      have w1016642 := Wc (s 2) (s 2 + q) (by ring)
      have w1016643 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016641 (by clear * - hA m4 m5 m6 m7 m8 hs1016560 hs1016574 hs1016632; omega) (by clear * - m2 m3 hs1016632; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p2 p5 p6 p7 g5 g6 w1016637 l1016640 w1016643 hR; omega); (next => clear * - j1 j5 p1 p2 p5 g1 g5 w1016558 l1016561 w1016642 w1016643 hR; omega); (next => clear * - j6 j7 p2 p6 p7 g6 g7 w1016636 l1016639 w1016643 hR; omega); (next => clear * - j1 j6 p1 p2 p6 g1 g6 w1016558 l1016561 w1016642 w1016643 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1016558 l1016561 w1016624 l1016627 w1016642 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1016558 l1016561 w1016624 l1016627 w1016642 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 p3 p4 p5 p6 p7 g3 g5 g6 g7 w1016558 w1016559 l1016561 l1016562 w1016636 l1016639 w1016642 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 p3 p4 p5 p6 p7 p9 g3 g5 g6 g7 w1016558 w1016559 l1016561 l1016562 w1016573 l1016622 w1016636 l1016639 w1016642 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 p3 p4 p5 p6 p7 p9 g3 g5 g6 g7 w1016558 w1016559 l1016561 l1016562 w1016573 l1016622 w1016636 l1016639 w1016642 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p7 p0 g3 g5 g6 w1016558 w1016559 l1016561 l1016562 w1016637 l1016640 w1016642 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p7 p0 g3 g5 g6 w1016558 w1016559 l1016561 l1016562 w1016637 l1016640 w1016642 hR; omega))
    ·
      have l1016644 := L8 (-1) (s 0 - q) (by clear * - hs1016626; omega) (by clear * - m0 hs1016574; omega)
      have l1016645 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1016626; omega) (by clear * - hs1016626; omega)
      have A1016646 := loc2t (s 2 + q)
      have w1016647 := Wc (s 2) (s 2 + q) (by ring)
      have w1016648 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1016649 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016646 (by clear * - hA m2 m3 m4 m5 m6 m7 hs1016560 hs1016626; omega) (by clear * - m2 m3 m4 m5 m6 m7 hs1016626; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 p3 p4 p5 p6 p7 p0 g3 g5 g6 g7 w1016558 l1016561 w1016625 l1016645 w1016647 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 p3 p4 p5 p6 p7 p0 g3 g5 g6 g7 w1016558 l1016561 w1016625 l1016645 w1016647 hR; omega)
      clear A1016646
      have l1016650 := L8 (0) (s 2 + q) (by clear * - hs1016649; omega) (by clear * - hs1016649; omega)
      have l1016651 := L8 (0) (s 2 + q - 1) (by clear * - hs1016649; omega) (by clear * - hs1016649; omega)
      have A1016652 := loc2t (s 4 + q)
      have w1016653 := Wc (s 4) (s 4 + q) (by ring)
      have w1016654 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016652 (by clear * - m2 m3 hs1016649; omega) (by clear * - m4 m5 m6 m7 hs1016626; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 j7 p5 p6 p7 p9 g5 g6 g7 w1016559 l1016562 w1016573 l1016622 w1016625 l1016645 w1016653 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p0 g5 g6 g7 w1016625 l1016645 w1016653 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p0 g5 g6 g7 w1016625 l1016645 w1016653 hR; omega))

theorem sub1016563 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016560 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016558 := Wc (s 0) (s 0 + q) (by ring)
  have w1016559 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016561 := L2 (0) (s 0 + q) (by clear * - hs1016560; omega) (by clear * - m2 hs1016560; omega)
  have l1016562 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1016560; omega) (by clear * - hs1016560; omega)
  have A1016564 := loc2u (s 2 - q)
  have w1016565 := Wc (s 2 - q) (s 2) (by ring)
  have w1016566 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs1016567 : s 2 - q = (s 0 + 0 * K) := by clear * - hs1016560; omega
  clear A1016564
  have l1016568 := L0 (0) (s 2 - q) (by clear * - hs1016560; omega) (by clear * - m0 hs1016560; omega)
  have l1016569 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1016560; omega) (by clear * - hs1016560; omega)
  exact sub1016570 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016560 hs1016567

theorem sub1016556 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1016557 := loc2t (s 0 + q)
  have w1016558 := Wc (s 0) (s 0 + q) (by ring)
  have w1016559 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1016560 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016557 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 g9 w1016559 hR; omega); (next => clear * - j1 p1 g1 w1016558 hR; omega); (next => clear * - j1 p1 g1 w1016558 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k8 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 g9 w1016558 w1016559 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1016558 w1016559 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1016558 w1016559 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k8 p5 p6 p7 p8 p9 p0 g5 g6 g7 g9 w1016558 w1016559 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1016558 w1016559 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w1016558 w1016559 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w1016558 w1016559 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w1016558 w1016559 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 g7 w1016558 w1016559 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 g7 w1016558 w1016559 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g6 g7 w1016558 w1016559 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g6 g7 w1016558 w1016559 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 g9 w1016558 hR; omega)
  clear A1016557
  rcases hs1016560 with hs1016560 | hs1016560 | hs1016560
  ·
    have l1016561 := L2 (0) (s 0 + q) (by clear * - hs1016560; omega) (by clear * - m2 hs1016560; omega)
    have l1016562 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1016560; omega) (by clear * - hs1016560; omega)
    exact sub1016563 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016560
  ·
    have l1016655 := L4 (0) (s 0 + q) (by clear * - hs1016560; omega) (by clear * - m4 hs1016560; omega)
    have l1016656 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1016560; omega) (by clear * - hs1016560; omega)
    have A1016657 := loc2t (s 4 + q)
    have w1016658 := Wc (s 4) (s 4 + q) (by ring)
    have w1016659 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1016660 : s 4 + q = (s 8 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016657 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1016560; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k8 p4 p5 p6 p7 p8 p9 p0 g5 g6 g7 g9 w1016558 w1016559 l1016655 l1016656 w1016659 hR; omega); (next => clear * - j5 p5 g5 w1016658 hR; omega); (next => clear * - j5 p5 g5 w1016658 hR; omega); (next => clear * - j0 j1 j2 j3 j6 k2 p1 p2 p3 p4 p6 g1 g3 g6 w1016558 w1016559 l1016655 l1016656 w1016658 w1016659 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1016658 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1016658 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1016658 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 k8 p4 p5 p6 p7 p8 g5 g6 g7 w1016558 w1016559 l1016655 l1016656 w1016658 w1016659 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k8 p4 p5 p6 p7 p8 p0 g5 g6 g7 w1016558 w1016559 l1016655 l1016656 w1016658 w1016659 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k8 p5 p6 p7 p8 p9 p0 g5 g6 g7 g9 w1016558 l1016655 w1016658 hR; omega)
    clear A1016657
    have l1016661 := L8 (0) (s 4 + q) (by clear * - hs1016660; omega) (by clear * - m8 hs1016660; omega)
    have l1016662 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1016660; omega) (by clear * - hs1016660; omega)
    have A1016663 := loc2t (s 8 + q)
    have w1016664 := Wc (s 8) (s 8 + q) (by ring)
    have w1016665 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1016666 : s 8 + q = (s 2 + 1 * K) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016663 (by clear * - hA m4 m5 m6 m7 hs1016560 hs1016660; omega) (by clear * - m8 m9 hlast hs1016560; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w1016558 l1016655 w1016665 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w1016558 l1016655 w1016665 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w1016658 l1016661 w1016664 w1016665 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w1016658 l1016661 w1016664 w1016665 hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 g5 g6 g7 w1016658 w1016659 l1016661 l1016662 w1016664 hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 g5 g6 g7 w1016658 w1016659 l1016661 l1016662 w1016664 hR; omega)
    clear A1016663
    have l1016667 := L2 (1) (s 8 + q) (by clear * - hs1016666; omega) (by clear * - m2 hs1016666; omega)
    have l1016668 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs1016666; omega) (by clear * - hs1016666; omega)
    have A1016669 := loc2t (s 1 + q)
    have w1016670 := Wc (s 1) (s 1 + q) (by ring)
    have w1016671 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1016672 : s 1 + q = (s 6 + 0 * K) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016669 (by clear * - m0 hs1016560; omega) (by clear * - m1 m2 m3 hs1016660; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w1016665 l1016668 w1016670 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1016665 l1016668 w1016670 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1016665 l1016668 w1016670 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p1 p5 p6 g5 g6 w1016558 l1016655 w1016671 hR; omega); (next => clear * - j5 j6 p1 p5 p6 g5 g6 w1016558 l1016655 w1016671 hR; omega); (next => clear * - j5 j6 j7 p1 p5 p6 p7 g5 g6 g7 w1016558 l1016655 w1016671 hR; omega)
    clear A1016669
    have l1016673 := L6 (0) (s 1 + q) (by clear * - hs1016672; omega) (by clear * - m6 hs1016672; omega)
    have l1016674 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs1016672; omega) (by clear * - hs1016672; omega)
    have A1016675 := loc2t (s 2 + q)
    have w1016676 := Wc (s 2) (s 2 + q) (by ring)
    have w1016677 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016675 (by clear * - m1 hs1016672; omega) (by clear * - hq1 hs1016666; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w1016658 l1016661 w1016664 l1016667 w1016676 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1016658 l1016661 w1016664 l1016667 w1016676 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1016658 l1016661 w1016664 l1016667 w1016676 hR; omega))
  ·
    have l1016678 := L8 (0) (s 0 + q) (by clear * - hs1016560; omega) (by clear * - m8 hs1016560; omega)
    have l1016679 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1016560; omega) (by clear * - hs1016560; omega)
    have A1016680 := loc2t (s 4 + q)
    have w1016681 := Wc (s 4) (s 4 + q) (by ring)
    have w1016682 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1016683 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016680 (by clear * - m0 m1 m2 m3 hs1016560; omega) (by clear * - hq1 m4 m5 m6 m7 hs1016560; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p0 g5 g6 g7 w1016559 l1016679 w1016681 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p0 g5 g6 g7 w1016559 l1016679 w1016681 hR; omega)
    clear A1016680
    have l1016684 := L8 (0) (s 4 + q) (by clear * - hs1016683; omega) (by clear * - hs1016683; omega)
    have l1016685 := L8 (0) (s 4 + q - 1) (by clear * - hs1016683; omega) (by clear * - hs1016683; omega)
    have A1016686 := loc2t (s 1 + q)
    have w1016687 := Wc (s 1) (s 1 + q) (by ring)
    have w1016688 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1016689 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by clear * - m0 m1 m2 m3 hs1016560 hs1016683; omega
    clear A1016686
    have l1016690 := L8 (0) (s 1 + q) (by clear * - hs1016689; omega) (by clear * - hs1016689; omega)
    have l1016691 := L8 (0) (s 1 + q - 1) (by clear * - hs1016689; omega) (by clear * - hs1016689; omega)
    have A1016692 := loc2t (s 2 + q)
    have w1016693 := Wc (s 2) (s 2 + q) (by ring)
    have w1016694 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1016695 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 hs1016683 hs1016689; omega
    clear A1016692
    have l1016696 := L8 (0) (s 2 + q) (by clear * - hs1016695; omega) (by clear * - hs1016695; omega)
    have l1016697 := L8 (0) (s 2 + q - 1) (by clear * - hs1016695; omega) (by clear * - hs1016695; omega)
    have A1016698 := loc2t (s 3 + q)
    have w1016699 := Wc (s 3) (s 3 + q) (by ring)
    have w1016700 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1016701 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 hs1016683 hs1016689; omega
    clear A1016698
    have l1016702 := L8 (0) (s 3 + q) (by clear * - hs1016701; omega) (by clear * - hs1016701; omega)
    have l1016703 := L8 (0) (s 3 + q - 1) (by clear * - hs1016701; omega) (by clear * - hs1016701; omega)
    have A1016704 := loc2t (s 5 + q)
    have w1016705 := Wc (s 5) (s 5 + q) (by ring)
    have w1016706 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1016707 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016704 (by clear * - m1 m2 m3 m4 hs1016689; omega) (by clear * - hq1 m5 m6 m7 hs1016560; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 p0 g6 g7 w1016559 l1016679 w1016705 hR; omega); (next => clear * - j6 j7 p6 p7 p0 g6 g7 w1016559 l1016679 w1016705 hR; omega)
    clear A1016704
    have l1016708 := L8 (0) (s 5 + q) (by clear * - hs1016707; omega) (by clear * - hs1016707; omega)
    have l1016709 := L8 (0) (s 5 + q - 1) (by clear * - hs1016707; omega) (by clear * - hs1016707; omega)
    have A1016710 := loc2t (s 6 + q)
    have w1016711 := Wc (s 6) (s 6 + q) (by ring)
    have w1016712 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1016713 : s 6 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016710 (by clear * - m1 m2 m3 m4 m5 hs1016689; omega) (by clear * - hq1 m6 m7 hs1016560; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w1016681 l1016684 w1016711 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p7 p0 g6 g7 w1016559 l1016679 w1016712 hR; omega)
    clear A1016710
    have l1016714 := L9 (0) (s 6 + q) (by clear * - hs1016713; omega) (by clear * - hq1 m6 m7 hs1016560; omega)
    have l1016715 := L8 (0) (s 6 + q - 1) (by clear * - m1 m2 m3 m4 m5 hs1016689; omega) (by clear * - hs1016713; omega)
    have A1016716 := loc2t (s 7 + q)
    have w1016717 := Wc (s 7) (s 7 + q) (by ring)
    have w1016718 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1016719 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by clear * - hq1 m6 m7 hs1016560 hs1016713; omega
    clear A1016716
    have l1016720 := L9 (0) (s 7 + q) (by clear * - hs1016719; omega) (by clear * - hs1016719; omega)
    have l1016721 := L9 (0) (s 7 + q - 1) (by clear * - hs1016719; omega) (by clear * - hs1016719; omega)
    have A1016722 := loc2t (s 8 + q)
    have w1016723 := Wc (s 8) (s 8 + q) (by ring)
    have w1016724 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016722 (by clear * - m7 hs1016719; omega) (by clear * - hq1 hs1016560; omega); clear * - j5 j6 p5 p6 g5 g6 w1016681 l1016684 w1016711 l1016714 w1016723 hR; omega)
theorem sub2008261 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2008262 := loc2t (s 0 + q)
  have w2008263 := Wc (s 0) (s 0 + q) (by ring)
  have w2008264 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2008265 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008262 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 g8 w2008264 hR; omega); (next => clear * - j1 p1 g1 w2008263 hR; omega); (next => clear * - j1 p1 g1 w2008263 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k9 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 g8 w2008263 w2008264 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2008263 w2008264 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2008263 w2008264 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 w2008263 w2008264 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2008263 w2008264 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w2008263 w2008264 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w2008263 w2008264 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w2008263 w2008264 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 g7 w2008263 w2008264 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 g7 w2008263 w2008264 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g6 g7 g8 w2008263 w2008264 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g6 g7 g8 w2008263 w2008264 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g6 g7 g8 w2008263 w2008264 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 g8 w2008263 hR; omega)
  clear A2008262
  rcases hs2008265 with hs2008265 | hs2008265
  ·
    have l2008266 := L2 (0) (s 0 + q) (by clear * - hs2008265; omega) (by clear * - m2 hs2008265; omega)
    have l2008267 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2008265; omega) (by clear * - hs2008265; omega)
    have A2008268 := loc2u (s 0 - q)
    have w2008269 := Wc (s 0 - q) (s 0) (by ring)
    have w2008270 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2008271 : s 0 - q = (s 4 - 1 * K) := by have hR := rU_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008268 (by clear * - hq1 hs2008265; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k9 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 g8 w2008263 l2008266 w2008270 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2008269 w2008270 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2008269 w2008270 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 w2008269 w2008270 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2008269 w2008270 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w2008269 w2008270 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w2008269 w2008270 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 g3 g5 g6 w2008263 l2008266 w2008269 w2008270 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 p3 p4 p5 p6 p7 g3 g5 g6 g7 w2008263 l2008266 w2008269 w2008270 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 p3 p4 p5 p6 p7 g3 g5 g6 g7 w2008263 l2008266 w2008269 w2008270 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 p3 p4 p5 p6 p7 p8 g3 g5 g6 g7 g8 w2008263 l2008266 w2008269 w2008270 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 p3 p4 p5 p6 p7 p8 g3 g5 g6 g7 g8 w2008263 l2008266 w2008269 w2008270 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 p3 p4 p5 p6 p7 p8 p0 g3 g5 g6 g7 g8 w2008263 l2008266 w2008269 w2008270 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k9 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 g8 w2008263 l2008266 w2008269 hR; omega)
    clear A2008268
    have l2008272 := L4 (-1) (s 0 - q) (by clear * - hs2008271; omega) (by clear * - m4 hs2008271; omega)
    have l2008273 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs2008271; omega) (by clear * - hs2008271; omega)
    have A2008274 := loc2t (s 2 + q)
    have w2008275 := Wc (s 2) (s 2 + q) (by ring)
    have w2008276 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2008277 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008274 (by clear * - hA m4 m5 m6 m7 m8 m9 hlast hs2008265 hs2008271; omega) (by clear * - hq1 hs2008265; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k9 p2 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 w2008264 l2008267 w2008269 l2008272 w2008276 hR; omega); (next => clear * - j1 j5 p1 p2 p5 g1 g5 w2008263 l2008266 w2008275 w2008276 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p2 p6 g1 g6 w2008263 l2008266 w2008275 w2008276 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2008263 l2008266 w2008269 l2008272 w2008275 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w2008263 l2008266 w2008269 l2008272 w2008275 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w2008263 l2008266 w2008269 l2008272 w2008275 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w2008263 l2008266 w2008269 l2008272 w2008275 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w2008263 l2008266 w2008269 l2008272 w2008275 hR; omega); (next => clear * - j5 j6 j7 j8 p2 p5 p6 p7 p8 p0 g5 g6 g7 g8 w2008263 w2008264 l2008266 l2008267 w2008269 l2008272 w2008275 w2008276 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 w2008263 l2008266 w2008269 l2008272 w2008275 hR; omega)
    clear A2008274
    have l2008278 := L5 (0) (s 2 + q) (by clear * - hs2008277; omega) (by clear * - hs2008277; omega)
    have l2008279 := L5 (0) (s 2 + q - 1) (by clear * - hs2008277; omega) (by clear * - hs2008277; omega)
    have A2008280 := loc2t (s 4 + q)
    have w2008281 := Wc (s 4) (s 4 + q) (by ring)
    have w2008282 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2008283 : s 4 + q = (s 0 + 1 * K) := by clear * - hs2008271; omega
    clear A2008280
    have l2008284 := L0 (1) (s 4 + q) (by clear * - hs2008271; omega) (by clear * - m0 hs2008271; omega)
    have l2008285 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs2008271; omega) (by clear * - hs2008271; omega)
    have A2008286 := loc2t (s 7 + q)
    have w2008287 := Wc (s 7) (s 7 + q) (by ring)
    have w2008288 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008286 (by clear * - m4 m6 hs2008271 hs2008277; omega) (by clear * - m7 m8 m9 hlast hs2008265; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2008269 l2008272 w2008288 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2008269 l2008272 w2008288 hR; omega); (next => clear * - j6 j7 p2 p6 p7 g6 g7 w2008276 l2008279 w2008287 hR; omega))
  ·
    have l2008289 := L4 (0) (s 0 + q) (by clear * - hs2008265; omega) (by clear * - m4 hs2008265; omega)
    have l2008290 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2008265; omega) (by clear * - hs2008265; omega)
    have A2008291 := loc2t (s 4 + q)
    have w2008292 := Wc (s 4) (s 4 + q) (by ring)
    have w2008293 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008291 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2008265; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k9 p4 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 w2008263 w2008264 l2008289 l2008290 w2008293 hR; omega); (next => clear * - j5 p5 g5 w2008292 hR; omega); (next => clear * - j5 p5 g5 w2008292 hR; omega); (next => clear * - j0 j1 j2 j3 j6 k2 p1 p2 p3 p4 p6 g1 g3 g6 w2008263 w2008264 l2008289 l2008290 w2008292 w2008293 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2008292 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w2008292 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w2008292 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w2008292 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w2008292 hR; omega); (next => clear * - j5 j6 j7 j8 p4 p5 p6 p7 p8 p0 g5 g6 g7 g8 w2008264 l2008290 w2008292 w2008293 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 w2008263 l2008289 w2008292 hR; omega))
theorem sub3007715 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3007716 := loc2t (s 0 + q)
  have w3007717 := Wc (s 0) (s 0 + q) (by ring)
  have w3007718 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3007719 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007716 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 g8 g9 w3007718 hR; omega); (next => clear * - j1 p1 g1 w3007717 hR; omega); (next => clear * - j1 p1 g1 w3007717 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 g8 g9 w3007717 w3007718 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007717 w3007718 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007717 w3007718 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 j8 j9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 g9 w3007718 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3007717 w3007718 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3007717 w3007718 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w3007717 w3007718 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w3007717 w3007718 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 g7 w3007717 w3007718 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 g7 w3007717 w3007718 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g6 g7 g8 w3007717 w3007718 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g6 g7 g8 w3007717 w3007718 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g6 g7 g8 w3007717 w3007718 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 g8 g9 w3007717 hR; omega)
  clear A3007716
  rcases hs3007719 with hs3007719 | hs3007719
  ·
    have l3007720 := L2 (0) (s 0 + q) (by clear * - hs3007719; omega) (by clear * - m2 hs3007719; omega)
    have l3007721 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3007719; omega) (by clear * - hs3007719; omega)
    have A3007722 := loc2t (s 2 + q)
    have w3007723 := Wc (s 2) (s 2 + q) (by ring)
    have w3007724 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3007725 : s 2 + q = (s 4 + 0 * K) := by have hR := rT_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007722 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3007719; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 g8 g9 w3007717 w3007718 l3007720 l3007721 w3007724 hR; omega); (next => clear * - j3 p3 g3 w3007723 hR; omega); (next => clear * - j3 p3 g3 w3007723 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 j8 j9 p2 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 g9 w3007718 l3007721 w3007724 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p2 p3 p4 p5 g3 g5 w3007717 w3007718 l3007720 l3007721 w3007723 w3007724 hR; omega); (next => clear * - j6 j7 j8 j9 p2 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3007718 l3007721 w3007724 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p2 p3 p4 p5 p6 g3 g5 g6 w3007717 w3007718 l3007720 l3007721 w3007723 w3007724 hR; omega); (next => clear * - j0 j3 j4 j5 j6 k4 p2 p3 p4 p5 p6 g3 g5 g6 w3007717 w3007718 l3007720 l3007721 w3007723 w3007724 hR; omega); (next => clear * - j2 j7 p7 g2 g7 w3007723 w3007724 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 p2 p3 p4 p5 p6 p7 g3 g5 g6 g7 w3007717 w3007718 l3007720 l3007721 w3007723 w3007724 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 p2 p3 p4 p5 p6 p7 p8 g3 g5 g6 g7 g8 w3007717 w3007718 l3007720 l3007721 w3007723 w3007724 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 p2 p3 p4 p5 p6 p7 p8 g3 g5 g6 g7 g8 w3007717 w3007718 l3007720 l3007721 w3007723 w3007724 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k4 p2 p3 p4 p5 p6 p7 p8 p0 g3 g5 g6 g7 g8 w3007717 w3007718 l3007720 l3007721 w3007723 w3007724 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 g8 g9 w3007717 l3007720 w3007723 hR; omega)
    clear A3007722
    have l3007726 := L4 (0) (s 2 + q) (by clear * - hs3007725; omega) (by clear * - m4 hs3007725; omega)
    have l3007727 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs3007725; omega) (by clear * - hs3007725; omega)
    have A3007728 := loc2t (s 1 + q)
    have w3007729 := Wc (s 1) (s 1 + q) (by ring)
    have w3007730 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3007731 : s 1 + q = (s 3 + 0 * K) := by have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007728 (by clear * - m0 hs3007719; omega) (by clear * - m1 hs3007725; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 j7 j8 j9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 g9 w3007718 l3007721 w3007723 l3007726 w3007729 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j5 j6 j7 j8 j9 k2 p1 p2 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 g9 w3007718 l3007721 w3007723 w3007724 l3007726 l3007727 w3007730 hR; omega)
    clear A3007728
    have l3007732 := L3 (0) (s 1 + q) (by clear * - hs3007731; omega) (by clear * - m1 hs3007725; omega)
    have l3007733 := L2 (0) (s 1 + q - 1) (by clear * - m0 hs3007719; omega) (by clear * - hs3007731; omega)
    have A3007734 := loc2t (s 3 + q)
    have w3007735 := Wc (s 3) (s 3 + q) (by ring)
    have w3007736 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_10_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007734 (by clear * - m2 hs3007725; omega) (by clear * - hq1 hs3007731; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 j8 j9 p2 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 g9 w3007718 l3007721 w3007724 l3007727 w3007735 hR; omega); (next => clear * - j6 j7 j8 j9 p2 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3007718 l3007721 w3007724 l3007727 w3007735 hR; omega); (next => clear * - j6 j7 j8 j9 p2 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3007718 l3007721 w3007724 l3007727 w3007735 hR; omega); (next => clear * - j7 j8 j9 p2 p7 p8 p9 p0 g7 g8 g9 w3007718 l3007721 w3007724 l3007727 w3007735 hR; omega); (next => clear * - j5 j6 p3 p5 p6 g5 g6 w3007723 l3007726 w3007736 hR; omega); (next => clear * - j5 j6 p3 p5 p6 g5 g6 w3007723 l3007726 w3007736 hR; omega); (next => clear * - j5 j6 j7 p3 p5 p6 p7 g5 g6 g7 w3007723 l3007726 w3007736 hR; omega); (next => clear * - j5 j6 j7 p3 p5 p6 p7 g5 g6 g7 w3007723 l3007726 w3007736 hR; omega); (next => clear * - j5 j6 j7 j8 p3 p5 p6 p7 p8 g5 g6 g7 g8 w3007723 l3007726 w3007736 hR; omega); (next => clear * - j5 j6 j7 j8 p3 p5 p6 p7 p8 g5 g6 g7 g8 w3007723 l3007726 w3007736 hR; omega); (next => clear * - j5 j6 j7 j8 j9 p3 p5 p6 p7 p8 p9 g5 g6 g7 g8 g9 w3007723 l3007726 w3007736 hR; omega); (next => clear * - j0 j3 p0 g0 g3 w3007735 w3007736 hR; omega); (next => clear * - j0 j2 j5 j6 j7 j8 j9 k2 p2 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 g9 w3007718 l3007721 w3007723 w3007724 l3007726 l3007727 w3007735 hR; omega))
  ·
    have l3007737 := L4 (0) (s 0 + q) (by clear * - hs3007719; omega) (by clear * - m4 hs3007719; omega)
    have l3007738 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3007719; omega) (by clear * - hs3007719; omega)
    have A3007739 := loc2t (s 4 + q)
    have w3007740 := Wc (s 4) (s 4 + q) (by ring)
    have w3007741 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007739 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3007719; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 j8 j9 p4 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 g9 w3007718 l3007738 w3007741 hR; omega); (next => clear * - j5 p5 g5 w3007740 hR; omega); (next => clear * - j5 p5 g5 w3007740 hR; omega); (next => clear * - j0 j1 j2 j3 j6 k2 p1 p2 p3 p4 p6 g1 g3 g6 w3007717 w3007718 l3007737 l3007738 w3007740 w3007741 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3007740 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3007740 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3007740 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w3007740 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w3007740 hR; omega); (next => clear * - j5 j6 j7 j8 p4 p5 p6 p7 p8 p0 g5 g6 g7 g8 w3007718 l3007738 w3007740 w3007741 hR; omega); (next => clear * - j5 j6 j7 j8 j9 p5 p6 p7 p8 p9 g5 g6 g7 g8 g9 w3007740 hR; omega))
theorem sub3712 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3713 := loc2t (s 4 + q)
  have w3714 := Wc (s 4) (s 4 + q) (by ring)
  have w3715 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs3716 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ ((s 1 + 1 * K) < s 4 + q ∧ s 4 + q < (s 2 + 1 * K)) := by have hR := rT_10_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3713 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w3715 hR; omega); (next => clear * - j4 g4 w3715 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j6 p6 g4 g6 w3714 w3715 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3714 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3714 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3714 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w3714 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w3714 hR; omega); (next => clear * - j5 j6 j7 j8 j9 p5 p6 p7 p8 p9 g5 g6 g7 g8 g9 w3714 hR; omega); (next => clear * - j5 j6 j7 j8 j9 p5 p6 p7 p8 p9 g5 g6 g7 g8 g9 w3714 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w3714 w3715 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g5 g6 g7 g8 g9 w3714 hR; omega); (next => clear * - j0 j2 j3 j5 j6 j7 j8 j9 k2 p2 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g7 g8 g9 w3714 w3715 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3714 hR; omega); (next => clear * - j3 p3 p4 g3 w3715 hR; omega); (next => clear * - j3 p3 p4 g3 w3715 hR; omega); (next => clear * - j4 p4 g4 w3714 hR; omega)
  clear A3713
  rcases hs3716 with hs3716 | hs3716
  ·
    have l3717 := L5 (0) (s 4 + q) (by clear * - hs3716; omega) (by clear * - hs3716; omega)
    have l3718 := L5 (0) (s 4 + q - 1) (by clear * - hs3716; omega) (by clear * - hs3716; omega)
    have A3719 := loc2t (s 1 + q)
    have w3720 := Wc (s 1) (s 1 + q) (by ring)
    have w3721 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3722 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_4_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3719 (by clear * - hq1 hq2; omega) (by clear * - m1 m2 m3 hs3716; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w3721 hR; omega); (next => clear * - j1 g1 w3721 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j6 j7 j8 j9 k2 p1 p2 p4 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3715 l3718 w3720 w3721 hR; omega); (next => clear * - j0 j1 j2 j3 j6 j7 j8 j9 k2 p1 p2 p3 p4 p6 p7 p8 p9 p0 g1 g3 g6 g7 g8 g9 w3715 l3718 w3721 hR; omega); (next => clear * - j0 j1 j2 j3 j6 j7 j8 j9 k2 p1 p2 p3 p4 p6 p7 p8 p9 p0 g1 g3 g6 g7 g8 g9 w3715 l3718 w3721 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 j7 j8 j9 k2 p1 p2 p3 p4 p6 p7 p8 p9 p0 g1 g3 g4 g6 g7 g8 g9 w3715 l3718 w3721 hR; omega); (next => clear * - j1 j4 g1 g4 w3715 l3718 w3720 w3721 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 j7 j8 j9 k2 p1 p2 p3 p4 p6 p7 p8 p9 p0 g1 g3 g4 g6 g7 g8 g9 w3714 l3717 w3721 hR; omega)
    clear A3719
    have l3723 := L2 (0) (s 1 + q) (by clear * - hs3722; omega) (by clear * - hs3722; omega)
    have l3724 := L2 (0) (s 1 + q - 1) (by clear * - hs3722; omega) (by clear * - hs3722; omega)
    have A3725 := loc2t (s 2 + q)
    have w3726 := Wc (s 2) (s 2 + q) (by ring)
    have w3727 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3728 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by have hR := rT_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3725 (by clear * - hq1 hq2; omega) (by clear * - m3 hs3716 hs3722; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w3726 hR; omega); (next => clear * - j3 p3 g3 w3726 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3726 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3726 hR; omega); (next => clear * - j3 j4 p2 p3 p4 g3 g4 w3720 l3723 w3727 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3714 l3717 w3726 hR; omega)
    clear A3725
    have l3729 := L2 (0) (s 2 + q) (by clear * - hs3728; omega) (by clear * - hs3728; omega)
    have l3730 := L2 (0) (s 2 + q - 1) (by clear * - hs3728; omega) (by clear * - hs3728; omega)
    have A3731 := loc2t (s 0 + q)
    have w3732 := Wc (s 0) (s 0 + q) (by ring)
    have w3733 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3734 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m6 m7 m8 m9 hlast hs3716 hs3728; omega
    clear A3731
    have l3735 := L2 (0) (s 0 + q) (by clear * - hs3734; omega) (by clear * - hs3734; omega)
    have l3736 := L2 (0) (s 0 + q - 1) (by clear * - hs3734; omega) (by clear * - hs3734; omega)
    have A3737 := loc2t (s 3 + q)
    have w3738 := Wc (s 3) (s 3 + q) (by ring)
    have w3739 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3737 (by clear * - hA m0 m1 m6 m7 m8 m9 hlast hs3716 hs3728; omega) (by clear * - m3 hs3716; omega); rcases hR with hR | hR | hR; (next => clear * - j4 p4 g4 w3738 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w3739 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w3714 l3717 w3739 hR; omega))
  ·
    have l3740 := L1 (1) (s 4 + q) (by clear * - hs3716; omega) (by clear * - hs3716; omega)
    have l3741 := L1 (1) (s 4 + q - 1) (by clear * - hs3716; omega) (by clear * - hs3716; omega)
    have A3742 := loc2t (s 0 + q)
    have w3743 := Wc (s 0) (s 0 + q) (by ring)
    have w3744 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_4_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3742 (by clear * - m4 m5 m6 m7 m8 m9 hlast hs3716; omega) (by clear * - hq1 m0 hs3716; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w3743 hR; omega); (next => clear * - j0 j2 j5 j6 j7 j8 j9 k2 p2 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 g9 w3714 l3740 w3743 hR; omega); (next => clear * - j0 j2 j3 j4 k2 p2 p3 p4 g3 g4 w3714 l3740 w3743 w3744 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w3743 w3744 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3743 w3744 hR; omega))
theorem sub1016725 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1016726 := loc2t (s 4 + q)
  have w1016727 := Wc (s 4) (s 4 + q) (by ring)
  have w1016728 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs1016729 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) ∨ s 4 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 4 + q ∧ s 4 + q < (s 2 + 1 * K)) := by have hR := rT_10_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016726 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w1016728 hR; omega); (next => clear * - j4 g4 w1016728 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j6 p6 g4 g6 w1016727 w1016728 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1016727 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1016727 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1016727 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w1016727 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w1016727 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016727 w1016728 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016727 hR; omega); (next => clear * - j3 p3 p4 g3 w1016728 hR; omega); (next => clear * - j3 p3 p4 g3 w1016728 hR; omega); (next => clear * - j4 p4 g4 w1016727 hR; omega)
  clear A1016726
  rcases hs1016729 with hs1016729 | hs1016729 | hs1016729 | hs1016729 | hs1016729 | hs1016729
  ·
    have l1016730 := L5 (0) (s 4 + q) (by clear * - hs1016729; omega) (by clear * - hs1016729; omega)
    have l1016731 := L5 (0) (s 4 + q - 1) (by clear * - hs1016729; omega) (by clear * - hs1016729; omega)
    have A1016732 := loc2t (s 2 + q)
    have w1016733 := Wc (s 2) (s 2 + q) (by ring)
    have w1016734 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1016735 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by have hR := rT_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016732 (by clear * - hq1 hq2; omega) (by clear * - m2 m3 hs1016729; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w1016733 hR; omega); (next => clear * - j3 p3 g3 w1016733 hR; omega); (next => clear * - j2 j4 p4 g2 g4 w1016733 w1016734 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016733 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016727 l1016730 w1016733 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016727 l1016730 w1016733 hR; omega)
    clear A1016732
    have l1016736 := L2 (0) (s 2 + q) (by clear * - hs1016735; omega) (by clear * - hs1016735; omega)
    have l1016737 := L2 (0) (s 2 + q - 1) (by clear * - hs1016735; omega) (by clear * - hs1016735; omega)
    have A1016738 := loc2t (s 0 + q)
    have w1016739 := Wc (s 0) (s 0 + q) (by ring)
    have w1016740 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1016741 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m6 m7 m8 m9 hlast hs1016729 hs1016735; omega
    clear A1016738
    have l1016742 := L2 (0) (s 0 + q) (by clear * - hs1016741; omega) (by clear * - hs1016741; omega)
    have l1016743 := L2 (0) (s 0 + q - 1) (by clear * - hs1016741; omega) (by clear * - hs1016741; omega)
    have A1016744 := loc2t (s 1 + q)
    have w1016745 := Wc (s 1) (s 1 + q) (by ring)
    have w1016746 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1016747 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m6 m7 m8 m9 hlast hs1016729 hs1016735; omega
    clear A1016744
    have l1016748 := L2 (0) (s 1 + q) (by clear * - hs1016747; omega) (by clear * - hs1016747; omega)
    have l1016749 := L2 (0) (s 1 + q - 1) (by clear * - hs1016747; omega) (by clear * - hs1016747; omega)
    have A1016750 := loc2t (s 3 + q)
    have w1016751 := Wc (s 3) (s 3 + q) (by ring)
    have w1016752 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016750 (by clear * - hA m0 m1 m6 m7 m8 m9 hlast hs1016729 hs1016735; omega) (by clear * - m3 hs1016729; omega); rcases hR with hR | hR | hR; (next => clear * - j4 p4 g4 w1016751 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w1016752 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w1016727 l1016730 w1016752 hR; omega))
  ·
    have l1016753 := L9 (0) (s 4 + q) (by clear * - hs1016729; omega) (by clear * - m9 hlast hs1016729; omega)
    have l1016754 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs1016729; omega) (by clear * - hs1016729; omega)
    have A1016755 := loc2t (s 3 + q)
    have w1016756 := Wc (s 3) (s 3 + q) (by ring)
    have w1016757 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1016758 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016755 (by clear * - hq1 hq2; omega) (by clear * - m3 hs1016729; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w1016757 hR; omega); (next => clear * - j3 g3 w1016757 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w1016757 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w1016757 hR; omega); (next => clear * - j3 j6 j7 j8 p4 p6 p7 p8 g3 g6 g7 g8 w1016728 l1016754 w1016757 hR; omega); (next => clear * - j3 j6 p6 g3 g6 w1016756 w1016757 hR; omega); (next => clear * - j3 j7 j8 p4 p7 p8 g3 g7 g8 w1016728 l1016754 w1016757 hR; omega); (next => clear * - j3 j7 p7 g3 g7 w1016756 w1016757 hR; omega); (next => clear * - j3 j8 p4 p8 g3 g8 w1016728 l1016754 w1016757 hR; omega); (next => clear * - j3 j8 p4 p8 g3 g8 w1016728 l1016754 w1016757 hR; omega); (next => clear * - hR; omega)
    clear A1016755
    have l1016759 := L8 (0) (s 3 + q) (by clear * - hs1016758; omega) (by clear * - hs1016758; omega)
    have l1016760 := L8 (0) (s 3 + q - 1) (by clear * - hs1016758; omega) (by clear * - hs1016758; omega)
    have A1016761 := loc2t (s 9 + q)
    have w1016762 := Wc (s 9) (s 9 + q) (by ring)
    have w1016763 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1016764 : s 9 + q = (s 1 + 1 * K) := by have hR := rT_20_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016761 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1016729; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p4 p9 g3 g4 w1016727 l1016753 w1016757 l1016760 w1016763 hR; omega); (next => clear * - j3 j4 p4 p9 g3 g4 w1016727 l1016753 w1016757 l1016760 w1016763 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016727 l1016753 w1016762 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 p9 g5 g6 g7 g8 w1016727 l1016753 w1016762 w1016763 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016727 l1016753 w1016762 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016727 l1016753 w1016762 hR; omega); (next => clear * - j5 j6 j7 j8 p4 p5 p6 p7 p8 g5 g6 g7 g8 w1016727 w1016728 l1016753 l1016754 w1016762 hR; omega); (next => clear * - j5 j6 j7 j8 p4 p5 p6 p7 p8 g5 g6 g7 g8 w1016727 w1016728 l1016753 l1016754 w1016762 hR; omega)
    clear A1016761
    have l1016765 := L1 (1) (s 9 + q) (by clear * - hs1016764; omega) (by clear * - m1 hs1016764; omega)
    have l1016766 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1016764; omega) (by clear * - hs1016764; omega)
    have A1016767 := loc2t (s 0 + q)
    have w1016768 := Wc (s 0) (s 0 + q) (by ring)
    have w1016769 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1016770 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016767 (by clear * - m9 hlast hs1016764; omega) (by clear * - m0 m1 m2 hs1016758; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1016768 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w1016727 l1016753 w1016769 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1016768 w1016769 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1016768 w1016769 hR; omega); (next => clear * - j3 j4 p4 p9 g3 g4 w1016757 l1016760 w1016763 l1016766 w1016768 hR; omega); (next => clear * - j3 j4 p4 p9 g3 g4 w1016757 l1016760 w1016763 l1016766 w1016768 hR; omega); (next => clear * - j0 j2 j3 j6 j7 j8 k2 p2 p3 p4 p6 p7 p8 p0 g3 g6 g7 g8 w1016728 l1016754 w1016762 l1016765 w1016768 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016727 l1016753 w1016768 w1016769 hR; omega); (next => clear * - j0 j2 j3 j7 j8 k2 p2 p3 p4 p7 p8 p0 g3 g7 g8 w1016728 l1016754 w1016762 l1016765 w1016768 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016727 l1016753 w1016768 w1016769 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w1016727 l1016753 w1016769 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016727 l1016753 w1016768 w1016769 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p0 g5 g6 g7 w1016727 l1016753 w1016769 hR; omega); (next => clear * - j3 j4 p4 p0 g3 g4 w1016727 l1016753 w1016757 l1016760 w1016769 hR; omega)
    clear A1016767
    have l1016771 := L2 (0) (s 0 + q) (by clear * - hs1016770; omega) (by clear * - m2 hs1016770; omega)
    have l1016772 := L1 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1016764; omega) (by clear * - hs1016770; omega)
    have A1016773 := loc2t (s 1 + q)
    have w1016774 := Wc (s 1) (s 1 + q) (by ring)
    have w1016775 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016773 (by clear * - hA m4 m5 m6 m7 hs1016729 hs1016758 hs1016764; omega) (by clear * - m1 m2 hs1016758; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p1 p4 p9 g3 g4 w1016757 l1016760 w1016763 l1016766 w1016775 hR; omega); (next => clear * - j3 j4 p1 p4 p9 g3 g4 w1016757 l1016760 w1016763 l1016766 w1016775 hR; omega); (next => clear * - j0 j2 j3 j6 j7 j8 k2 p1 p2 p3 p4 p6 p7 p8 p0 g3 g6 g7 g8 w1016728 l1016754 w1016762 l1016765 w1016775 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w1016774 w1016775 hR; omega); (next => clear * - j0 j2 j3 j7 j8 k2 p1 p2 p3 p4 p7 p8 p0 g3 g7 g8 w1016728 l1016754 w1016762 l1016765 w1016775 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1016727 l1016753 w1016762 l1016765 w1016774 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1016727 l1016753 w1016762 l1016765 w1016774 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w1016727 l1016753 w1016762 l1016765 w1016774 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w1016727 l1016753 w1016762 l1016765 w1016774 hR; omega))
  ·
    have l1016776 := L9 (0) (s 4 + q) (by clear * - hs1016729; omega) (by clear * - hs1016729; omega)
    have l1016777 := L9 (0) (s 4 + q - 1) (by clear * - hs1016729; omega) (by clear * - hs1016729; omega)
    have A1016778 := loc2t (s 9 + q)
    have w1016779 := Wc (s 9) (s 9 + q) (by ring)
    have w1016780 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1016781 : s 9 + q = (s 1 + 1 * K) ∨ s 9 + q = (s 3 + 1 * K) := by have hR := rT_20_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016778 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1016729; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 p9 g5 g6 g7 g8 w1016727 l1016776 w1016780 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016727 l1016776 w1016779 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016727 l1016776 w1016779 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 p9 g5 g6 g7 g8 w1016727 l1016776 w1016779 w1016780 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016727 l1016776 w1016779 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016727 l1016776 w1016779 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 j8 p4 p5 p6 p7 p8 p9 g5 g6 g7 g8 w1016727 w1016728 l1016776 l1016777 w1016780 hR; omega)
    clear A1016778
    rcases hs1016781 with hs1016781 | hs1016781
    ·
      have l1016782 := L1 (1) (s 9 + q) (by clear * - hs1016781; omega) (by clear * - m1 hs1016781; omega)
      have l1016783 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1016781; omega) (by clear * - hs1016781; omega)
      have A1016784 := loc2t (s 0 + q)
      have w1016785 := Wc (s 0) (s 0 + q) (by ring)
      have w1016786 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1016787 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016784 (by clear * - hs1016729 hs1016781; omega) (by clear * - hq1 m0 hs1016781; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1016785 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w1016727 l1016776 w1016786 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1016785 w1016786 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w1016728 l1016777 w1016785 hR; omega); (next => clear * - j0 j4 p0 g0 g4 w1016728 l1016777 w1016785 hR; omega); (next => clear * - j0 j4 p0 g0 g4 w1016728 l1016777 w1016785 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1016780 l1016783 w1016785 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016727 l1016776 w1016785 w1016786 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1016780 l1016783 w1016785 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016727 l1016776 w1016785 w1016786 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w1016727 l1016776 w1016786 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016727 l1016776 w1016785 w1016786 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p0 g5 g6 g7 w1016727 l1016776 w1016786 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p9 p0 g1 g3 g4 w1016727 l1016776 w1016780 l1016783 w1016786 hR; omega)
      clear A1016784
      have l1016788 := L2 (0) (s 0 + q) (by clear * - hs1016787; omega) (by clear * - m2 hs1016787; omega)
      have l1016789 := L1 (0) (s 0 + q - 1) (by clear * - hs1016729 hs1016781; omega) (by clear * - hs1016787; omega)
      have A1016790 := loc2t (s 1 + q)
      have w1016791 := Wc (s 1) (s 1 + q) (by ring)
      have w1016792 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1016793 : s 1 + q = (s 3 + 0 * K) := by have hR := rT_6_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016790 (by clear * - m0 hs1016787; omega) (by clear * - hq1 hs1016781; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 p9 g5 g6 g7 g8 w1016727 l1016776 w1016779 w1016780 l1016782 l1016783 w1016785 l1016788 w1016791 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w1016728 l1016777 w1016792 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w1016728 l1016777 w1016792 hR; omega); (next => clear * - j1 j4 g1 g4 w1016728 l1016777 w1016779 l1016782 w1016792 hR; omega); (next => clear * - j1 j4 g1 g4 w1016728 l1016777 w1016779 l1016782 w1016792 hR; omega); (next => clear * - j6 j7 j8 p1 p6 p7 p8 p9 g6 g7 g8 w1016780 l1016783 w1016792 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w1016791 w1016792 hR; omega); (next => clear * - j7 j8 p1 p7 p8 p9 g7 g8 w1016780 l1016783 w1016792 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1016727 l1016776 w1016779 l1016782 w1016791 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1016727 l1016776 w1016779 l1016782 w1016791 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w1016727 l1016776 w1016779 l1016782 w1016791 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w1016727 l1016776 w1016779 l1016782 w1016791 hR; omega)
      clear A1016790
      have l1016794 := L3 (0) (s 1 + q) (by clear * - hs1016793; omega) (by clear * - m3 hs1016793; omega)
      have l1016795 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs1016793; omega) (by clear * - hs1016793; omega)
      have A1016796 := loc2t (s 2 + q)
      have w1016797 := Wc (s 2) (s 2 + q) (by ring)
      have w1016798 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016796 (by clear * - hA m3 hs1016729 hs1016781 hs1016787 hs1016793; omega) (by clear * - m2 m3 hs1016729; omega); clear * - j3 j4 p3 p4 g3 g4 w1016727 l1016776 w1016797 hR; omega)
    ·
      have l1016799 := L3 (1) (s 9 + q) (by clear * - hs1016781; omega) (by clear * - hq1 hs1016729; omega)
      have l1016800 := L2 (1) (s 9 + q - 1) (by clear * - m2 hs1016781; omega) (by clear * - hs1016781; omega)
      have A1016801 := loc2t (s 3 + q)
      have w1016802 := Wc (s 3) (s 3 + q) (by ring)
      have w1016803 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016801 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1016781; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w1016803 hR; omega); (next => clear * - j3 g3 w1016803 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w1016803 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w1016803 hR; omega); (next => clear * - j6 j7 j8 p3 p6 p7 p8 p9 g6 g7 g8 w1016780 l1016800 w1016803 hR; omega); (next => clear * - j3 j6 p6 g3 g6 w1016802 w1016803 hR; omega); (next => clear * - j7 j8 p3 p7 p8 p9 g7 g8 w1016780 l1016800 w1016803 hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 g5 g6 g7 w1016727 w1016728 l1016776 l1016777 w1016802 hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 g5 g6 g7 w1016727 w1016728 l1016776 l1016777 w1016802 hR; omega); (next => clear * - j5 j6 j7 j8 p4 p5 p6 p7 p8 g5 g6 g7 g8 w1016727 w1016728 l1016776 l1016777 w1016802 hR; omega); (next => clear * - j5 j6 j7 j8 p4 p5 p6 p7 p8 g5 g6 g7 g8 w1016727 w1016728 l1016776 l1016777 w1016802 hR; omega))
  ·
    have l1016804 := L0 (1) (s 4 + q) (by clear * - hs1016729; omega) (by clear * - hs1016729; omega)
    have l1016805 := L0 (1) (s 4 + q - 1) (by clear * - hs1016729; omega) (by clear * - hs1016729; omega)
    have A1016806 := loc2t (s 0 + q)
    have w1016807 := Wc (s 0) (s 0 + q) (by ring)
    have w1016808 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_2_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016806 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1016729; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1016728 l1016805 w1016808 hR; omega); (next => clear * - j1 p1 g1 w1016807 hR; omega); (next => clear * - j1 p1 g1 w1016807 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016727 l1016804 w1016807 hR; omega); (next => clear * - j0 j3 p3 p4 g0 g3 w1016728 l1016805 w1016808 hR; omega); (next => clear * - j0 j3 p3 p4 g0 g3 w1016728 l1016805 w1016808 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1016728 l1016805 w1016808 hR; omega))
  ·
    have l1016809 := L1 (1) (s 4 + q) (by clear * - hs1016729; omega) (by clear * - m1 hs1016729; omega)
    have l1016810 := L0 (1) (s 4 + q - 1) (by clear * - m0 hs1016729; omega) (by clear * - hs1016729; omega)
    have A1016811 := loc2t (s 0 + q)
    have w1016812 := Wc (s 0) (s 0 + q) (by ring)
    have w1016813 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1016814 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016811 (by clear * - m4 m5 m6 m7 m8 m9 hlast hs1016729; omega) (by clear * - hq1 m0 hs1016729; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1016812 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 p3 p4 g0 g3 w1016728 l1016810 w1016813 hR; omega); (next => clear * - j0 j3 p3 p4 g0 g3 w1016728 l1016810 w1016813 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1016728 l1016810 w1016813 hR; omega)
    clear A1016811
    have l1016815 := L2 (0) (s 0 + q) (by clear * - hs1016814; omega) (by clear * - m2 hs1016814; omega)
    have l1016816 := L1 (0) (s 0 + q - 1) (by clear * - m4 m5 m6 m7 m8 m9 hlast hs1016729; omega) (by clear * - hs1016814; omega)
    have A1016817 := loc2t (s 5 + q)
    have w1016818 := Wc (s 5) (s 5 + q) (by ring)
    have w1016819 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1016820 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - m4 m5 m6 m7 m8 m9 hlast hs1016729 hs1016814; omega
    clear A1016817
    have l1016821 := L1 (1) (s 5 + q) (by clear * - hs1016820; omega) (by clear * - hs1016820; omega)
    have l1016822 := L1 (1) (s 5 + q - 1) (by clear * - hs1016820; omega) (by clear * - hs1016820; omega)
    have A1016823 := loc2t (s 2 + q)
    have w1016824 := Wc (s 2) (s 2 + q) (by ring)
    have w1016825 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1016826 : s 2 + q = (s 6 + 0 * K) := by have hR := rT_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016823 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1016814; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 p1 p2 p3 p4 g1 g3 w1016728 l1016810 w1016825 hR; omega); (next => clear * - j1 j3 p1 p2 p3 p4 g1 g3 w1016728 l1016810 w1016825 hR; omega); (next => clear * - j3 p3 g3 w1016824 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1016727 w1016728 l1016809 l1016810 w1016824 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1016727 w1016728 l1016809 l1016810 w1016824 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1016728 l1016810 w1016818 l1016821 w1016824 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1016728 l1016810 w1016818 l1016821 w1016824 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p2 p3 p4 g1 g3 w1016728 l1016810 w1016824 w1016825 hR; omega); (next => clear * - j5 j6 p2 p5 p6 g5 g6 w1016727 l1016809 w1016825 hR; omega); (next => clear * - j1 j3 p1 p2 p3 p4 g1 g3 w1016728 l1016810 w1016824 w1016825 hR; omega); (next => clear * - j5 j6 j7 p2 p5 p6 p7 g5 g6 g7 w1016727 l1016809 w1016825 hR; omega); (next => clear * - j1 j3 p1 p2 p3 p4 g1 g3 w1016728 l1016810 w1016824 w1016825 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w1016728 l1016810 w1016824 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w1016728 l1016810 w1016824 hR; omega)
    clear A1016823
    have l1016827 := L6 (0) (s 2 + q) (by clear * - hs1016826; omega) (by clear * - m6 hs1016826; omega)
    have l1016828 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1016826; omega) (by clear * - hs1016826; omega)
    have A1016829 := loc2t (s 6 + q)
    have w1016830 := Wc (s 6) (s 6 + q) (by ring)
    have w1016831 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016829 (by clear * - m4 m5 hs1016729; omega) (by clear * - m6 m7 m8 m9 hlast hs1016814; omega); clear * - j1 j3 p1 p3 p4 g1 g3 w1016728 l1016810 w1016824 l1016827 w1016830 hR; omega)
  ·
    have l1016832 := L1 (1) (s 4 + q) (by clear * - hs1016729; omega) (by clear * - hs1016729; omega)
    have l1016833 := L1 (1) (s 4 + q - 1) (by clear * - hs1016729; omega) (by clear * - hs1016729; omega)
    have A1016834 := loc2t (s 0 + q)
    have w1016835 := Wc (s 0) (s 0 + q) (by ring)
    have w1016836 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1016837 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016834 (by clear * - m4 m5 m6 m7 m8 m9 hlast hs1016729; omega) (by clear * - hq1 m0 hs1016729; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1016835 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j4 k2 p2 p3 p4 g3 g4 w1016727 l1016832 w1016835 w1016836 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w1016835 w1016836 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1016835 w1016836 hR; omega)
    clear A1016834
    have l1016838 := L2 (0) (s 0 + q) (by clear * - hs1016837; omega) (by clear * - m2 hs1016837; omega)
    have l1016839 := L1 (0) (s 0 + q - 1) (by clear * - m4 m5 m6 m7 m8 m9 hlast hs1016729; omega) (by clear * - hs1016837; omega)
    have A1016840 := loc2t (s 5 + q)
    have w1016841 := Wc (s 5) (s 5 + q) (by ring)
    have w1016842 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1016843 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - m4 m5 m6 m7 m8 m9 hlast hs1016729 hs1016837; omega
    clear A1016840
    have l1016844 := L1 (1) (s 5 + q) (by clear * - hs1016843; omega) (by clear * - hs1016843; omega)
    have l1016845 := L1 (1) (s 5 + q - 1) (by clear * - hs1016843; omega) (by clear * - hs1016843; omega)
    have A1016846 := loc2t (s 2 + q)
    have w1016847 := Wc (s 2) (s 2 + q) (by ring)
    have w1016848 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1016849 : s 2 + q = (s 6 + 0 * K) := by have hR := rT_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016846 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1016837; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p2 p3 p4 g3 g4 w1016727 l1016832 w1016848 hR; omega); (next => clear * - j3 p3 g3 w1016847 hR; omega); (next => clear * - j3 p3 g3 w1016847 hR; omega); (next => clear * - j1 j4 p1 g1 g4 w1016728 l1016833 w1016835 l1016838 w1016847 hR; omega); (next => clear * - j1 j4 p1 g1 g4 w1016728 l1016833 w1016835 l1016838 w1016847 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016727 l1016832 w1016841 l1016844 w1016847 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016727 l1016832 w1016841 l1016844 w1016847 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p2 p3 p4 g3 g4 w1016727 l1016832 w1016847 w1016848 hR; omega); (next => clear * - j5 j6 p2 p5 p6 g5 g6 w1016727 l1016832 w1016848 hR; omega); (next => clear * - j3 j4 p2 p3 p4 g3 g4 w1016727 l1016832 w1016847 w1016848 hR; omega); (next => clear * - j5 j6 j7 p2 p5 p6 p7 g5 g6 g7 w1016727 l1016832 w1016848 hR; omega); (next => clear * - j3 j4 p2 p3 p4 g3 g4 w1016727 l1016832 w1016847 w1016848 hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w1016727 l1016832 w1016836 l1016839 w1016847 hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w1016727 l1016832 w1016836 l1016839 w1016847 hR; omega)
    clear A1016846
    have l1016850 := L6 (0) (s 2 + q) (by clear * - hs1016849; omega) (by clear * - m6 hs1016849; omega)
    have l1016851 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1016849; omega) (by clear * - hs1016849; omega)
    have A1016852 := loc2t (s 6 + q)
    have w1016853 := Wc (s 6) (s 6 + q) (by ring)
    have w1016854 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016852 (by clear * - m4 m5 hs1016729; omega) (by clear * - m6 m7 m8 m9 hlast hs1016837; omega); clear * - j3 j4 p3 p4 g3 g4 w1016727 l1016832 w1016847 l1016850 w1016853 hR; omega)
theorem sub2008341 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2008298 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2008296 := Wc (s 4) (s 4 + q) (by ring)
  have w2008297 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l2008339 := L8 (0) (s 4 + q) (by clear * - hs2008298; omega) (by clear * - hs2008298; omega)
  have l2008340 := L8 (0) (s 4 + q - 1) (by clear * - hs2008298; omega) (by clear * - hs2008298; omega)
  have A2008342 := loc2t (s 8 + q)
  have w2008343 := Wc (s 8) (s 8 + q) (by ring)
  have w2008344 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs2008345 : s 8 + q = (s 1 + 1 * K) ∨ s 8 + q = (s 3 + 1 * K) := by have hR := rT_18_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008342 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2008298; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2008296 l2008339 w2008344 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2008296 l2008339 w2008344 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2008296 l2008339 w2008343 w2008344 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g6 g7 w2008296 l2008339 w2008343 w2008344 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2008296 l2008339 w2008343 w2008344 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2008296 l2008339 w2008343 w2008344 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008339 w2008343 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008339 w2008343 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 p8 g5 g6 g7 w2008296 w2008297 l2008339 l2008340 w2008344 hR; omega)
  clear A2008342
  rcases hs2008345 with hs2008345 | hs2008345
  ·
    have l2008346 := L1 (1) (s 8 + q) (by clear * - hs2008345; omega) (by clear * - m1 hs2008345; omega)
    have l2008347 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs2008345; omega) (by clear * - hs2008345; omega)
    have A2008348 := loc2u (s 1 - q)
    have w2008349 := Wc (s 1 - q) (s 1) (by ring)
    have w2008350 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2008351 : s 1 - q = (s 8 - 1 * K) := by clear * - hs2008345; omega
    clear A2008348
    have l2008352 := L8 (-1) (s 1 - q) (by clear * - hs2008345; omega) (by clear * - hs2008298 hs2008351; omega)
    have l2008353 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs2008345; omega) (by clear * - hs2008345; omega)
    have A2008354 := loc2u (s 8 - q)
    have w2008355 := Wc (s 8 - q) (s 8) (by ring)
    have w2008356 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs2008357 : s 8 - q = (s 3 + 0 * K) := by have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008354 (by clear * - hq1 hs2008345; omega) (by clear * - hs2008298; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2008296 l2008339 w2008343 l2008346 w2008356 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008339 w2008355 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008339 w2008355 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 p8 g5 g6 g7 w2008296 w2008297 l2008339 l2008340 w2008356 hR; omega)
    clear A2008354
    have l2008358 := L3 (0) (s 8 - q) (by clear * - hs2008357; omega) (by clear * - hs2008298; omega)
    have l2008359 := L2 (0) (s 8 - q - 1) (by clear * - m2 hs2008357; omega) (by clear * - hs2008357; omega)
    have A2008360 := loc2t (s 1 + q)
    have w2008361 := Wc (s 1) (s 1 + q) (by ring)
    have w2008362 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2008363 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008360 (by clear * - hA m3 m4 m5 m6 m7 hs2008345 hs2008357; omega) (by clear * - hq1 hs2008345; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 p1 p4 p5 p6 p7 p8 g5 g6 g7 w2008296 w2008297 l2008339 l2008340 w2008344 l2008347 w2008362 hR; omega); (next => clear * - j5 j6 j7 p1 p4 p5 p6 p7 p8 g5 g6 g7 w2008296 w2008297 l2008339 l2008340 w2008344 l2008347 w2008362 hR; omega); (next => clear * - j1 j4 g1 g4 w2008297 l2008340 w2008343 l2008346 w2008362 hR; omega); (next => clear * - j1 j4 g1 g4 w2008297 l2008340 w2008343 l2008346 w2008362 hR; omega); (next => clear * - j6 j7 p1 p6 p7 p8 g6 g7 w2008344 l2008347 w2008362 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2008361 w2008362 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2008361 w2008362 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w2008296 l2008339 w2008343 l2008346 w2008361 hR; omega)
    clear A2008360
    have l2008364 := L6 (0) (s 1 + q) (by clear * - hs2008363; omega) (by clear * - hs2008363; omega)
    have l2008365 := L6 (0) (s 1 + q - 1) (by clear * - hs2008363; omega) (by clear * - hs2008363; omega)
    have A2008366 := loc2t (s 3 + q)
    have w2008367 := Wc (s 3) (s 3 + q) (by ring)
    have w2008368 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2008369 : s 3 + q = (s 8 + 0 * K) := by clear * - hs2008357; omega
    clear A2008366
    have l2008370 := L8 (0) (s 3 + q) (by clear * - hs2008357; omega) (by clear * - m3 hs2008298; omega)
    have l2008371 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs2008357; omega) (by clear * - hs2008357; omega)
    have A2008372 := loc2u (s 3 - q)
    have w2008373 := Wc (s 3 - q) (s 3) (by ring)
    have w2008374 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs2008375 : ((s 9 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)) := by have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008372 (by clear * - m1 m2 hs2008351; omega) (by clear * - m3 m4 m5 hs2008363; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j4 p4 g3 g4 w2008296 l2008339 w2008374 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w2008296 l2008339 w2008374 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 p0 g0 g3 w2008373 w2008374 hR; omega); (next => clear * - j1 j5 j6 p1 p4 p5 p6 g1 g5 g6 w2008296 w2008297 l2008339 l2008340 w2008361 l2008364 w2008373 hR; omega)
    clear A2008372
    have l2008376 := L9 (-1) (s 3 - q) (by clear * - hs2008375; omega) (by clear * - hs2008375; omega)
    have l2008377 := L9 (-1) (s 3 - q - 1) (by clear * - hs2008375; omega) (by clear * - hs2008375; omega)
    have A2008378 := loc2u (s 4 - q)
    have w2008379 := Wc (s 4 - q) (s 4) (by ring)
    have w2008380 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (have hR := rU_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008378 (by clear * - m3 hs2008375; omega) (by clear * - m4 m5 hs2008363; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p4 g3 g4 w2008374 l2008377 w2008379 hR; omega); (next => clear * - j0 j3 j4 p4 p0 g0 g3 g4 w2008374 l2008377 w2008379 hR; omega); (next => clear * - j0 j3 p4 p0 g0 g3 w2008374 l2008377 w2008380 hR; omega))
  ·
    have l2008381 := L3 (1) (s 8 + q) (by clear * - hs2008345; omega) (by clear * - hq1 hs2008298; omega)
    have l2008382 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs2008345; omega) (by clear * - hs2008345; omega)
    have A2008383 := loc2t (s 3 + q)
    have w2008384 := Wc (s 3) (s 3 + q) (by ring)
    have w2008385 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2008386 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008383 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2008345; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2008385 hR; omega); (next => clear * - j3 g3 w2008385 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w2008385 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w2008385 hR; omega); (next => clear * - j6 j7 p3 p6 p7 p8 g6 g7 w2008344 l2008382 w2008385 hR; omega); (next => clear * - j3 j6 p6 g3 g6 w2008384 w2008385 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 g5 g6 g7 w2008296 w2008297 l2008339 l2008340 w2008384 hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 g5 g6 g7 w2008296 w2008297 l2008339 l2008340 w2008384 hR; omega)
    clear A2008383
    have l2008387 := L6 (0) (s 3 + q) (by clear * - hs2008386; omega) (by clear * - hs2008386; omega)
    have l2008388 := L6 (0) (s 3 + q - 1) (by clear * - hs2008386; omega) (by clear * - hs2008386; omega)
    have A2008389 := loc2t (s 1 + q)
    have w2008390 := Wc (s 1) (s 1 + q) (by ring)
    have w2008391 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2008392 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008389 (by clear * - m0 m9 hlast hs2008298 hs2008345; omega) (by clear * - m1 m2 hs2008386; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p9 p0 g1 g3 g9 w2008297 l2008340 w2008391 hR; omega); (next => clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p9 p0 g1 g3 g9 w2008297 l2008340 w2008391 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j9 k2 p1 p2 p3 p4 p9 p0 g1 g3 g4 g9 w2008297 l2008340 w2008391 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2008390 w2008391 hR; omega); (next => clear * - j0 j1 j2 j3 j6 j9 k2 p1 p2 p3 p4 p6 p9 p0 g1 g3 g6 g9 w2008297 l2008340 w2008384 l2008387 w2008391 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2008390 w2008391 hR; omega); (next => clear * - hR; omega)
    clear A2008389
    have l2008393 := L6 (0) (s 1 + q) (by clear * - hs2008392; omega) (by clear * - hs2008392; omega)
    have l2008394 := L6 (0) (s 1 + q - 1) (by clear * - hs2008392; omega) (by clear * - hs2008392; omega)
    have A2008395 := loc2t (s 2 + q)
    have w2008396 := Wc (s 2) (s 2 + q) (by ring)
    have w2008397 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2008398 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 hs2008386 hs2008392; omega
    clear A2008395
    have l2008399 := L6 (0) (s 2 + q) (by clear * - hs2008398; omega) (by clear * - hs2008398; omega)
    have l2008400 := L6 (0) (s 2 + q - 1) (by clear * - hs2008398; omega) (by clear * - hs2008398; omega)
    have A2008401 := loc2u (s 1 - q)
    have w2008402 := Wc (s 1 - q) (s 1) (by ring)
    have w2008403 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2008404 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by have hR := rU_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008401 (by clear * - m7 hs2008345 hs2008386 hs2008392; omega) (by clear * - m1 m2 hs2008345; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j7 p2 p3 p7 g2 g7 w2008385 l2008388 w2008402 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2008391 l2008394 w2008402 hR; omega)
    clear A2008401
    have l2008405 := L6 (-1) (s 1 - q) (by clear * - hs2008404; omega) (by clear * - hs2008404; omega)
    have l2008406 := L6 (-1) (s 1 - q - 1) (by clear * - hs2008404; omega) (by clear * - hs2008404; omega)
    have A2008407 := loc2u (s 3 - q)
    have w2008408 := Wc (s 3 - q) (s 3) (by ring)
    have w2008409 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs2008410 : s 3 - q = (s 8 - 1 * K) := by clear * - hs2008345; omega
    clear A2008407
    have l2008411 := L8 (-1) (s 3 - q) (by clear * - hs2008345; omega) (by clear * - hs2008298 hs2008345; omega)
    have l2008412 := L7 (-1) (s 3 - q - 1) (by clear * - m7 hs2008345; omega) (by clear * - hs2008345; omega)
    have A2008413 := loc2u (s 4 - q)
    have w2008414 := Wc (s 4 - q) (s 4) (by ring)
    have w2008415 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2008416 : ((s 8 - 1 * K) < s 4 - q ∧ s 4 - q < (s 9 - 1 * K)) := by have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008413 (by clear * - m7 hs2008298 hs2008386 hs2008410; omega) (by clear * - m4 m5 hs2008392; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j9 p9 g4 g9 w2008297 l2008340 w2008414 hR; omega); (next => clear * - j4 j9 p9 g4 g9 w2008297 l2008340 w2008414 hR; omega); (next => clear * - j3 j4 p1 p4 g3 g4 w2008385 l2008388 w2008391 l2008394 w2008414 hR; omega); (next => clear * - j1 j3 p1 p4 g1 g3 w2008385 l2008388 w2008390 l2008393 w2008415 hR; omega)
    clear A2008413
    have l2008417 := L8 (-1) (s 4 - q) (by clear * - hs2008416; omega) (by clear * - hs2008416; omega)
    have l2008418 := L8 (-1) (s 4 - q - 1) (by clear * - hs2008416; omega) (by clear * - hs2008416; omega)
    have A2008419 := loc2u (s 7 - q)
    have w2008420 := Wc (s 7 - q) (s 7) (by ring)
    have w2008421 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    exfalso; (have hR := rU_28_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008419 (by clear * - hs2008386; omega) (by clear * - m7 hs2008298; omega); clear * - j3 j7 p7 g3 g7 w2008385 l2008388 w2008420 hR; omega)

theorem sub2008294 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2008295 := loc2t (s 4 + q)
  have w2008296 := Wc (s 4) (s 4 + q) (by ring)
  have w2008297 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs2008298 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) ∨ ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) ∨ s 4 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 4 + q ∧ s 4 + q < (s 2 + 1 * K)) := by have hR := rT_10_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008295 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w2008297 hR; omega); (next => clear * - j4 g4 w2008297 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j6 p6 g4 g6 w2008296 w2008297 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2008296 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w2008296 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w2008296 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j9 p9 g4 g9 w2008296 w2008297 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w2008296 w2008297 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 hR; omega); (next => clear * - j3 p3 p4 g3 w2008297 hR; omega); (next => clear * - j3 p3 p4 g3 w2008297 hR; omega); (next => clear * - j4 p4 g4 w2008296 hR; omega)
  clear A2008295
  rcases hs2008298 with hs2008298 | hs2008298 | hs2008298 | hs2008298 | hs2008298 | hs2008298 | hs2008298
  ·
    have l2008299 := L5 (0) (s 4 + q) (by clear * - hs2008298; omega) (by clear * - hs2008298; omega)
    have l2008300 := L5 (0) (s 4 + q - 1) (by clear * - hs2008298; omega) (by clear * - hs2008298; omega)
    have A2008301 := loc2t (s 2 + q)
    have w2008302 := Wc (s 2) (s 2 + q) (by ring)
    have w2008303 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2008304 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by have hR := rT_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008301 (by clear * - hq1 hq2; omega) (by clear * - m2 m3 hs2008298; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w2008302 hR; omega); (next => clear * - j3 p3 g3 w2008302 hR; omega); (next => clear * - j2 j4 p4 g2 g4 w2008302 w2008303 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008302 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008299 w2008302 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008299 w2008302 hR; omega)
    clear A2008301
    have l2008305 := L2 (0) (s 2 + q) (by clear * - hs2008304; omega) (by clear * - hs2008304; omega)
    have l2008306 := L2 (0) (s 2 + q - 1) (by clear * - hs2008304; omega) (by clear * - hs2008304; omega)
    have A2008307 := loc2t (s 0 + q)
    have w2008308 := Wc (s 0) (s 0 + q) (by ring)
    have w2008309 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2008310 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m6 m7 m8 m9 hlast hs2008298 hs2008304; omega
    clear A2008307
    have l2008311 := L2 (0) (s 0 + q) (by clear * - hs2008310; omega) (by clear * - hs2008310; omega)
    have l2008312 := L2 (0) (s 0 + q - 1) (by clear * - hs2008310; omega) (by clear * - hs2008310; omega)
    have A2008313 := loc2t (s 1 + q)
    have w2008314 := Wc (s 1) (s 1 + q) (by ring)
    have w2008315 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2008316 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m6 m7 m8 m9 hlast hs2008298 hs2008304; omega
    clear A2008313
    have l2008317 := L2 (0) (s 1 + q) (by clear * - hs2008316; omega) (by clear * - hs2008316; omega)
    have l2008318 := L2 (0) (s 1 + q - 1) (by clear * - hs2008316; omega) (by clear * - hs2008316; omega)
    have A2008319 := loc2t (s 3 + q)
    have w2008320 := Wc (s 3) (s 3 + q) (by ring)
    have w2008321 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008319 (by clear * - hA m0 m1 m6 m7 m8 m9 hlast hs2008298 hs2008304; omega) (by clear * - m3 hs2008298; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p4 g3 g4 w2008321 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w2008321 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w2008296 l2008299 w2008321 hR; omega))
  ·
    have l2008322 := L8 (0) (s 4 + q) (by clear * - hs2008298; omega) (by clear * - m8 hs2008298; omega)
    have l2008323 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs2008298; omega) (by clear * - hs2008298; omega)
    have A2008324 := loc2t (s 3 + q)
    have w2008325 := Wc (s 3) (s 3 + q) (by ring)
    have w2008326 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2008327 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008324 (by clear * - hq1 hq2; omega) (by clear * - m3 hs2008298; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 g3 w2008326 hR; omega); (next => clear * - j3 g3 w2008326 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w2008326 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w2008326 hR; omega); (next => clear * - j3 j6 j7 p4 p6 p7 g3 g6 g7 w2008297 l2008323 w2008326 hR; omega); (next => clear * - j3 j6 p6 g3 g6 w2008325 w2008326 hR; omega); (next => clear * - j3 j7 p4 p7 g3 g7 w2008297 l2008323 w2008326 hR; omega); (next => clear * - j3 j7 p4 p7 g3 g7 w2008297 l2008323 w2008326 hR; omega); (next => clear * - hR; omega)
    clear A2008324
    have l2008328 := L7 (0) (s 3 + q) (by clear * - hs2008327; omega) (by clear * - hs2008327; omega)
    have l2008329 := L7 (0) (s 3 + q - 1) (by clear * - hs2008327; omega) (by clear * - hs2008327; omega)
    have A2008330 := loc2t (s 8 + q)
    have w2008331 := Wc (s 8) (s 8 + q) (by ring)
    have w2008332 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2008333 : s 8 + q = (s 1 + 1 * K) := by have hR := rT_18_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008330 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2008298; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p4 p8 g3 g4 w2008296 l2008322 w2008326 l2008329 w2008332 hR; omega); (next => clear * - j3 j4 p4 p8 g3 g4 w2008296 l2008322 w2008326 l2008329 w2008332 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2008296 l2008322 w2008331 w2008332 hR; omega); (next => clear * - j0 j3 j4 p4 p8 p0 g0 g3 g4 w2008296 l2008322 w2008326 l2008329 w2008331 w2008332 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2008296 l2008322 w2008331 w2008332 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2008296 l2008322 w2008331 w2008332 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008322 w2008331 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008322 w2008331 hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 g5 g6 g7 w2008296 w2008297 l2008322 l2008323 w2008331 hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 g5 g6 g7 w2008296 w2008297 l2008322 l2008323 w2008331 hR; omega)
    clear A2008330
    have l2008334 := L1 (1) (s 8 + q) (by clear * - hs2008333; omega) (by clear * - m1 hs2008333; omega)
    have l2008335 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs2008333; omega) (by clear * - hs2008333; omega)
    have A2008336 := loc2t (s 1 + q)
    have w2008337 := Wc (s 1) (s 1 + q) (by ring)
    have w2008338 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008336 (by clear * - hA m4 m5 m6 hs2008298 hs2008327 hs2008333; omega) (by clear * - m1 m2 hs2008327; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p1 p4 p8 g3 g4 w2008326 l2008329 w2008332 l2008335 w2008338 hR; omega); (next => clear * - j3 j4 p1 p4 p8 g3 g4 w2008326 l2008329 w2008332 l2008335 w2008338 hR; omega); (next => clear * - j6 j7 p1 p6 p7 p8 g6 g7 w2008332 l2008335 w2008338 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2008337 w2008338 hR; omega); (next => clear * - j0 j2 j3 j7 j9 k2 p1 p2 p3 p4 p7 p9 p0 g3 g7 g9 w2008297 l2008323 w2008331 l2008334 w2008338 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w2008296 l2008322 w2008331 l2008334 w2008337 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w2008296 l2008322 w2008331 l2008334 w2008337 hR; omega))
  ·
    have l2008339 := L8 (0) (s 4 + q) (by clear * - hs2008298; omega) (by clear * - hs2008298; omega)
    have l2008340 := L8 (0) (s 4 + q - 1) (by clear * - hs2008298; omega) (by clear * - hs2008298; omega)
    exact sub2008341 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2008298
  ·
    have l2008422 := L9 (0) (s 4 + q) (by clear * - hs2008298; omega) (by clear * - hs2008298; omega)
    have l2008423 := L9 (0) (s 4 + q - 1) (by clear * - hs2008298; omega) (by clear * - hs2008298; omega)
    have A2008424 := loc2t (s 8 + q)
    have w2008425 := Wc (s 8) (s 8 + q) (by ring)
    have w2008426 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2008427 : s 8 + q = (s 1 + 1 * K) := by have hR := rT_20_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008424 (by clear * - m4 m5 m6 m7 hs2008298; omega) (by clear * - hq1 m8 hs2008298; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2008296 l2008422 w2008426 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2008296 l2008422 w2008426 hR; omega); (next => clear * - j5 j6 j7 j9 p5 p6 p7 p8 p9 g5 g6 g7 g9 w2008296 l2008422 w2008425 w2008426 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 j9 p5 p6 p7 p8 p9 g5 g6 g7 g9 w2008296 l2008422 w2008425 w2008426 hR; omega); (next => clear * - j2 j8 p2 g2 g8 w2008425 w2008426 hR; omega); (next => clear * - j3 j4 j9 p3 p4 p9 g3 g4 g9 w2008296 l2008422 w2008425 hR; omega); (next => clear * - j4 j9 p4 p9 g4 g9 w2008296 l2008422 w2008425 hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 p8 g5 g6 g7 w2008296 w2008297 l2008422 l2008423 w2008426 hR; omega)
    clear A2008424
    have l2008428 := L1 (1) (s 8 + q) (by clear * - hs2008427; omega) (by clear * - m1 hs2008427; omega)
    have l2008429 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs2008427; omega) (by clear * - hs2008427; omega)
    have A2008430 := loc2t (s 1 + q)
    have w2008431 := Wc (s 1) (s 1 + q) (by ring)
    have w2008432 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2008433 : s 1 + q = (s 3 + 0 * K) := by have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008430 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2008427; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2008432 hR; omega); (next => clear * - j1 g1 w2008432 hR; omega); (next => clear * - j3 j4 j9 p3 p4 p9 g3 g4 g9 w2008296 l2008422 w2008425 l2008428 w2008431 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w2008297 l2008423 w2008432 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w2008297 l2008423 w2008432 hR; omega); (next => clear * - j0 j2 j3 j4 k2 p1 p2 p3 p4 p0 g3 g4 w2008297 l2008423 w2008431 w2008432 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w2008296 l2008422 w2008432 hR; omega); (next => clear * - j6 j7 p1 p6 p7 p8 g6 g7 w2008426 l2008429 w2008432 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2008431 w2008432 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p9 g5 g6 g9 w2008296 l2008422 w2008425 l2008428 w2008431 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2008431 w2008432 hR; omega); (next => clear * - j5 j6 j7 j9 p5 p6 p7 p9 g5 g6 g7 g9 w2008296 l2008422 w2008425 l2008428 w2008431 hR; omega)
    clear A2008430
    have l2008434 := L3 (0) (s 1 + q) (by clear * - hs2008433; omega) (by clear * - m3 hs2008433; omega)
    have l2008435 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs2008433; omega) (by clear * - hs2008433; omega)
    have A2008436 := loc2t (s 0 + q)
    have w2008437 := Wc (s 0) (s 0 + q) (by ring)
    have w2008438 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2008439 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008436 (by clear * - hA m1 m2 m3 hs2008298 hs2008433; omega) (by clear * - m0 hs2008433; omega); rcases hR with hR | hR | hR; (next => clear * - j1 p1 g1 w2008437 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w2008296 l2008422 w2008438 hR; omega)
    clear A2008436
    have l2008440 := L2 (0) (s 0 + q) (by clear * - hs2008439; omega) (by clear * - m0 hs2008433; omega)
    have l2008441 := L1 (0) (s 0 + q - 1) (by clear * - hA m1 m2 m3 hs2008298 hs2008433; omega) (by clear * - hs2008439; omega)
    have A2008442 := loc2t (s 2 + q)
    have w2008443 := Wc (s 2) (s 2 + q) (by ring)
    have w2008444 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008442 (by clear * - hA m3 hs2008298 hs2008427 hs2008433 hs2008439; omega) (by clear * - m2 m3 hs2008298; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 j9 p3 p4 p9 g3 g4 g9 w2008296 l2008422 w2008443 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008422 w2008443 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008422 w2008443 hR; omega))
  ·
    have l2008445 := L0 (1) (s 4 + q) (by clear * - hs2008298; omega) (by clear * - hs2008298; omega)
    have l2008446 := L0 (1) (s 4 + q - 1) (by clear * - hs2008298; omega) (by clear * - hs2008298; omega)
    have A2008447 := loc2t (s 0 + q)
    have w2008448 := Wc (s 0) (s 0 + q) (by ring)
    have w2008449 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_2_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008447 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2008298; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w2008297 l2008446 w2008449 hR; omega); (next => clear * - j1 p1 g1 w2008448 hR; omega); (next => clear * - j1 p1 g1 w2008448 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008445 w2008448 hR; omega); (next => clear * - j0 j3 p3 p4 g0 g3 w2008297 l2008446 w2008449 hR; omega); (next => clear * - j0 j3 p3 p4 g0 g3 w2008297 l2008446 w2008449 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w2008297 l2008446 w2008449 hR; omega))
  ·
    have l2008450 := L1 (1) (s 4 + q) (by clear * - hs2008298; omega) (by clear * - m1 hs2008298; omega)
    have l2008451 := L0 (1) (s 4 + q - 1) (by clear * - m0 hs2008298; omega) (by clear * - hs2008298; omega)
    have A2008452 := loc2t (s 0 + q)
    have w2008453 := Wc (s 0) (s 0 + q) (by ring)
    have w2008454 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2008455 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008452 (by clear * - m4 m5 m6 m7 m8 m9 hlast hs2008298; omega) (by clear * - hq1 m0 hs2008298; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w2008453 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 p3 p4 g0 g3 w2008297 l2008451 w2008454 hR; omega); (next => clear * - j0 j3 p3 p4 g0 g3 w2008297 l2008451 w2008454 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w2008297 l2008451 w2008454 hR; omega)
    clear A2008452
    have l2008456 := L2 (0) (s 0 + q) (by clear * - hs2008455; omega) (by clear * - m2 hs2008455; omega)
    have l2008457 := L1 (0) (s 0 + q - 1) (by clear * - m4 m5 m6 m7 m8 m9 hlast hs2008298; omega) (by clear * - hs2008455; omega)
    have A2008458 := loc2t (s 5 + q)
    have w2008459 := Wc (s 5) (s 5 + q) (by ring)
    have w2008460 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2008461 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - m4 m5 m6 m7 m8 m9 hlast hs2008298 hs2008455; omega
    clear A2008458
    have l2008462 := L1 (1) (s 5 + q) (by clear * - hs2008461; omega) (by clear * - hs2008461; omega)
    have l2008463 := L1 (1) (s 5 + q - 1) (by clear * - hs2008461; omega) (by clear * - hs2008461; omega)
    have A2008464 := loc2t (s 2 + q)
    have w2008465 := Wc (s 2) (s 2 + q) (by ring)
    have w2008466 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2008467 : s 2 + q = (s 6 + 0 * K) := by have hR := rT_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008464 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2008455; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 p1 p2 p3 p4 g1 g3 w2008297 l2008451 w2008466 hR; omega); (next => clear * - j1 j3 p1 p2 p3 p4 g1 g3 w2008297 l2008451 w2008466 hR; omega); (next => clear * - j3 p3 g3 w2008465 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2008296 w2008297 l2008450 l2008451 w2008465 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2008296 w2008297 l2008450 l2008451 w2008465 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2008297 l2008451 w2008459 l2008462 w2008465 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2008297 l2008451 w2008459 l2008462 w2008465 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p2 p3 p4 g1 g3 w2008297 l2008451 w2008465 w2008466 hR; omega); (next => clear * - j5 j6 p2 p5 p6 g5 g6 w2008296 l2008450 w2008466 hR; omega); (next => clear * - j1 j3 p1 p2 p3 p4 g1 g3 w2008297 l2008451 w2008465 w2008466 hR; omega); (next => clear * - j5 j6 j7 p2 p5 p6 p7 g5 g6 g7 w2008296 l2008450 w2008466 hR; omega); (next => clear * - j1 j3 p1 p2 p3 p4 g1 g3 w2008297 l2008451 w2008465 w2008466 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w2008297 l2008451 w2008465 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w2008297 l2008451 w2008465 hR; omega)
    clear A2008464
    have l2008468 := L6 (0) (s 2 + q) (by clear * - hs2008467; omega) (by clear * - m6 hs2008467; omega)
    have l2008469 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs2008467; omega) (by clear * - hs2008467; omega)
    have A2008470 := loc2t (s 6 + q)
    have w2008471 := Wc (s 6) (s 6 + q) (by ring)
    have w2008472 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008470 (by clear * - m5 hs2008461; omega) (by clear * - m6 m7 m8 m9 hlast hs2008455; omega); clear * - j1 j3 p1 p3 p4 g1 g3 w2008297 l2008451 w2008465 l2008468 w2008471 hR; omega)
  ·
    have l2008473 := L1 (1) (s 4 + q) (by clear * - hs2008298; omega) (by clear * - hs2008298; omega)
    have l2008474 := L1 (1) (s 4 + q - 1) (by clear * - hs2008298; omega) (by clear * - hs2008298; omega)
    have A2008475 := loc2t (s 0 + q)
    have w2008476 := Wc (s 0) (s 0 + q) (by ring)
    have w2008477 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2008478 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008475 (by clear * - m4 m5 m6 m7 m8 m9 hlast hs2008298; omega) (by clear * - hq1 m0 hs2008298; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w2008476 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j4 k2 p2 p3 p4 g3 g4 w2008296 l2008473 w2008476 w2008477 hR; omega); (next => clear * - j0 j3 p3 g0 g3 w2008476 w2008477 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2008476 w2008477 hR; omega)
    clear A2008475
    have l2008479 := L2 (0) (s 0 + q) (by clear * - hs2008478; omega) (by clear * - m2 hs2008478; omega)
    have l2008480 := L1 (0) (s 0 + q - 1) (by clear * - m4 m5 m6 m7 m8 m9 hlast hs2008298; omega) (by clear * - hs2008478; omega)
    have A2008481 := loc2t (s 5 + q)
    have w2008482 := Wc (s 5) (s 5 + q) (by ring)
    have w2008483 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2008484 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - m4 m5 m6 m7 m8 m9 hlast hs2008298 hs2008478; omega
    clear A2008481
    have l2008485 := L1 (1) (s 5 + q) (by clear * - hs2008484; omega) (by clear * - hs2008484; omega)
    have l2008486 := L1 (1) (s 5 + q - 1) (by clear * - hs2008484; omega) (by clear * - hs2008484; omega)
    have A2008487 := loc2t (s 2 + q)
    have w2008488 := Wc (s 2) (s 2 + q) (by ring)
    have w2008489 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2008490 : s 2 + q = (s 6 + 0 * K) := by have hR := rT_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008487 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2008478; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p2 p3 p4 g3 g4 w2008296 l2008473 w2008489 hR; omega); (next => clear * - j3 p3 g3 w2008488 hR; omega); (next => clear * - j3 p3 g3 w2008488 hR; omega); (next => clear * - j1 j4 p1 g1 g4 w2008297 l2008474 w2008476 l2008479 w2008488 hR; omega); (next => clear * - j1 j4 p1 g1 g4 w2008297 l2008474 w2008476 l2008479 w2008488 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008473 w2008482 l2008485 w2008488 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008473 w2008482 l2008485 w2008488 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p2 p3 p4 g3 g4 w2008296 l2008473 w2008488 w2008489 hR; omega); (next => clear * - j5 j6 p2 p5 p6 g5 g6 w2008296 l2008473 w2008489 hR; omega); (next => clear * - j3 j4 p2 p3 p4 g3 g4 w2008296 l2008473 w2008488 w2008489 hR; omega); (next => clear * - j5 j6 j7 p2 p5 p6 p7 g5 g6 g7 w2008296 l2008473 w2008489 hR; omega); (next => clear * - j3 j4 p2 p3 p4 g3 g4 w2008296 l2008473 w2008488 w2008489 hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w2008296 l2008473 w2008477 l2008480 w2008488 hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w2008296 l2008473 w2008477 l2008480 w2008488 hR; omega)
    clear A2008487
    have l2008491 := L6 (0) (s 2 + q) (by clear * - hs2008490; omega) (by clear * - m6 hs2008490; omega)
    have l2008492 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs2008490; omega) (by clear * - hs2008490; omega)
    have A2008493 := loc2t (s 6 + q)
    have w2008494 := Wc (s 6) (s 6 + q) (by ring)
    have w2008495 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008493 (by clear * - m4 m5 hs2008298; omega) (by clear * - m6 m7 m8 m9 hlast hs2008478; omega); clear * - j3 j4 p3 p4 g3 g4 w2008296 l2008473 w2008488 l2008491 w2008494 hR; omega)
theorem sub3007763 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3007746 : s 0 + q = (s 2 + 0 * K))
    (hs3007753 : s 2 - q = (s 0 + 0 * K))
    (hs3007760 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3007744 := Wc (s 0) (s 0 + q) (by ring)
  have w3007745 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3007747 := L2 (0) (s 0 + q) (by clear * - hs3007746; omega) (by clear * - m2 hs3007746; omega)
  have l3007748 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3007746; omega) (by clear * - hs3007746; omega)
  have w3007751 := Wc (s 2 - q) (s 2) (by ring)
  have w3007752 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3007754 := L0 (0) (s 2 - q) (by clear * - hs3007746; omega) (by clear * - m0 hs3007746; omega)
  have l3007755 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3007746; omega) (by clear * - hs3007746; omega)
  have w3007758 := Wc (s 8) (s 8 + q) (by ring)
  have w3007759 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3007761 := L0 (1) (s 8 + q) (by clear * - hs3007760; omega) (by clear * - hs3007760; omega)
  have l3007762 := L0 (1) (s 8 + q - 1) (by clear * - hs3007760; omega) (by clear * - hs3007760; omega)
  have A3007764 := loc2t (s 9 + q)
  have w3007765 := Wc (s 9) (s 9 + q) (by ring)
  have w3007766 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs3007767 : s 9 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007764 (by clear * - m8 hs3007760; omega) (by clear * - m9 hlast hs3007746; omega); rcases hR with hR | hR | hR; (next => clear * - j8 j9 p9 g8 g9 w3007759 l3007762 w3007765 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3007764
  rcases hs3007767 with hs3007767 | hs3007767
  ·
    have l3007768 := L1 (1) (s 9 + q) (by clear * - hs3007767; omega) (by clear * - m1 hs3007767; omega)
    have l3007769 := L0 (1) (s 9 + q - 1) (by clear * - m8 hs3007760; omega) (by clear * - hs3007767; omega)
    have A3007770 := loc2u (s 1 - q)
    have w3007771 := Wc (s 1 - q) (s 1) (by ring)
    have w3007772 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3007773 : s 1 - q = (s 9 - 1 * K) := by clear * - hs3007767; omega
    clear A3007770
    have l3007774 := L9 (-1) (s 1 - q) (by clear * - hs3007767; omega) (by clear * - m9 hlast hs3007767; omega)
    have l3007775 := L8 (-1) (s 1 - q - 1) (by clear * - hs3007760; omega) (by clear * - hs3007767; omega)
    have A3007776 := loc2u (s 0 - q)
    have w3007777 := Wc (s 0 - q) (s 0) (by ring)
    have w3007778 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3007779 : s 0 - q = (s 6 - 1 * K) ∨ s 0 - q = (s 7 - 1 * K) := by have hR := rU_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007776 (by clear * - hq1 hs3007746; omega) (by clear * - hs3007760; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 j9 p9 p0 g8 g9 w3007744 l3007747 w3007759 l3007762 w3007778 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w3007745 l3007748 w3007777 w3007778 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007777 w3007778 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3007744 l3007747 w3007777 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3007744 l3007747 w3007777 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3007759 l3007762 w3007777 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k5 p1 p2 p3 p4 p5 g1 g3 g4 w3007777 w3007778 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3007759 l3007762 w3007777 w3007778 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w3007745 l3007748 w3007758 l3007761 w3007778 hR; omega)
    clear A3007776
    rcases hs3007779 with hs3007779 | hs3007779
    ·
      have l3007780 := L6 (-1) (s 0 - q) (by clear * - hs3007779; omega) (by clear * - m6 hs3007779; omega)
      have l3007781 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3007779; omega) (by clear * - hs3007779; omega)
      have A3007782 := loc2t (s 5 + q)
      have w3007783 := Wc (s 5) (s 5 + q) (by ring)
      have w3007784 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3007785 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007782 (by clear * - hA m1 m2 m3 m4 hs3007746 hs3007760 hs3007779; omega) (by clear * - m5 hs3007779; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 g1 g3 g4 g5 w3007777 w3007778 l3007780 l3007781 w3007784 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 g1 g3 g4 g5 w3007777 w3007778 l3007780 l3007781 w3007784 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p8 g1 g3 g4 g5 w3007759 l3007762 w3007778 l3007781 w3007784 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p8 g1 g3 g4 g5 w3007759 l3007762 w3007778 l3007781 w3007784 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 g1 g3 g4 g5 w3007758 l3007761 w3007778 l3007781 w3007784 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 g1 g3 g4 g5 w3007758 l3007761 w3007778 l3007781 w3007784 hR; omega); (next => clear * - hR; omega)
      clear A3007782
      have l3007786 := L9 (0) (s 5 + q) (by clear * - hs3007785; omega) (by clear * - hs3007785; omega)
      have l3007787 := L9 (0) (s 5 + q - 1) (by clear * - hs3007785; omega) (by clear * - hs3007785; omega)
      have A3007788 := loc2t (s 6 + q)
      have w3007789 := Wc (s 6) (s 6 + q) (by ring)
      have w3007790 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3007791 : s 6 + q = (s 0 + 1 * K) := by clear * - hs3007779; omega
      clear A3007788
      have l3007792 := L0 (1) (s 6 + q) (by clear * - hs3007779; omega) (by clear * - m6 m7 hs3007760; omega)
      have l3007793 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3007779; omega) (by clear * - hs3007779; omega)
      have A3007794 := loc2t (s 7 + q)
      have w3007795 := Wc (s 7) (s 7 + q) (by ring)
      have w3007796 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs3007797 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m6 m7 hs3007760 hs3007779; omega
      clear A3007794
      have l3007798 := L0 (1) (s 7 + q) (by clear * - hs3007797; omega) (by clear * - hs3007797; omega)
      have l3007799 := L0 (1) (s 7 + q - 1) (by clear * - hs3007797; omega) (by clear * - hs3007797; omega)
      have A3007800 := loc2u (s 4 - q)
      have w3007801 := Wc (s 4 - q) (s 4) (by ring)
      have w3007802 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs3007803 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007800 (by clear * - m2 m3 hs3007746; omega) (by clear * - hA m1 m4 m5 hs3007746 hs3007760 hs3007779; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p5 p0 g1 g3 w3007784 l3007787 w3007801 w3007802 hR; omega); (next => clear * - j0 j2 j3 j5 k2 p2 p3 p4 p5 g3 g5 w3007778 l3007781 w3007801 w3007802 hR; omega); (next => clear * - hR; omega)
      clear A3007800
      have l3007804 := L1 (0) (s 4 - q) (by clear * - hs3007803; omega) (by clear * - hs3007803; omega)
      have l3007805 := L1 (0) (s 4 - q - 1) (by clear * - hs3007803; omega) (by clear * - hs3007803; omega)
      have A3007806 := loc2t (s 1 + q)
      have w3007807 := Wc (s 1) (s 1 + q) (by ring)
      have w3007808 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3007809 : s 1 + q = (s 3 + 0 * K) := by have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007806 (by clear * - hs3007746 hs3007760; omega) (by clear * - hs3007803; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w3007801 l3007804 w3007807 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j5 k2 p1 p2 p3 p5 g3 g5 w3007778 l3007781 w3007801 l3007804 w3007808 hR; omega)
      clear A3007806
      have l3007810 := L3 (0) (s 1 + q) (by clear * - hs3007809; omega) (by clear * - hs3007803; omega)
      have l3007811 := L2 (0) (s 1 + q - 1) (by clear * - hs3007746 hs3007760; omega) (by clear * - hs3007809; omega)
      have A3007812 := loc2t (s 2 + q)
      have w3007813 := Wc (s 2) (s 2 + q) (by ring)
      have w3007814 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007812 (by clear * - hA m4 m5 hs3007746 hs3007767 hs3007791 hs3007803; omega) (by clear * - m2 m3 m4 m5 hs3007791; omega); clear * - j3 j4 p3 p4 p5 g3 g4 w3007784 l3007787 w3007813 hR; omega)
    ·
      have l3007815 := L7 (-1) (s 0 - q) (by clear * - hs3007779; omega) (by clear * - hs3007760; omega)
      have l3007816 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3007779; omega) (by clear * - hs3007779; omega)
      have A3007817 := loc2t (s 2 + q)
      have w3007818 := Wc (s 2) (s 2 + q) (by ring)
      have w3007819 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3007820 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007817 (by clear * - hA m2 m3 m4 m5 m6 hs3007746 hs3007779; omega) (by clear * - m2 m3 m4 m5 m6 hs3007779; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3007758 l3007761 w3007819 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3007758 l3007761 w3007819 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p2 p9 g1 g9 w3007744 l3007747 w3007818 w3007819 hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3007744 l3007747 w3007759 l3007762 w3007818 hR; omega)
      clear A3007817
      have l3007821 := L8 (0) (s 2 + q) (by clear * - hs3007820; omega) (by clear * - hs3007820; omega)
      have l3007822 := L8 (0) (s 2 + q - 1) (by clear * - hs3007820; omega) (by clear * - hs3007820; omega)
      have A3007823 := loc2t (s 4 + q)
      have w3007824 := Wc (s 4) (s 4 + q) (by ring)
      have w3007825 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007823 (by clear * - m2 m3 hs3007820; omega) (by clear * - m4 m5 m6 hs3007779; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w3007818 l3007821 w3007824 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3007778 l3007816 w3007824 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3007778 l3007816 w3007824 hR; omega))
  ·
    have l3007826 := L1 (1) (s 9 + q) (by clear * - hs3007767; omega) (by clear * - hs3007767; omega)
    have l3007827 := L1 (1) (s 9 + q - 1) (by clear * - hs3007767; omega) (by clear * - hs3007767; omega)
    have A3007828 := loc2u (s 1 - q)
    have w3007829 := Wc (s 1 - q) (s 1) (by ring)
    have w3007830 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3007831 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)) := by clear * - hs3007760 hs3007767; omega
    clear A3007828
    have l3007832 := L8 (-1) (s 1 - q) (by clear * - hs3007760; omega) (by clear * - hs3007767; omega)
    have l3007833 := L8 (-1) (s 1 - q - 1) (by clear * - hs3007760; omega) (by clear * - hs3007767; omega)
    have A3007834 := loc2u (s 4 - q)
    have w3007835 := Wc (s 4 - q) (s 4) (by ring)
    have w3007836 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007834 (by clear * - m2 m3 hs3007746; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w3007744 l3007747 w3007835 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 p9 g5 g6 g7 w3007758 w3007759 l3007761 l3007762 w3007766 l3007827 w3007835 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 p9 g5 g6 g7 w3007758 w3007759 l3007761 l3007762 w3007766 l3007827 w3007835 hR; omega); (next => clear * - j1 j4 p1 g1 g4 w3007744 l3007747 w3007835 w3007836 hR; omega); (next => clear * - j3 p3 p4 g3 w3007836 hR; omega); (next => clear * - j3 p3 p4 g3 w3007836 hR; omega); (next => clear * - j4 p4 g4 w3007835 hR; omega))

theorem sub3007756 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3007746 : s 0 + q = (s 2 + 0 * K))
    (hs3007753 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3007744 := Wc (s 0) (s 0 + q) (by ring)
  have w3007745 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3007747 := L2 (0) (s 0 + q) (by clear * - hs3007746; omega) (by clear * - m2 hs3007746; omega)
  have l3007748 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3007746; omega) (by clear * - hs3007746; omega)
  have w3007751 := Wc (s 2 - q) (s 2) (by ring)
  have w3007752 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3007754 := L0 (0) (s 2 - q) (by clear * - hs3007746; omega) (by clear * - m0 hs3007746; omega)
  have l3007755 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3007746; omega) (by clear * - hs3007746; omega)
  have A3007757 := loc2t (s 8 + q)
  have w3007758 := Wc (s 8) (s 8 + q) (by ring)
  have w3007759 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs3007760 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007757 (by clear * - hq1 hq2; omega) (by clear * - m8 m9 hlast hs3007746; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w3007759 hR; omega); (next => clear * - j8 g8 w3007759 hR; omega); (next => clear * - j9 p9 g9 w3007758 hR; omega); (next => clear * - j1 j8 p1 p0 g1 g8 w3007745 l3007748 w3007758 w3007759 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3007745 l3007748 w3007759 hR; omega)
  clear A3007757
  rcases hs3007760 with hs3007760 | hs3007760
  ·
    have l3007761 := L0 (1) (s 8 + q) (by clear * - hs3007760; omega) (by clear * - hs3007760; omega)
    have l3007762 := L0 (1) (s 8 + q - 1) (by clear * - hs3007760; omega) (by clear * - hs3007760; omega)
    exact sub3007763 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3007746 hs3007753 hs3007760
  ·
    have l3007837 := L1 (1) (s 8 + q) (by clear * - hs3007760; omega) (by clear * - m1 hs3007760; omega)
    have l3007838 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs3007760; omega) (by clear * - hs3007760; omega)
    have A3007839 := loc2t (s 9 + q)
    have w3007840 := Wc (s 9) (s 9 + q) (by ring)
    have w3007841 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs3007842 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by clear * - m8 m9 hlast hs3007746 hs3007760; omega
    clear A3007839
    have l3007843 := L1 (1) (s 9 + q) (by clear * - hs3007842; omega) (by clear * - hs3007842; omega)
    have l3007844 := L1 (1) (s 9 + q - 1) (by clear * - hs3007842; omega) (by clear * - hs3007842; omega)
    have A3007845 := loc2u (s 1 - q)
    have w3007846 := Wc (s 1 - q) (s 1) (by ring)
    have w3007847 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3007848 : s 1 - q = (s 8 - 1 * K) := by clear * - hs3007760; omega
    clear A3007845
    have l3007849 := L8 (-1) (s 1 - q) (by clear * - hs3007760; omega) (by clear * - hs3007842; omega)
    have l3007850 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs3007760; omega) (by clear * - hs3007848; omega)
    have A3007851 := loc2u (s 0 - q)
    have w3007852 := Wc (s 0 - q) (s 0) (by ring)
    have w3007853 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3007854 : s 0 - q = (s 6 - 1 * K) ∨ s 0 - q = (s 7 - 1 * K) := by have hR := rU_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007851 (by clear * - hq1 hs3007746; omega) (by clear * - m0 hs3007760; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j9 p1 p9 p0 g1 g9 w3007744 l3007747 w3007758 l3007837 w3007853 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w3007745 l3007748 w3007852 w3007853 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007852 w3007853 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w3007852 w3007853 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3007744 l3007747 w3007852 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3007759 l3007838 w3007852 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k5 p1 p2 p3 p4 p5 g1 g3 g4 w3007852 w3007853 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p9 p0 g1 g9 w3007758 l3007837 w3007852 w3007853 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p8 p9 p0 g1 g9 w3007758 w3007759 l3007837 l3007838 w3007853 hR; omega)
    clear A3007851
    rcases hs3007854 with hs3007854 | hs3007854
    ·
      have l3007855 := L6 (-1) (s 0 - q) (by clear * - hs3007854; omega) (by clear * - m6 hs3007854; omega)
      have l3007856 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3007854; omega) (by clear * - hs3007854; omega)
      have A3007857 := loc2t (s 5 + q)
      have w3007858 := Wc (s 5) (s 5 + q) (by ring)
      have w3007859 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3007860 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007857 (by clear * - hA m2 m3 m4 m6 m7 m8 hs3007746 hs3007842 hs3007854; omega) (by clear * - m5 hs3007854; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 g1 g3 g4 g5 w3007852 w3007853 l3007855 l3007856 w3007859 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 g1 g3 g4 g5 w3007852 w3007853 l3007855 l3007856 w3007859 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p8 g1 g3 g4 g5 w3007759 l3007838 w3007853 l3007856 w3007859 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p8 g1 g3 g4 g5 w3007759 l3007838 w3007853 l3007856 w3007859 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3007853 l3007856 w3007859 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3007853 l3007856 w3007859 hR; omega); (next => clear * - hR; omega)
      clear A3007857
      have l3007861 := L9 (0) (s 5 + q) (by clear * - hs3007860; omega) (by clear * - hs3007860; omega)
      have l3007862 := L9 (0) (s 5 + q - 1) (by clear * - hs3007860; omega) (by clear * - hs3007860; omega)
      have A3007863 := loc2t (s 6 + q)
      have w3007864 := Wc (s 6) (s 6 + q) (by ring)
      have w3007865 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3007866 : s 6 + q = (s 0 + 1 * K) := by clear * - hs3007854; omega
      clear A3007863
      have l3007867 := L0 (1) (s 6 + q) (by clear * - hs3007854; omega) (by clear * - m6 m7 hs3007760; omega)
      have l3007868 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3007854; omega) (by clear * - hs3007854; omega)
      have A3007869 := loc2t (s 7 + q)
      have w3007870 := Wc (s 7) (s 7 + q) (by ring)
      have w3007871 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs3007872 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m6 m7 hs3007760 hs3007866; omega
      clear A3007869
      have l3007873 := L0 (1) (s 7 + q) (by clear * - hs3007872; omega) (by clear * - hs3007872; omega)
      have l3007874 := L0 (1) (s 7 + q - 1) (by clear * - hs3007872; omega) (by clear * - hs3007872; omega)
      have A3007875 := loc2u (s 4 - q)
      have w3007876 := Wc (s 4 - q) (s 4) (by ring)
      have w3007877 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007875 (by clear * - m2 m3 hs3007746; omega) (by clear * - hA m4 m5 m6 m7 m8 hs3007746 hs3007842 hs3007866; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p5 p0 g1 g3 w3007859 l3007862 w3007876 w3007877 hR; omega); (next => clear * - j0 j2 j3 j5 k2 p2 p3 p4 p5 g3 g5 w3007853 l3007856 w3007876 w3007877 hR; omega); (next => clear * - j5 j9 p5 p9 p0 g5 g9 w3007758 l3007837 w3007853 l3007856 w3007876 hR; omega))
    ·
      have l3007878 := L7 (-1) (s 0 - q) (by clear * - hs3007854; omega) (by clear * - m0 hs3007848; omega)
      have l3007879 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3007854; omega) (by clear * - hs3007854; omega)
      have A3007880 := loc2t (s 2 + q)
      have w3007881 := Wc (s 2) (s 2 + q) (by ring)
      have w3007882 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3007883 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007880 (by clear * - hA m2 m3 m4 m5 m6 hs3007746 hs3007854; omega) (by clear * - hq1 hs3007746; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p2 p8 p9 p0 g8 g9 w3007745 l3007748 w3007882 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3007744 l3007747 w3007881 w3007882 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p9 g1 g9 w3007744 l3007747 w3007758 l3007837 w3007881 hR; omega); (next => clear * - j1 j9 p1 p9 g1 g9 w3007744 l3007747 w3007758 l3007837 w3007881 hR; omega)
      clear A3007880
      have l3007884 := L8 (0) (s 2 + q) (by clear * - hs3007883; omega) (by clear * - hs3007883; omega)
      have l3007885 := L8 (0) (s 2 + q - 1) (by clear * - hs3007883; omega) (by clear * - hs3007883; omega)
      have A3007886 := loc2t (s 4 + q)
      have w3007887 := Wc (s 4) (s 4 + q) (by ring)
      have w3007888 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007886 (by clear * - m2 m3 hs3007883; omega) (by clear * - m4 m5 m6 hs3007854; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w3007881 l3007884 w3007887 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3007853 l3007879 w3007887 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3007853 l3007879 w3007887 hR; omega))

theorem sub3007749 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3007746 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3007744 := Wc (s 0) (s 0 + q) (by ring)
  have w3007745 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3007747 := L2 (0) (s 0 + q) (by clear * - hs3007746; omega) (by clear * - m2 hs3007746; omega)
  have l3007748 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3007746; omega) (by clear * - hs3007746; omega)
  have A3007750 := loc2u (s 2 - q)
  have w3007751 := Wc (s 2 - q) (s 2) (by ring)
  have w3007752 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs3007753 : s 2 - q = (s 0 + 0 * K) := by clear * - hs3007746; omega
  clear A3007750
  have l3007754 := L0 (0) (s 2 - q) (by clear * - hs3007746; omega) (by clear * - m0 hs3007746; omega)
  have l3007755 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3007746; omega) (by clear * - hs3007746; omega)
  exact sub3007756 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3007746 hs3007753

theorem sub3007742 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3007743 := loc2t (s 0 + q)
  have w3007744 := Wc (s 0) (s 0 + q) (by ring)
  have w3007745 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3007746 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007743 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k5 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g8 g9 w3007745 hR; omega); (next => clear * - j1 p1 g1 w3007744 hR; omega); (next => clear * - j1 p1 g1 w3007744 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k5 k6 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g4 g8 g9 w3007744 w3007745 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007744 w3007745 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007744 w3007745 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007744 w3007745 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007744 w3007745 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k5 p1 p2 p3 p4 p5 g1 g3 g4 w3007744 w3007745 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k7 p7 p8 p9 p0 g8 g9 w3007744 w3007745 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3007745 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3007744 w3007745 hR; omega); (next => clear * - j9 p9 p0 g9 w3007745 hR; omega); (next => clear * - j9 p9 p0 g9 w3007745 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k5 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g8 g9 w3007744 hR; omega)
  clear A3007743
  rcases hs3007746 with hs3007746 | hs3007746 | hs3007746 | hs3007746
  ·
    have l3007747 := L2 (0) (s 0 + q) (by clear * - hs3007746; omega) (by clear * - m2 hs3007746; omega)
    have l3007748 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3007746; omega) (by clear * - hs3007746; omega)
    exact sub3007749 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3007746
  ·
    have l3007889 := L5 (0) (s 0 + q) (by clear * - hs3007746; omega) (by clear * - m5 hs3007746; omega)
    have l3007890 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3007746; omega) (by clear * - hs3007746; omega)
    have A3007891 := loc2u (s 0 - q)
    have w3007892 := Wc (s 0 - q) (s 0) (by ring)
    have w3007893 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007891 (by clear * - hq1 hs3007746; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007744 w3007745 l3007889 l3007890 w3007893 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007744 w3007745 l3007889 l3007890 w3007893 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007745 l3007890 w3007892 w3007893 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 k2 p1 p2 p3 p4 p6 g1 g3 g4 g6 w3007744 w3007745 l3007889 l3007890 w3007893 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007745 l3007890 w3007892 w3007893 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 j7 k2 p1 p2 p3 p4 p6 p7 g1 g3 g4 g6 g7 w3007744 w3007745 l3007889 l3007890 w3007893 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007745 l3007890 w3007892 w3007893 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w3007745 l3007890 w3007892 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w3007745 l3007890 w3007892 hR; omega))
  ·
    have l3007894 := L6 (0) (s 0 + q) (by clear * - hs3007746; omega) (by clear * - m6 hs3007746; omega)
    have l3007895 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3007746; omega) (by clear * - hs3007746; omega)
    have A3007896 := loc2t (s 5 + q)
    have w3007897 := Wc (s 5) (s 5 + q) (by ring)
    have w3007898 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3007899 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007896 (by clear * - m0 m1 m2 m3 m4 hs3007746; omega) (by clear * - hq1 m5 hs3007746; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 g1 g3 g4 g5 w3007744 w3007745 l3007894 l3007895 w3007898 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 g1 g3 g4 g5 w3007744 w3007745 l3007894 l3007895 w3007898 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j7 k2 p1 p2 p3 p4 p5 p7 g1 g3 g4 g7 w3007744 w3007745 l3007894 l3007895 w3007897 w3007898 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j7 k2 p1 p2 p3 p4 p5 p7 g1 g3 g4 g5 g7 w3007744 w3007745 l3007894 l3007895 w3007898 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3007745 l3007895 w3007898 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3007745 l3007895 w3007898 hR; omega); (next => clear * - hR; omega)
    clear A3007896
    have l3007900 := L9 (0) (s 5 + q) (by clear * - hs3007899; omega) (by clear * - hs3007899; omega)
    have l3007901 := L9 (0) (s 5 + q - 1) (by clear * - hs3007899; omega) (by clear * - hs3007899; omega)
    have A3007902 := loc2t (s 6 + q)
    have w3007903 := Wc (s 6) (s 6 + q) (by ring)
    have w3007904 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007902 (by clear * - m5 hs3007899; omega) (by clear * - hq1 hs3007746; omega); clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p5 p0 g1 g3 g4 w3007744 l3007894 w3007898 l3007901 w3007903 hR; omega)
  ·
    have l3007905 := L7 (0) (s 0 + q) (by clear * - hs3007746; omega) (by clear * - m7 hs3007746; omega)
    have l3007906 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3007746; omega) (by clear * - hs3007746; omega)
    have A3007907 := loc2t (s 4 + q)
    have w3007908 := Wc (s 4) (s 4 + q) (by ring)
    have w3007909 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007907 (by clear * - m0 m1 m2 m3 hs3007746; omega) (by clear * - hq1 m4 m5 m6 hs3007746; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 k2 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 g6 w3007744 w3007745 l3007905 l3007906 w3007908 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p9 p0 g5 g6 g9 w3007745 l3007906 w3007908 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p9 p0 g5 g6 g9 w3007745 l3007906 w3007908 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3007745 l3007906 w3007908 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3007745 l3007906 w3007908 hR; omega))
theorem sub3808 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    (hs3749 : s 0 + q = (s 6 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3747 := Wc (s 0) (s 0 + q) (by ring)
  have w3748 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3806 := L6 (0) (s 0 + q) (by clear * - hs3749; omega) (by clear * - m6 hs3749; omega)
  have l3807 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3749; omega) (by clear * - hs3749; omega)
  have A3809 := loc2u (s 6 - q)
  have w3810 := Wc (s 6 - q) (s 6) (by ring)
  have w3811 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have hs3812 : s 6 - q = (s 0 + 0 * K) := by clear * - hs3749; omega
  clear A3809
  have l3813 := L0 (0) (s 6 - q) (by clear * - hs3749; omega) (by clear * - m0 hs3749; omega)
  have l3814 := L9 (-1) (s 6 - q - 1) (by clear * - m9 hlast hs3749; omega) (by clear * - hs3749; omega)
  have A3815 := loc2t (s 1 + q)
  have w3816 := Wc (s 1) (s 1 + q) (by ring)
  have w3817 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs3818 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ s 1 + q = (s 7 + 0 * K) ∨ ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3815 (by clear * - m0 hs3749; omega) (by clear * - hq1 m1 m2 m3 m4 m5 hs3749; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g7 g8 g9 w3817 hR; omega); (next => clear * - j1 j8 p8 g1 g8 w3816 w3817 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w3817 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w3817 hR; omega); (next => clear * - hR; omega)
  clear A3815
  rcases hs3818 with hs3818 | hs3818 | hs3818
  ·
    have l3819 := L6 (0) (s 1 + q) (by clear * - hs3818; omega) (by clear * - hs3818; omega)
    have l3820 := L6 (0) (s 1 + q - 1) (by clear * - hs3818; omega) (by clear * - hs3818; omega)
    have A3821 := loc2t (s 7 + q)
    have w3822 := Wc (s 7) (s 7 + q) (by ring)
    have w3823 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3824 : s 7 + q = (s 3 + 1 * K) ∨ s 7 + q = (s 4 + 1 * K) := by have hR := rT_16_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3821 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3749; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3823 hR; omega); (next => clear * - j7 g7 w3823 hR; omega); (next => clear * - j0 j9 p7 p9 p0 g0 g9 w3747 l3806 w3823 hR; omega); (next => clear * - j0 j9 p7 p9 p0 g0 g9 w3747 l3806 w3823 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3822 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3816 l3819 w3822 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3816 l3819 w3822 hR; omega); (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w3747 l3806 w3816 l3819 w3822 hR; omega); (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w3747 l3806 w3816 l3819 w3822 hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w3816 l3819 w3822 hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w3816 l3819 w3822 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w3747 l3806 w3822 w3823 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p7 g1 g3 g4 g5 w3747 w3748 l3806 l3807 w3823 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p7 g1 g3 g4 g5 w3747 w3748 l3806 l3807 w3823 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3748 l3807 w3822 hR; omega)
    clear A3821
    rcases hs3824 with hs3824 | hs3824
    ·
      have l3825 := L3 (1) (s 7 + q) (by clear * - hs3824; omega) (by clear * - m3 hs3824; omega)
      have l3826 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs3824; omega) (by clear * - hs3824; omega)
      have A3827 := loc2t (s 2 + q)
      have w3828 := Wc (s 2) (s 2 + q) (by ring)
      have w3829 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3830 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 hs3818 hs3824; omega
      clear A3827
      have l3831 := L6 (0) (s 2 + q) (by clear * - hs3830; omega) (by clear * - hs3830; omega)
      have l3832 := L6 (0) (s 2 + q - 1) (by clear * - hs3830; omega) (by clear * - hs3830; omega)
      have A3833 := loc2t (s 3 + q)
      have w3834 := Wc (s 3) (s 3 + q) (by ring)
      have w3835 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3833 (by clear * - m1 m2 hs3818; omega) (by clear * - hq1 hs3824; omega); clear * - j0 j4 j5 j8 j9 k5 p4 p5 p8 p9 p0 g4 g8 g9 w3747 w3748 l3806 l3807 w3822 l3825 w3834 hR; omega)
    ·
      have l3836 := L4 (1) (s 7 + q) (by clear * - hs3824; omega) (by clear * - m4 hs3824; omega)
      have l3837 := L3 (1) (s 7 + q - 1) (by clear * - m3 hs3824; omega) (by clear * - hs3824; omega)
      have A3838 := loc2t (s 2 + q)
      have w3839 := Wc (s 2) (s 2 + q) (by ring)
      have w3840 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3841 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 hs3818 hs3824; omega
      clear A3838
      have l3842 := L6 (0) (s 2 + q) (by clear * - hs3841; omega) (by clear * - hs3841; omega)
      have l3843 := L6 (0) (s 2 + q - 1) (by clear * - hs3841; omega) (by clear * - hs3841; omega)
      have A3844 := loc2t (s 3 + q)
      have w3845 := Wc (s 3) (s 3 + q) (by ring)
      have w3846 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3847 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 hs3818 hs3824; omega
      clear A3844
      have l3848 := L6 (0) (s 3 + q) (by clear * - hs3847; omega) (by clear * - hs3847; omega)
      have l3849 := L6 (0) (s 3 + q - 1) (by clear * - hs3847; omega) (by clear * - hs3847; omega)
      have A3850 := loc2t (s 4 + q)
      have w3851 := Wc (s 4) (s 4 + q) (by ring)
      have w3852 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3850 (by clear * - m1 m2 m3 hs3818; omega) (by clear * - hq1 hs3824; omega); clear * - j3 j4 p3 p4 g3 g4 w3839 l3842 w3851 hR; omega)
  ·
    have l3853 := L7 (0) (s 1 + q) (by clear * - hs3818; omega) (by clear * - m7 hs3818; omega)
    have l3854 := L6 (0) (s 1 + q - 1) (by clear * - m0 hs3749; omega) (by clear * - hs3818; omega)
    have A3855 := loc2t (s 6 + q)
    have w3856 := Wc (s 6) (s 6 + q) (by ring)
    have w3857 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3855 (by clear * - m1 m2 m3 m4 m5 hs3818; omega) (by clear * - hq1 hs3749; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j7 p7 g7 w3856 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3747 l3806 w3856 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3747 l3806 w3856 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j8 j9 k2 k5 p2 p3 p4 p5 p8 p9 p0 g3 g4 g8 g9 w3747 w3748 l3806 l3807 w3816 l3853 w3856 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j8 j9 k2 k5 p2 p3 p4 p5 p8 p9 p0 g3 g4 g8 g9 w3747 w3748 l3806 l3807 w3816 l3853 w3856 hR; omega))
  ·
    have l3858 := L9 (0) (s 1 + q) (by clear * - hs3818; omega) (by clear * - hs3818; omega)
    have l3859 := L9 (0) (s 1 + q - 1) (by clear * - hs3818; omega) (by clear * - hs3818; omega)
    have A3860 := loc2t (s 2 + q)
    have w3861 := Wc (s 2) (s 2 + q) (by ring)
    have w3862 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3863 : ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 hs3749 hs3818; omega
    clear A3860
    have l3864 := L9 (0) (s 2 + q) (by clear * - hs3863; omega) (by clear * - hs3863; omega)
    have l3865 := L9 (0) (s 2 + q - 1) (by clear * - hs3863; omega) (by clear * - hs3863; omega)
    have A3866 := loc2t (s 3 + q)
    have w3867 := Wc (s 3) (s 3 + q) (by ring)
    have w3868 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3869 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 hs3749 hs3818; omega
    clear A3866
    have l3870 := L9 (0) (s 3 + q) (by clear * - hs3869; omega) (by clear * - hs3869; omega)
    have l3871 := L9 (0) (s 3 + q - 1) (by clear * - hs3869; omega) (by clear * - hs3869; omega)
    have A3872 := loc2t (s 4 + q)
    have w3873 := Wc (s 4) (s 4 + q) (by ring)
    have w3874 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3872 (by clear * - m1 m2 m3 hs3818; omega) (by clear * - hq1 m4 m5 hs3749; omega); clear * - j3 j4 p3 p4 g3 g4 w3861 l3864 w3873 hR; omega)

theorem sub3745 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3746 := loc2t (s 0 + q)
  have w3747 := Wc (s 0) (s 0 + q) (by ring)
  have w3748 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3749 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3746 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w3747 hR; omega); (next => clear * - j1 p1 g1 w3747 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3747 w3748 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3747 w3748 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3747 w3748 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3747 w3748 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k5 p1 p2 p3 p4 p5 g1 g3 g4 w3747 w3748 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3747 w3748 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g7 w3747 w3748 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3747 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3747 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3746
  rcases hs3749 with hs3749 | hs3749 | hs3749 | hs3749 | hs3749 | hs3749 | hs3749 | hs3749
  ·
    have l3750 := L0 (0) (s 0 + q) (by clear * - hs3749; omega) (by clear * - hs3749; omega)
    have l3751 := L0 (0) (s 0 + q - 1) (by clear * - hs3749; omega) (by clear * - hs3749; omega)
    have A3752 := loc2t (s 7 + q)
    have w3753 := Wc (s 7) (s 7 + q) (by ring)
    have w3754 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3755 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3752 (by clear * - hs3749; omega) (by clear * - m7 m8 m9 hlast hs3749; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3754 hR; omega); (next => clear * - j7 g7 w3754 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w3753 w3754 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3753 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w3753 w3754 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g7 w3748 l3751 w3753 hR; omega)
    clear A3752
    have l3756 := L8 (0) (s 7 + q) (by clear * - hs3755; omega) (by clear * - hs3755; omega)
    have l3757 := L8 (0) (s 7 + q - 1) (by clear * - hs3755; omega) (by clear * - hs3755; omega)
    have A3758 := loc2t (s 1 + q)
    have w3759 := Wc (s 1) (s 1 + q) (by ring)
    have w3760 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3758 (by clear * - hA m9 hlast hs3749 hs3755; omega) (by clear * - m1 m2 m3 m4 m5 m6 hs3755; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p2 p3 p4 p5 p6 p7 g1 g3 g4 g7 w3748 l3751 w3760 hR; omega); (next => clear * - j1 j7 g1 g7 w3754 l3757 w3759 w3760 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w3760 hR; omega))
  ·
    have l3761 := L2 (0) (s 0 + q) (by clear * - hs3749; omega) (by clear * - m2 hs3749; omega)
    have l3762 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3749; omega) (by clear * - hs3749; omega)
    have A3763 := loc2t (s 7 + q)
    have w3764 := Wc (s 7) (s 7 + q) (by ring)
    have w3765 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3766 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3763 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3749; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3765 hR; omega); (next => clear * - j7 g7 w3765 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w3764 w3765 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3764 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w3764 w3765 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g7 g8 g9 w3764 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p2 p8 p9 p0 g8 g9 w3747 l3761 w3764 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3748 l3762 w3764 hR; omega)
    clear A3763
    have l3767 := L8 (0) (s 7 + q) (by clear * - hs3766; omega) (by clear * - hs3766; omega)
    have l3768 := L8 (0) (s 7 + q - 1) (by clear * - hs3766; omega) (by clear * - hs3766; omega)
    have A3769 := loc2t (s 2 + q)
    have w3770 := Wc (s 2) (s 2 + q) (by ring)
    have w3771 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3769 (by clear * - hA m0 m1 m9 hlast hs3749 hs3766; omega) (by clear * - m2 m3 m4 m5 m6 hs3766; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 j9 k5 k6 p3 p4 p5 p6 p7 p9 p0 g3 g4 g7 g9 w3747 l3761 w3765 l3768 w3770 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3747 l3761 w3770 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3747 l3761 w3770 hR; omega))
  ·
    have l3772 := L2 (0) (s 0 + q) (by clear * - hs3749; omega) (by clear * - hs3749; omega)
    have l3773 := L2 (0) (s 0 + q - 1) (by clear * - hs3749; omega) (by clear * - hs3749; omega)
    have A3774 := loc2t (s 7 + q)
    have w3775 := Wc (s 7) (s 7 + q) (by ring)
    have w3776 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3777 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3774 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3749; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3776 hR; omega); (next => clear * - j7 g7 w3776 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w3775 w3776 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3775 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k5 k6 p3 p4 p5 p6 p7 g3 g4 g7 w3747 w3748 l3772 l3773 w3775 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k5 k6 p3 p4 p5 p6 p7 g3 g4 g7 w3747 w3748 l3772 l3773 w3775 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p2 p8 p9 p0 g8 g9 w3747 l3772 w3775 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p2 p8 p9 p0 g8 g9 w3747 l3772 w3775 hR; omega); (next => clear * - j1 j7 p1 g1 g7 w3747 l3772 w3775 w3776 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k5 k6 p3 p4 p5 p6 p7 g3 g4 g7 w3747 w3748 l3772 l3773 w3775 hR; omega)
    clear A3774
    have l3778 := L8 (0) (s 7 + q) (by clear * - hs3777; omega) (by clear * - hs3777; omega)
    have l3779 := L8 (0) (s 7 + q - 1) (by clear * - hs3777; omega) (by clear * - hs3777; omega)
    have A3780 := loc2t (s 2 + q)
    have w3781 := Wc (s 2) (s 2 + q) (by ring)
    have w3782 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3783 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by have hR := rT_6_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3780 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 m6 hs3749 hs3777; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 p3 g3 w3781 hR; omega); (next => clear * - j3 p3 g3 w3781 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3781 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3781 hR; omega); (next => clear * - j0 j2 j3 j4 k2 p3 p4 g3 g4 w3747 w3748 l3772 l3773 w3782 hR; omega); (next => clear * - j0 j3 j4 j5 k5 p3 p4 p5 g3 g4 w3747 w3748 l3772 l3773 w3781 hR; omega); (next => clear * - j0 j9 p7 p9 p0 g0 g9 w3747 l3772 w3776 l3779 w3781 hR; omega); (next => clear * - j0 j9 p7 p9 p0 g0 g9 w3747 l3772 w3776 l3779 w3781 hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w3747 l3772 w3781 w3782 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k5 k6 p3 p4 p5 p6 p7 g3 g4 g7 w3747 w3748 l3772 l3773 w3781 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3747 l3772 w3781 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3747 l3772 w3781 hR; omega)
    clear A3780
    have l3784 := L2 (0) (s 2 + q) (by clear * - hs3783; omega) (by clear * - hs3783; omega)
    have l3785 := L2 (0) (s 2 + q - 1) (by clear * - hs3783; omega) (by clear * - hs3783; omega)
    have A3786 := loc2t (s 1 + q)
    have w3787 := Wc (s 1) (s 1 + q) (by ring)
    have w3788 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3789 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m4 m5 m6 m9 hlast hs3777 hs3783; omega
    clear A3786
    have l3790 := L2 (0) (s 1 + q) (by clear * - hs3789; omega) (by clear * - hs3789; omega)
    have l3791 := L2 (0) (s 1 + q - 1) (by clear * - hs3789; omega) (by clear * - hs3789; omega)
    have A3792 := loc2t (s 3 + q)
    have w3793 := Wc (s 3) (s 3 + q) (by ring)
    have w3794 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3792 (by clear * - hA m0 m1 m9 hlast hs3777 hs3783; omega) (by clear * - m3 m4 m5 m6 hs3777; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 k5 k6 p4 p5 p6 p7 g3 g4 g7 w3747 w3748 l3772 l3773 w3794 hR; omega); (next => clear * - j3 j7 g3 g7 w3776 l3779 w3793 w3794 hR; omega); (next => clear * - j0 j9 p3 p9 p0 g0 g9 w3747 l3772 w3794 hR; omega))
  ·
    have l3795 := L5 (0) (s 0 + q) (by clear * - hs3749; omega) (by clear * - m5 hs3749; omega)
    have l3796 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3749; omega) (by clear * - hs3749; omega)
    have A3797 := loc2t (s 7 + q)
    have w3798 := Wc (s 7) (s 7 + q) (by ring)
    have w3799 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3800 : s 7 + q = (s 1 + 1 * K) := by have hR := rT_16_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3797 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3749; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3799 hR; omega); (next => clear * - j7 g7 w3799 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 j9 k2 p1 p2 p3 p4 p6 p7 p9 p0 g1 g3 g4 g6 g9 w3747 w3748 l3795 l3796 w3799 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 j9 k2 p1 p2 p3 p4 p6 p7 p9 p0 g1 g3 g4 g6 g9 w3747 w3748 l3795 l3796 w3799 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 k2 p1 p2 p3 p4 p6 p7 p0 g1 g3 g4 g6 w3747 w3748 l3795 l3796 w3799 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 k2 p1 p2 p3 p4 p6 p7 p0 g1 g3 g4 g6 w3747 w3748 l3795 l3796 w3799 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j8 j9 k2 p1 p2 p3 p4 p8 p9 p0 g1 g3 g4 g8 g9 w3748 l3796 w3798 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w3747 l3795 w3799 hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w3747 l3795 w3799 hR; omega); (next => clear * - j3 j4 j8 j9 p3 p4 p8 p9 p0 g3 g4 g8 g9 w3748 l3796 w3798 hR; omega); (next => clear * - j4 j8 j9 p4 p8 p9 p0 g4 g8 g9 w3748 l3796 w3798 hR; omega); (next => clear * - j0 j1 j2 j3 j6 j8 j9 k2 p1 p2 p3 p6 p7 p8 p9 p0 g1 g3 g6 g8 g9 w3747 l3795 w3798 w3799 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3748 l3796 w3798 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w3799 hR; omega)
    clear A3797
    have l3801 := L1 (1) (s 7 + q) (by clear * - hs3800; omega) (by clear * - m1 hs3800; omega)
    have l3802 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs3800; omega) (by clear * - hs3800; omega)
    have A3803 := loc2t (s 1 + q)
    have w3804 := Wc (s 1) (s 1 + q) (by ring)
    have w3805 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3803 (by clear * - m0 hs3749; omega) (by clear * - hq1 hs3800; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j8 j9 p5 p8 p9 p0 g5 g8 g9 w3748 l3796 w3798 l3801 w3804 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w3747 l3795 w3804 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w3747 l3795 w3804 hR; omega))
  ·
    have l3806 := L6 (0) (s 0 + q) (by clear * - hs3749; omega) (by clear * - m6 hs3749; omega)
    have l3807 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3749; omega) (by clear * - hs3749; omega)
    exact sub3808 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3749
  ·
    have l3875 := L6 (0) (s 0 + q) (by clear * - hs3749; omega) (by clear * - hs3749; omega)
    have l3876 := L6 (0) (s 0 + q - 1) (by clear * - hs3749; omega) (by clear * - hs3749; omega)
    have A3877 := loc2t (s 7 + q)
    have w3878 := Wc (s 7) (s 7 + q) (by ring)
    have w3879 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3880 : s 7 + q = (s 4 + 1 * K) := by have hR := rT_16_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3877 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 hs3749; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3879 hR; omega); (next => clear * - j7 g7 w3879 hR; omega); (next => clear * - j0 j9 p7 p9 p0 g0 g9 w3747 l3875 w3879 hR; omega); (next => clear * - j0 j9 p7 p9 p0 g0 g9 w3747 l3875 w3879 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3878 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g7 w3748 l3876 w3878 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3748 l3876 w3878 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 j8 j9 k2 k5 k6 p2 p3 p4 p5 p6 p8 p9 p0 g3 g4 g8 g9 w3747 w3748 l3875 l3876 w3878 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w3747 l3875 w3878 w3879 hR; omega); (next => clear * - j2 j7 p2 g2 g7 w3878 w3879 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k5 k6 p3 p4 p5 p6 p7 g3 g4 g7 w3747 w3748 l3875 l3876 w3878 hR; omega); (next => clear * - j0 j4 j5 j6 j8 j9 k5 k6 p4 p5 p6 p8 p9 p0 g4 g8 g9 w3747 w3748 l3875 l3876 w3878 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w3747 l3875 w3878 w3879 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p7 g1 g3 g4 w3747 w3748 l3875 l3876 w3879 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p7 g1 g3 g4 w3747 w3748 l3875 l3876 w3879 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w3747 l3875 w3878 w3879 hR; omega); (next => clear * - j7 p7 g7 w3878 hR; omega); (next => clear * - j7 p7 g7 w3878 hR; omega)
    clear A3877
    have l3881 := L4 (1) (s 7 + q) (by clear * - hs3880; omega) (by clear * - m4 hs3880; omega)
    have l3882 := L3 (1) (s 7 + q - 1) (by clear * - m3 hs3880; omega) (by clear * - hs3880; omega)
    have A3883 := loc2t (s 1 + q)
    have w3884 := Wc (s 1) (s 1 + q) (by ring)
    have w3885 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3886 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 hs3749 hs3880; omega
    clear A3883
    have l3887 := L6 (0) (s 1 + q) (by clear * - hs3886; omega) (by clear * - hs3886; omega)
    have l3888 := L6 (0) (s 1 + q - 1) (by clear * - hs3886; omega) (by clear * - hs3886; omega)
    have A3889 := loc2t (s 2 + q)
    have w3890 := Wc (s 2) (s 2 + q) (by ring)
    have w3891 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3892 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 hs3749 hs3880; omega
    clear A3889
    have l3893 := L6 (0) (s 2 + q) (by clear * - hs3892; omega) (by clear * - hs3892; omega)
    have l3894 := L6 (0) (s 2 + q - 1) (by clear * - hs3892; omega) (by clear * - hs3892; omega)
    have A3895 := loc2t (s 3 + q)
    have w3896 := Wc (s 3) (s 3 + q) (by ring)
    have w3897 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3898 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 hs3749 hs3880; omega
    clear A3895
    have l3899 := L6 (0) (s 3 + q) (by clear * - hs3898; omega) (by clear * - hs3898; omega)
    have l3900 := L6 (0) (s 3 + q - 1) (by clear * - hs3898; omega) (by clear * - hs3898; omega)
    have A3901 := loc2t (s 4 + q)
    have w3902 := Wc (s 4) (s 4 + q) (by ring)
    have w3903 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3901 (by clear * - m0 m1 m2 m3 hs3749; omega) (by clear * - hq1 hs3880; omega); clear * - j3 j4 p3 p4 g3 g4 w3890 l3893 w3902 hR; omega)
  ·
    have l3904 := L9 (0) (s 0 + q) (by clear * - hs3749; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega)
    have l3905 := L8 (0) (s 0 + q - 1) (by clear * - m8 hs3749; omega) (by clear * - hs3749; omega)
    have A3906 := loc2t (s 1 + q)
    have w3907 := Wc (s 1) (s 1 + q) (by ring)
    have w3908 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3909 : ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs3749; omega
    clear A3906
    have l3910 := L9 (0) (s 1 + q) (by clear * - hs3909; omega) (by clear * - hs3909; omega)
    have l3911 := L9 (0) (s 1 + q - 1) (by clear * - hs3909; omega) (by clear * - hs3909; omega)
    have A3912 := loc2t (s 2 + q)
    have w3913 := Wc (s 2) (s 2 + q) (by ring)
    have w3914 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3915 : ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 m8 hs3749 hs3909; omega
    clear A3912
    have l3916 := L9 (0) (s 2 + q) (by clear * - hs3915; omega) (by clear * - hs3915; omega)
    have l3917 := L9 (0) (s 2 + q - 1) (by clear * - hs3915; omega) (by clear * - hs3915; omega)
    have A3918 := loc2t (s 3 + q)
    have w3919 := Wc (s 3) (s 3 + q) (by ring)
    have w3920 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3921 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 m8 hs3749 hs3909; omega
    clear A3918
    have l3922 := L9 (0) (s 3 + q) (by clear * - hs3921; omega) (by clear * - hs3921; omega)
    have l3923 := L9 (0) (s 3 + q - 1) (by clear * - hs3921; omega) (by clear * - hs3921; omega)
    have A3924 := loc2t (s 4 + q)
    have w3925 := Wc (s 4) (s 4 + q) (by ring)
    have w3926 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3924 (by clear * - m1 m2 m3 hs3909; omega) (by clear * - hq1 m4 m5 m6 m7 m8 hs3749; omega); clear * - j3 j4 p3 p4 g3 g4 w3913 l3916 w3925 hR; omega)
  ·
    have l3927 := L9 (0) (s 0 + q) (by clear * - hs3749; omega) (by clear * - hs3749; omega)
    have l3928 := L9 (0) (s 0 + q - 1) (by clear * - hs3749; omega) (by clear * - hs3749; omega)
    have A3929 := loc2t (s 1 + q)
    have w3930 := Wc (s 1) (s 1 + q) (by ring)
    have w3931 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3932 : ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs3749; omega
    clear A3929
    have l3933 := L9 (0) (s 1 + q) (by clear * - hs3932; omega) (by clear * - hs3932; omega)
    have l3934 := L9 (0) (s 1 + q - 1) (by clear * - hs3932; omega) (by clear * - hs3932; omega)
    have A3935 := loc2t (s 2 + q)
    have w3936 := Wc (s 2) (s 2 + q) (by ring)
    have w3937 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3938 : ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs3749; omega
    clear A3935
    have l3939 := L9 (0) (s 2 + q) (by clear * - hs3938; omega) (by clear * - hs3938; omega)
    have l3940 := L9 (0) (s 2 + q - 1) (by clear * - hs3938; omega) (by clear * - hs3938; omega)
    have A3941 := loc2t (s 3 + q)
    have w3942 := Wc (s 3) (s 3 + q) (by ring)
    have w3943 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3944 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs3749; omega
    clear A3941
    have l3945 := L9 (0) (s 3 + q) (by clear * - hs3944; omega) (by clear * - hs3944; omega)
    have l3946 := L9 (0) (s 3 + q - 1) (by clear * - hs3944; omega) (by clear * - hs3944; omega)
    have A3947 := loc2t (s 4 + q)
    have w3948 := Wc (s 4) (s 4 + q) (by ring)
    have w3949 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3947 (by clear * - m0 m1 m2 m3 hs3749; omega) (by clear * - hq1 m4 m5 m6 m7 m8 hs3749; omega); clear * - j3 j4 p3 p4 g3 g4 w3936 l3939 w3948 hR; omega)
theorem sub1016869 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016859 : s 0 + q = (s 2 + 0 * K))
    (hs1016866 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016857 := Wc (s 0) (s 0 + q) (by ring)
  have w1016858 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016860 := L2 (0) (s 0 + q) (by clear * - hs1016859; omega) (by clear * - m2 hs1016859; omega)
  have l1016861 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1016859; omega) (by clear * - hs1016859; omega)
  have w1016864 := Wc (s 2 - q) (s 2) (by ring)
  have w1016865 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1016867 := L0 (0) (s 2 - q) (by clear * - hs1016859; omega) (by clear * - m0 hs1016859; omega)
  have l1016868 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1016859; omega) (by clear * - hs1016859; omega)
  have A1016870 := loc2t (s 9 + q)
  have w1016871 := Wc (s 9) (s 9 + q) (by ring)
  have w1016872 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1016873 : s 9 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016870 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs1016859; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1016872 hR; omega); (next => clear * - j9 g9 w1016872 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g7 g9 w1016871 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1016870
  rcases hs1016873 with hs1016873 | hs1016873
  ·
    have l1016874 := L1 (1) (s 9 + q) (by clear * - hs1016873; omega) (by clear * - m9 hlast hs1016859; omega)
    have l1016875 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1016873; omega) (by clear * - hs1016873; omega)
    have A1016876 := loc2u (s 1 - q)
    have w1016877 := Wc (s 1 - q) (s 1) (by ring)
    have w1016878 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1016879 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1016873; omega
    clear A1016876
    have l1016880 := L9 (-1) (s 1 - q) (by clear * - hs1016879; omega) (by clear * - m9 hlast hs1016873; omega)
    have l1016881 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1016873; omega) (by clear * - hs1016873; omega)
    have A1016882 := loc2u (s 4 - q)
    have w1016883 := Wc (s 4 - q) (s 4) (by ring)
    have w1016884 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs1016885 : s 4 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016882 (by clear * - m2 m3 hs1016859; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w1016857 l1016860 w1016883 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 g1 g4 w1016857 l1016860 w1016883 w1016884 hR; omega); (next => clear * - j3 p3 p4 g3 w1016884 hR; omega); (next => clear * - j3 p3 p4 g3 w1016884 hR; omega); (next => clear * - j4 p4 g4 w1016883 hR; omega)
    clear A1016882
    rcases hs1016885 with hs1016885 | hs1016885
    ·
      have l1016886 := L1 (0) (s 4 - q) (by clear * - hs1016885; omega) (by clear * - m1 hs1016885; omega)
      have l1016887 := L0 (0) (s 4 - q - 1) (by clear * - m2 m3 hs1016859; omega) (by clear * - hs1016885; omega)
      have A1016888 := loc2t (s 1 + q)
      have w1016889 := Wc (s 1) (s 1 + q) (by ring)
      have w1016890 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1016891 : s 1 + q = (s 4 + 0 * K) := by clear * - hs1016885; omega
      clear A1016888
      have l1016892 := L4 (0) (s 1 + q) (by clear * - hs1016885; omega) (by clear * - m4 hs1016885; omega)
      have l1016893 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs1016885; omega) (by clear * - hs1016885; omega)
      have A1016894 := loc2t (s 4 + q)
      have w1016895 := Wc (s 4) (s 4 + q) (by ring)
      have w1016896 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016894 (by clear * - hA m4 m5 m6 m7 m8 hs1016873 hs1016885; omega) (by clear * - m4 m5 m6 m7 m8 hs1016873; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w1016884 l1016887 w1016896 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w1016884 l1016887 w1016896 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016857 l1016860 w1016895 hR; omega))
    ·
      have l1016897 := L1 (0) (s 4 - q) (by clear * - hs1016885; omega) (by clear * - hs1016885; omega)
      have l1016898 := L1 (0) (s 4 - q - 1) (by clear * - hs1016885; omega) (by clear * - hs1016885; omega)
      have A1016899 := loc2t (s 4 + q)
      have w1016900 := Wc (s 4) (s 4 + q) (by ring)
      have w1016901 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1016902 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016899 (by clear * - hA m4 m5 m6 m7 m8 hs1016879 hs1016885; omega) (by clear * - m4 m5 m6 m7 m8 hs1016879; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j4 p1 g1 g4 w1016884 l1016898 w1016900 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016857 l1016860 w1016900 hR; omega)
      clear A1016899
      have l1016903 := L9 (0) (s 4 + q) (by clear * - hs1016902; omega) (by clear * - hs1016902; omega)
      have l1016904 := L9 (0) (s 4 + q - 1) (by clear * - hs1016902; omega) (by clear * - hs1016902; omega)
      have A1016905 := loc2t (s 1 + q)
      have w1016906 := Wc (s 1) (s 1 + q) (by ring)
      have w1016907 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1016908 : s 1 + q = (s 3 + 0 * K) := by have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016905 (by clear * - m0 hs1016859; omega) (by clear * - hs1016885; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w1016883 l1016897 w1016906 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w1016901 l1016904 w1016907 hR; omega)
      clear A1016905
      have l1016909 := L3 (0) (s 1 + q) (by clear * - hs1016908; omega) (by clear * - hs1016885; omega)
      have l1016910 := L2 (0) (s 1 + q - 1) (by clear * - m0 hs1016859; omega) (by clear * - hs1016908; omega)
      have A1016911 := loc2t (s 2 + q)
      have w1016912 := Wc (s 2) (s 2 + q) (by ring)
      have w1016913 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016911 (by clear * - hA hs1016859 hs1016879 hs1016885 hs1016902; omega) (by clear * - m2 m3 hs1016902; omega); clear * - j3 j4 p3 p4 p0 g3 g4 w1016858 l1016861 w1016883 l1016897 w1016912 hR; omega)
  ·
    have l1016914 := L1 (1) (s 9 + q) (by clear * - hs1016873; omega) (by clear * - hs1016873; omega)
    have l1016915 := L1 (1) (s 9 + q - 1) (by clear * - hs1016873; omega) (by clear * - hs1016873; omega)
    have A1016916 := loc2u (s 4 - q)
    have w1016917 := Wc (s 4 - q) (s 4) (by ring)
    have w1016918 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs1016919 : s 4 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016916 (by clear * - m2 m3 hs1016859; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w1016857 l1016860 w1016917 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 g1 g4 w1016857 l1016860 w1016917 w1016918 hR; omega); (next => clear * - j3 p3 p4 g3 w1016918 hR; omega); (next => clear * - j3 p3 p4 g3 w1016918 hR; omega); (next => clear * - j4 p4 g4 w1016917 hR; omega)
    clear A1016916
    rcases hs1016919 with hs1016919 | hs1016919
    ·
      have l1016920 := L1 (0) (s 4 - q) (by clear * - hs1016919; omega) (by clear * - hs1016873 hs1016919; omega)
      have l1016921 := L0 (0) (s 4 - q - 1) (by clear * - m2 m3 hs1016859; omega) (by clear * - hs1016919; omega)
      have A1016922 := loc2t (s 1 + q)
      have w1016923 := Wc (s 1) (s 1 + q) (by ring)
      have w1016924 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1016925 : s 1 + q = (s 4 + 0 * K) := by clear * - hs1016919; omega
      clear A1016922
      have l1016926 := L4 (0) (s 1 + q) (by clear * - hs1016919; omega) (by clear * - m4 hs1016919; omega)
      have l1016927 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs1016919; omega) (by clear * - hs1016919; omega)
      have A1016928 := loc2t (s 7 + q)
      have w1016929 := Wc (s 7) (s 7 + q) (by ring)
      have w1016930 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1016931 : s 7 + q = (s 1 + 1 * K) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016928 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 hs1016873; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w1016930 hR; omega); (next => clear * - j5 j6 p5 p6 p7 p9 g5 g6 w1016872 l1016915 w1016917 l1016920 w1016929 w1016930 hR; omega); (next => clear * - j5 j6 p5 p6 p7 p9 g5 g6 w1016872 l1016915 w1016917 l1016920 w1016930 hR; omega); (next => clear * - j5 j6 p5 p6 p7 p9 g5 g6 w1016872 l1016915 w1016917 l1016920 w1016930 hR; omega); (next => clear * - j0 j2 j3 j5 j6 k2 p2 p3 p4 p5 p6 p7 p0 g3 g5 g6 w1016917 w1016918 l1016920 l1016921 w1016930 hR; omega); (next => clear * - j0 j2 j3 j5 j6 k2 p2 p3 p4 p5 p6 p7 p0 g3 g5 g6 w1016917 w1016918 l1016920 l1016921 w1016930 hR; omega); (next => clear * - j1 j8 p1 p8 p9 g1 g8 w1016872 l1016915 w1016929 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1016917 l1016920 w1016930 hR; omega)
      clear A1016928
      have l1016932 := L1 (1) (s 7 + q) (by clear * - hs1016931; omega) (by clear * - m7 m8 hs1016873; omega)
      have l1016933 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs1016931; omega) (by clear * - hs1016931; omega)
      have A1016934 := loc2t (s 2 + q)
      have w1016935 := Wc (s 2) (s 2 + q) (by ring)
      have w1016936 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1016937 : s 2 + q = (s 6 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016934 (by clear * - hs1016873 hs1016919; omega) (by clear * - hq1 hs1016859; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1016917 w1016918 l1016920 l1016921 w1016935 hR; omega); (next => clear * - j3 j6 p3 p4 p6 p7 g3 g6 w1016918 l1016921 w1016930 l1016933 w1016935 hR; omega); (next => clear * - j1 j3 p1 p2 p3 p4 g1 g3 w1016918 l1016921 w1016935 w1016936 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p2 p3 p4 g1 g3 w1016918 l1016921 w1016935 w1016936 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1016918 l1016921 w1016929 l1016932 w1016935 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1016918 l1016921 w1016929 l1016932 w1016935 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p9 g1 g3 w1016872 l1016915 w1016918 l1016921 w1016935 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p9 g1 g3 w1016872 l1016915 w1016918 l1016921 w1016935 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p0 g1 g3 w1016858 l1016861 w1016918 l1016921 w1016935 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p0 g1 g3 w1016858 l1016861 w1016918 l1016921 w1016935 hR; omega)
      clear A1016934
      have l1016938 := L6 (0) (s 2 + q) (by clear * - hs1016937; omega) (by clear * - m6 hs1016937; omega)
      have l1016939 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1016937; omega) (by clear * - hs1016937; omega)
      have A1016940 := loc2t (s 4 + q)
      have w1016941 := Wc (s 4) (s 4 + q) (by ring)
      have w1016942 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_21_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016940 (by clear * - hA m6 hs1016859 hs1016919 hs1016931 hs1016937; omega) (by clear * - m4 m5 m6 hs1016931; omega); rcases hR with hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w1016918 l1016921 w1016942 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1016857 l1016860 w1016941 hR; omega))
    ·
      have l1016943 := L1 (0) (s 4 - q) (by clear * - hs1016919; omega) (by clear * - hs1016919; omega)
      have l1016944 := L1 (0) (s 4 - q - 1) (by clear * - hs1016919; omega) (by clear * - hs1016919; omega)
      have A1016945 := loc2t (s 7 + q)
      have w1016946 := Wc (s 7) (s 7 + q) (by ring)
      have w1016947 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1016948 : s 7 + q = (s 1 + 1 * K) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016945 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 hs1016873; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w1016947 hR; omega); (next => clear * - j5 j6 p5 p6 p7 p9 g5 g6 w1016872 l1016915 w1016917 l1016943 w1016946 w1016947 hR; omega); (next => clear * - j5 j6 p5 p6 p7 p9 g5 g6 w1016872 l1016915 w1016917 l1016943 w1016947 hR; omega); (next => clear * - j5 j6 p5 p6 p7 p9 g5 g6 w1016872 l1016915 w1016917 l1016943 w1016947 hR; omega); (next => clear * - j0 j2 j5 j6 k2 p2 p5 p6 p7 p0 g5 g6 w1016857 l1016860 w1016917 l1016943 w1016947 hR; omega); (next => clear * - j0 j2 j5 j6 k2 p2 p5 p6 p7 p0 g5 g6 w1016857 l1016860 w1016917 l1016943 w1016947 hR; omega); (next => clear * - j1 j8 p1 p8 p9 g1 g8 w1016872 l1016915 w1016946 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1016917 l1016943 w1016947 hR; omega)
      clear A1016945
      have l1016949 := L1 (1) (s 7 + q) (by clear * - hs1016948; omega) (by clear * - m1 hs1016948; omega)
      have l1016950 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs1016948; omega) (by clear * - hs1016948; omega)
      have A1016951 := loc2t (s 6 + q)
      have w1016952 := Wc (s 6) (s 6 + q) (by ring)
      have w1016953 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1016954 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016951 (by clear * - hA m4 m5 m6 hs1016919 hs1016948; omega) (by clear * - m6 hs1016948; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w1016917 l1016943 w1016946 l1016949 w1016952 hR; omega); (next => clear * - j5 j6 p5 p6 p9 g5 g6 w1016872 l1016915 w1016917 l1016943 w1016952 hR; omega); (next => clear * - j5 j6 p5 p6 p9 g5 g6 w1016872 l1016915 w1016917 l1016943 w1016952 hR; omega); (next => clear * - j0 j2 j3 j4 k2 p2 p3 p4 p7 p0 g3 g4 w1016917 l1016943 w1016947 l1016950 w1016952 hR; omega); (next => clear * - j0 j2 j3 j4 k2 p2 p3 p4 p7 p0 g3 g4 w1016917 l1016943 w1016947 l1016950 w1016952 hR; omega); (next => clear * - j5 j9 p5 p6 g5 g9 w1016872 l1016915 w1016917 l1016943 w1016953 hR; omega); (next => clear * - hR; omega)
      clear A1016951
      have l1016955 := L0 (1) (s 6 + q) (by clear * - hs1016954; omega) (by clear * - hs1016954; omega)
      have l1016956 := L0 (1) (s 6 + q - 1) (by clear * - hs1016954; omega) (by clear * - hs1016954; omega)
      have A1016957 := loc2t (s 8 + q)
      have w1016958 := Wc (s 8) (s 8 + q) (by ring)
      have w1016959 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1016960 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m7 m8 hs1016873 hs1016948; omega
      clear A1016957
      have l1016961 := L1 (1) (s 8 + q) (by clear * - hs1016960; omega) (by clear * - hs1016960; omega)
      have l1016962 := L1 (1) (s 8 + q - 1) (by clear * - hs1016960; omega) (by clear * - hs1016960; omega)
      have A1016963 := loc2u (s 0 - q)
      have w1016964 := Wc (s 0 - q) (s 0) (by ring)
      have w1016965 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      have hs1016966 : s 0 - q = (s 5 - 1 * K) := by have hR := rU_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016963 (by clear * - hq1 hs1016859; omega) (by clear * - hs1016954; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w1016858 l1016861 w1016917 l1016943 w1016965 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1016858 l1016861 w1016964 w1016965 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1016964 w1016965 hR; omega); (next => clear * - j1 j4 p1 g1 g4 w1016918 l1016944 w1016964 hR; omega); (next => clear * - j1 j4 p1 g1 g4 w1016918 l1016944 w1016964 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j4 k2 p2 p3 p4 p6 g3 g4 w1016917 l1016943 w1016953 l1016956 w1016965 hR; omega)
      clear A1016963
      have l1016967 := L5 (-1) (s 0 - q) (by clear * - hs1016966; omega) (by clear * - hs1016954; omega)
      have l1016968 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs1016966; omega) (by clear * - hs1016966; omega)
      have A1016969 := loc2t (s 2 + q)
      have w1016970 := Wc (s 2) (s 2 + q) (by ring)
      have w1016971 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016969 (by clear * - hA m4 hs1016859 hs1016919 hs1016948 hs1016966; omega) (by clear * - m2 m3 m4 hs1016966; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w1016917 l1016943 w1016946 l1016949 w1016970 hR; omega); (next => clear * - j3 j4 p3 p4 p9 g3 g4 w1016872 l1016915 w1016917 l1016943 w1016970 hR; omega); (next => clear * - j3 j4 p3 p4 p9 g3 g4 w1016872 l1016915 w1016917 l1016943 w1016970 hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w1016858 l1016861 w1016917 l1016943 w1016970 hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w1016858 l1016861 w1016917 l1016943 w1016970 hR; omega))

theorem sub1016862 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1016859 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1016857 := Wc (s 0) (s 0 + q) (by ring)
  have w1016858 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1016860 := L2 (0) (s 0 + q) (by clear * - hs1016859; omega) (by clear * - m2 hs1016859; omega)
  have l1016861 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1016859; omega) (by clear * - hs1016859; omega)
  have A1016863 := loc2u (s 2 - q)
  have w1016864 := Wc (s 2 - q) (s 2) (by ring)
  have w1016865 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs1016866 : s 2 - q = (s 0 + 0 * K) := by clear * - hs1016859; omega
  clear A1016863
  have l1016867 := L0 (0) (s 2 - q) (by clear * - hs1016859; omega) (by clear * - m0 hs1016859; omega)
  have l1016868 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1016859; omega) (by clear * - hs1016859; omega)
  exact sub1016869 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016859 hs1016866

theorem sub1016855 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1016856 := loc2t (s 0 + q)
  have w1016857 := Wc (s 0) (s 0 + q) (by ring)
  have w1016858 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1016859 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016856 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g7 g9 w1016858 hR; omega); (next => clear * - j1 p1 g1 w1016857 hR; omega); (next => clear * - j1 p1 g1 w1016857 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k5 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g3 g4 g7 g9 w1016857 w1016858 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1016857 w1016858 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1016857 w1016858 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w1016857 w1016858 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w1016857 w1016858 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k5 p1 p2 p3 p4 p5 g1 g3 g4 w1016857 w1016858 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1016857 w1016858 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1016857 w1016858 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g7 w1016857 w1016858 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1016858 hR; omega); (next => clear * - j9 p9 p0 g9 w1016858 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g7 g9 w1016857 hR; omega)
  clear A1016856
  rcases hs1016859 with hs1016859 | hs1016859 | hs1016859 | hs1016859
  ·
    have l1016860 := L2 (0) (s 0 + q) (by clear * - hs1016859; omega) (by clear * - m2 hs1016859; omega)
    have l1016861 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1016859; omega) (by clear * - hs1016859; omega)
    exact sub1016862 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1016859
  ·
    have l1016972 := L5 (0) (s 0 + q) (by clear * - hs1016859; omega) (by clear * - m5 hs1016859; omega)
    have l1016973 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1016859; omega) (by clear * - hs1016859; omega)
    have A1016974 := loc2u (s 0 - q)
    have w1016975 := Wc (s 0 - q) (s 0) (by ring)
    have w1016976 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1016977 : s 0 - q = (s 8 - 1 * K) := by have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016974 (by clear * - hq1 hs1016859; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w1016857 w1016858 l1016972 l1016973 w1016976 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w1016857 w1016858 l1016972 l1016973 w1016976 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w1016858 l1016973 w1016975 w1016976 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 k2 p1 p2 p3 p4 p6 g1 g3 g4 g6 w1016857 w1016858 l1016972 l1016973 w1016976 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w1016858 l1016973 w1016975 w1016976 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w1016858 l1016973 w1016975 w1016976 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016858 l1016973 w1016975 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016858 l1016973 w1016975 hR; omega)
    clear A1016974
    have l1016978 := L8 (-1) (s 0 - q) (by clear * - hs1016977; omega) (by clear * - m8 hs1016977; omega)
    have l1016979 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1016977; omega) (by clear * - hs1016977; omega)
    have A1016980 := loc2t (s 5 + q)
    have w1016981 := Wc (s 5) (s 5 + q) (by ring)
    have w1016982 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1016983 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016980 (by clear * - hA m0 m1 m2 m3 m4 hs1016859 hs1016977; omega) (by clear * - m5 m6 m7 hs1016977; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016857 w1016858 l1016972 l1016973 w1016981 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w1016857 w1016858 l1016972 l1016973 w1016981 hR; omega)
    clear A1016980
    have l1016984 := L8 (0) (s 5 + q) (by clear * - hs1016983; omega) (by clear * - hs1016983; omega)
    have l1016985 := L8 (0) (s 5 + q - 1) (by clear * - hs1016983; omega) (by clear * - hs1016983; omega)
    have A1016986 := loc2t (s 2 + q)
    have w1016987 := Wc (s 2) (s 2 + q) (by ring)
    have w1016988 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1016989 : s 2 + q = (s 6 + 0 * K) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016986 (by clear * - m0 m1 hs1016859; omega) (by clear * - m2 m3 m4 hs1016983; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1016981 w1016982 l1016984 l1016985 w1016987 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w1016975 l1016978 w1016982 l1016985 w1016987 w1016988 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p5 g1 g3 g4 w1016975 w1016976 l1016978 l1016979 w1016982 l1016985 w1016987 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p5 g1 g3 g4 w1016975 w1016976 l1016978 l1016979 w1016982 l1016985 w1016987 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1016982 l1016985 w1016987 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1016982 l1016985 w1016987 hR; omega)
    clear A1016986
    have l1016990 := L6 (0) (s 2 + q) (by clear * - hs1016989; omega) (by clear * - m6 hs1016989; omega)
    have l1016991 := L5 (0) (s 2 + q - 1) (by clear * - m0 m1 hs1016859; omega) (by clear * - hs1016989; omega)
    have A1016992 := loc2t (s 1 + q)
    have w1016993 := Wc (s 1) (s 1 + q) (by ring)
    have w1016994 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1016995 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs1016859 hs1016989; omega
    clear A1016992
    have l1016996 := L5 (0) (s 1 + q) (by clear * - hs1016995; omega) (by clear * - hs1016995; omega)
    have l1016997 := L5 (0) (s 1 + q - 1) (by clear * - hs1016995; omega) (by clear * - hs1016995; omega)
    have A1016998 := loc2t (s 3 + q)
    have w1016999 := Wc (s 3) (s 3 + q) (by ring)
    have w1017000 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1017001 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016998 (by clear * - m2 hs1016989; omega) (by clear * - m3 m4 hs1016983; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p5 g1 g3 g4 w1016975 w1016976 l1016978 l1016979 w1016982 l1016985 w1016999 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w1016858 l1016973 w1016976 l1016979 w1017000 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w1016858 l1016973 w1016976 l1016979 w1017000 hR; omega); (next => clear * - j3 j4 p4 p5 g3 g4 w1016982 l1016985 w1017000 hR; omega)
    clear A1016998
    have l1017002 := L6 (0) (s 3 + q) (by clear * - hs1017001; omega) (by clear * - hs1017001; omega)
    have l1017003 := L6 (0) (s 3 + q - 1) (by clear * - hs1017001; omega) (by clear * - hs1017001; omega)
    have A1017004 := loc2t (s 6 + q)
    have w1017005 := Wc (s 6) (s 6 + q) (by ring)
    have w1017006 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1017004 (by clear * - m5 hs1016983; omega) (by clear * - m7 hs1016977 hs1017001; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1016982 l1016985 w1016987 l1016990 w1017005 hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w1016858 l1016973 w1016987 l1016990 w1017005 hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w1016858 l1016973 w1016987 l1016990 w1017005 hR; omega))
  ·
    have l1017007 := L6 (0) (s 0 + q) (by clear * - hs1016859; omega) (by clear * - m6 hs1016859; omega)
    have l1017008 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1016859; omega) (by clear * - hs1016859; omega)
    have A1017009 := loc2u (s 0 - q)
    have w1017010 := Wc (s 0 - q) (s 0) (by ring)
    have w1017011 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1017012 : s 0 - q = (s 8 - 1 * K) := by have hR := rU_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1017009 (by clear * - hq1 hs1016859; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1016857 l1017007 w1017011 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1017010 w1017011 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g7 w1017010 w1017011 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1017011 hR; omega); (next => clear * - j9 p9 p0 g9 w1017011 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g7 g9 w1017010 hR; omega)
    clear A1017009
    have l1017013 := L8 (-1) (s 0 - q) (by clear * - hs1017012; omega) (by clear * - m8 hs1017012; omega)
    have l1017014 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1017012; omega) (by clear * - hs1017012; omega)
    have A1017015 := loc2t (s 6 + q)
    have w1017016 := Wc (s 6) (s 6 + q) (by ring)
    have w1017017 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1017018 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1017015 (by clear * - hA m0 m1 m2 m3 m4 m5 hs1016859 hs1017012; omega) (by clear * - m6 m7 hs1017012; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j9 k2 k5 p1 p2 p3 p4 p5 p6 p9 p0 g1 g3 g4 g9 w1016857 l1017007 w1017016 w1017017 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1016857 l1017007 w1017016 hR; omega)
    clear A1017015
    have l1017019 := L8 (0) (s 6 + q) (by clear * - hs1017018; omega) (by clear * - hs1017018; omega)
    have l1017020 := L8 (0) (s 6 + q - 1) (by clear * - hs1017018; omega) (by clear * - hs1017018; omega)
    have A1017021 := loc2t (s 8 + q)
    have w1017022 := Wc (s 8) (s 8 + q) (by ring)
    have w1017023 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1017024 : s 8 + q = (s 0 + 1 * K) := by clear * - hs1017012; omega
    clear A1017021
    have l1017025 := L0 (1) (s 8 + q) (by clear * - hs1017012; omega) (by clear * - m0 hs1017012; omega)
    have l1017026 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1017024; omega) (by clear * - hs1017012; omega)
    have A1017027 := loc2u (s 5 - q)
    have w1017028 := Wc (s 5 - q) (s 5) (by ring)
    have w1017029 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs1017030 : ((s 9 - 1 * K) < s 5 - q ∧ s 5 - q < (s 0 + 0 * K)) := by have hR := rU_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1017027 (by clear * - m0 m1 m2 m3 m4 hs1017012; omega) (by clear * - m5 hs1016859; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 g1 g3 g4 g5 w1016858 l1017008 w1017010 l1017013 w1017029 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 g1 g3 g4 g5 w1016858 l1017008 w1017010 l1017013 w1017029 hR; omega); (next => clear * - hR; omega)
    clear A1017027
    have l1017031 := L9 (-1) (s 5 - q) (by clear * - hs1017030; omega) (by clear * - hs1017030; omega)
    have l1017032 := L9 (-1) (s 5 - q - 1) (by clear * - hs1017030; omega) (by clear * - hs1017030; omega)
    have A1017033 := loc2t (s 5 + q)
    have w1017034 := Wc (s 5) (s 5 + q) (by ring)
    have w1017035 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1017033 (by clear * - hA hs1016859 hs1017012 hs1017018 hs1017030; omega) (by clear * - m5 hs1017018; omega); clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 g1 g3 g4 g5 w1016858 l1017008 w1017010 l1017013 w1017035 hR; omega)
  ·
    have l1017036 := L8 (0) (s 0 + q) (by clear * - hs1016859; omega) (by clear * - m8 hs1016859; omega)
    have l1017037 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1016859; omega) (by clear * - hs1016859; omega)
    have A1017038 := loc2t (s 8 + q)
    have w1017039 := Wc (s 8) (s 8 + q) (by ring)
    have w1017040 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1017041 : ((s 8 + 0 * K) < s 8 + q ∧ s 8 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1017038 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1016859; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1017039 hR; omega); (next => clear * - j9 p9 g9 w1017039 hR; omega)
    clear A1017038
    have l1017042 := L8 (0) (s 8 + q) (by clear * - hs1017041; omega) (by clear * - hs1017041; omega)
    have l1017043 := L8 (0) (s 8 + q - 1) (by clear * - hs1017041; omega) (by clear * - hs1017041; omega)
    have A1017044 := loc2t (s 1 + q)
    have w1017045 := Wc (s 1) (s 1 + q) (by ring)
    have w1017046 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1017047 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hs1016859 hs1017041; omega
    clear A1017044
    have l1017048 := L8 (0) (s 1 + q) (by clear * - hs1017047; omega) (by clear * - hs1017047; omega)
    have l1017049 := L8 (0) (s 1 + q - 1) (by clear * - hs1017047; omega) (by clear * - hs1017047; omega)
    have A1017050 := loc2t (s 2 + q)
    have w1017051 := Wc (s 2) (s 2 + q) (by ring)
    have w1017052 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1017053 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 hs1017041 hs1017047; omega
    clear A1017050
    have l1017054 := L8 (0) (s 2 + q) (by clear * - hs1017053; omega) (by clear * - hs1017053; omega)
    have l1017055 := L8 (0) (s 2 + q - 1) (by clear * - hs1017053; omega) (by clear * - hs1017053; omega)
    have A1017056 := loc2t (s 3 + q)
    have w1017057 := Wc (s 3) (s 3 + q) (by ring)
    have w1017058 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1017059 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 hs1017041 hs1017047; omega
    clear A1017056
    have l1017060 := L8 (0) (s 3 + q) (by clear * - hs1017059; omega) (by clear * - hs1017059; omega)
    have l1017061 := L8 (0) (s 3 + q - 1) (by clear * - hs1017059; omega) (by clear * - hs1017059; omega)
    have A1017062 := loc2t (s 4 + q)
    have w1017063 := Wc (s 4) (s 4 + q) (by ring)
    have w1017064 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1017062 (by clear * - m1 m2 m3 hs1017047; omega) (by clear * - m4 m5 m6 m7 hs1017041; omega); clear * - j3 j4 p3 p4 g3 g4 w1017051 l1017054 w1017063 hR; omega)
theorem sub2008496 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2008497 := loc2t (s 0 + q)
  have w2008498 := Wc (s 0) (s 0 + q) (by ring)
  have w2008499 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2008500 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008497 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k5 k6 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g7 g8 w2008499 hR; omega); (next => clear * - j1 p1 g1 w2008498 hR; omega); (next => clear * - j1 p1 g1 w2008498 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k5 k6 k9 p3 p4 p5 p6 p7 p8 p9 p0 g3 g4 g7 g8 w2008498 w2008499 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2008498 w2008499 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2008498 w2008499 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w2008498 w2008499 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w2008498 w2008499 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k5 p1 p2 p3 p4 p5 g1 g3 g4 w2008498 w2008499 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2008498 w2008499 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w2008498 w2008499 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g7 w2008498 w2008499 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g4 g7 g8 w2008498 w2008499 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g4 g7 g8 w2008498 w2008499 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 g8 w2008498 w2008499 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k5 k6 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g7 g8 w2008498 hR; omega)
  clear A2008497
  rcases hs2008500 with hs2008500 | hs2008500 | hs2008500
  ·
    have l2008501 := L2 (0) (s 0 + q) (by clear * - hs2008500; omega) (by clear * - m2 hs2008500; omega)
    have l2008502 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2008500; omega) (by clear * - hs2008500; omega)
    have A2008503 := loc2u (s 2 - q)
    have w2008504 := Wc (s 2 - q) (s 2) (by ring)
    have w2008505 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs2008506 : s 2 - q = (s 0 + 0 * K) := by clear * - hs2008500; omega
    clear A2008503
    have l2008507 := L0 (0) (s 2 - q) (by clear * - hs2008500; omega) (by clear * - m0 hs2008500; omega)
    have l2008508 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs2008500; omega) (by clear * - hs2008500; omega)
    have A2008509 := loc2t (s 9 + q)
    have w2008510 := Wc (s 9) (s 9 + q) (by ring)
    have w2008511 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs2008512 : ((s 9 + 0 * K) < s 9 + q ∧ s 9 + q < (s 0 + 1 * K)) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008509 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs2008500; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g7 g8 w2008510 w2008511 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 k5 k6 p3 p4 p5 p6 p7 p8 p9 p0 g3 g4 g7 g8 w2008498 l2008501 w2008510 w2008511 hR; omega); (next => clear * - j0 j9 p0 g0 g9 w2008511 hR; omega); (next => clear * - hR; omega)
    clear A2008509
    rcases hs2008512 with hs2008512 | hs2008512
    ·
      have l2008513 := L9 (0) (s 9 + q) (by clear * - hs2008512; omega) (by clear * - hs2008512; omega)
      have l2008514 := L9 (0) (s 9 + q - 1) (by clear * - hs2008512; omega) (by clear * - hs2008512; omega)
      have A2008515 := loc2t (s 2 + q)
      have w2008516 := Wc (s 2) (s 2 + q) (by ring)
      have w2008517 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008515 (by clear * - hA hs2008500 hs2008512; omega) (by clear * - m2 m3 m4 m5 m6 m7 m8 hs2008512; omega); clear * - j0 j3 j4 j5 j6 j7 j8 k5 k6 p3 p4 p5 p6 p7 p8 p9 p0 g3 g4 g7 g8 w2008498 l2008501 w2008511 l2008514 w2008516 hR; omega)
    ·
      have l2008518 := L1 (1) (s 9 + q) (by clear * - hs2008512; omega) (by clear * - hs2008512; omega)
      have l2008519 := L1 (1) (s 9 + q - 1) (by clear * - hs2008512; omega) (by clear * - hs2008512; omega)
      have A2008520 := loc2u (s 3 - q)
      have w2008521 := Wc (s 3 - q) (s 3) (by ring)
      have w2008522 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs2008523 : s 3 - q = (s 1 + 0 * K) := by have hR := rU_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008520 (by clear * - m2 hs2008500; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j9 k2 p2 p3 p0 g3 g9 w2008511 l2008519 w2008521 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k5 k6 p3 p4 p5 p6 p7 p8 p9 p0 g3 g4 g7 g8 g9 w2008498 l2008501 w2008511 l2008519 w2008522 hR; omega); (next => clear * - j3 p3 g3 w2008521 hR; omega); (next => clear * - j3 p3 g3 w2008521 hR; omega)
      clear A2008520
      have l2008524 := L1 (0) (s 3 - q) (by clear * - hs2008523; omega) (by clear * - hs2008512 hs2008523; omega)
      have l2008525 := L0 (0) (s 3 - q - 1) (by clear * - m2 hs2008500; omega) (by clear * - hs2008523; omega)
      have A2008526 := loc2t (s 1 + q)
      have w2008527 := Wc (s 1) (s 1 + q) (by ring)
      have w2008528 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2008529 : s 1 + q = (s 3 + 0 * K) := by clear * - hs2008523; omega
      clear A2008526
      have l2008530 := L3 (0) (s 1 + q) (by clear * - hs2008523; omega) (by clear * - m3 hs2008523; omega)
      have l2008531 := L2 (0) (s 1 + q - 1) (by clear * - m0 hs2008500; omega) (by clear * - hs2008523; omega)
      have A2008532 := loc2u (s 4 - q)
      have w2008533 := Wc (s 4 - q) (s 4) (by ring)
      have w2008534 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs2008535 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008532 (by clear * - m3 hs2008523; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w2008498 l2008501 w2008521 l2008524 w2008533 hR; omega); (next => clear * - j3 p3 p4 g3 w2008534 hR; omega); (next => clear * - j3 p3 p4 g3 w2008534 hR; omega); (next => clear * - j4 p4 g4 w2008533 hR; omega)
      clear A2008532
      have l2008536 := L1 (0) (s 4 - q) (by clear * - hs2008535; omega) (by clear * - hs2008535; omega)
      have l2008537 := L1 (0) (s 4 - q - 1) (by clear * - hs2008535; omega) (by clear * - hs2008535; omega)
      have A2008538 := loc2t (s 2 + q)
      have w2008539 := Wc (s 2) (s 2 + q) (by ring)
      have w2008540 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2008541 : s 2 + q = (s 5 + 0 * K) ∨ s 2 + q = (s 6 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008538 (by clear * - hs2008535; omega) (by clear * - hq1 hs2008500; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j4 p1 p4 g1 g4 w2008498 l2008501 w2008521 l2008524 w2008539 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p2 p3 p4 g3 g4 w2008533 l2008536 w2008539 w2008540 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p2 p3 p4 g3 g4 w2008533 l2008536 w2008539 w2008540 hR; omega); (next => clear * - j5 j6 p2 p5 p6 g5 g6 w2008533 l2008536 w2008540 hR; omega); (next => clear * - j3 j4 p2 p3 p4 g3 g4 w2008533 l2008536 w2008539 w2008540 hR; omega); (next => clear * - j3 j4 p3 p4 p9 g3 g4 w2008511 l2008519 w2008533 l2008536 w2008539 hR; omega); (next => clear * - j3 j4 p3 p4 p9 g3 g4 w2008511 l2008519 w2008533 l2008536 w2008539 hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w2008499 l2008502 w2008533 l2008536 w2008539 hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w2008499 l2008502 w2008533 l2008536 w2008539 hR; omega)
      clear A2008538
      rcases hs2008541 with hs2008541 | hs2008541
      ·
        have l2008542 := L5 (0) (s 2 + q) (by clear * - hs2008541; omega) (by clear * - m5 hs2008541; omega)
        have l2008543 := L4 (0) (s 2 + q - 1) (by clear * - hs2008535; omega) (by clear * - hs2008541; omega)
        have A2008544 := loc2t (s 5 + q)
        have w2008545 := Wc (s 5) (s 5 + q) (by ring)
        have w2008546 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008544 (by clear * - hA m5 m6 m7 m8 hs2008500 hs2008512 hs2008541; omega) (by clear * - m5 m6 m7 m8 hs2008512; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j4 p1 p4 p5 g1 g4 w2008521 l2008524 w2008546 hR; omega); (next => clear * - j1 j4 p1 p4 p5 g1 g4 w2008521 l2008524 w2008546 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008533 l2008536 w2008539 l2008542 w2008545 hR; omega))
      ·
        have l2008547 := L6 (0) (s 2 + q) (by clear * - hs2008541; omega) (by clear * - m6 hs2008541; omega)
        have l2008548 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs2008541; omega) (by clear * - hs2008541; omega)
        have A2008549 := loc2t (s 6 + q)
        have w2008550 := Wc (s 6) (s 6 + q) (by ring)
        have w2008551 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008549 (by clear * - hA m0 hs2008500 hs2008535 hs2008541; omega) (by clear * - m6 m7 m8 hs2008512; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j3 j4 j9 k2 p2 p3 p4 p6 p0 g3 g4 g9 w2008511 l2008519 w2008533 l2008536 w2008540 l2008548 w2008551 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008533 l2008536 w2008539 l2008547 w2008550 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2008533 l2008536 w2008539 l2008547 w2008550 hR; omega))
  ·
    have l2008552 := L5 (0) (s 0 + q) (by clear * - hs2008500; omega) (by clear * - m5 hs2008500; omega)
    have l2008553 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs2008500; omega) (by clear * - hs2008500; omega)
    have A2008554 := loc2u (s 0 - q)
    have w2008555 := Wc (s 0 - q) (s 0) (by ring)
    have w2008556 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008554 (by clear * - hq1 hs2008500; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w2008498 w2008499 l2008552 l2008553 w2008556 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w2008498 w2008499 l2008552 l2008553 w2008556 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w2008499 l2008553 w2008555 w2008556 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 k2 p1 p2 p3 p4 p6 g1 g3 g4 g6 w2008498 w2008499 l2008552 l2008553 w2008556 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w2008499 l2008553 w2008555 w2008556 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w2008555 w2008556 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w2008499 l2008553 w2008555 w2008556 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w2008499 l2008553 w2008555 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w2008499 l2008553 w2008555 hR; omega))
  ·
    have l2008557 := L6 (0) (s 0 + q) (by clear * - hs2008500; omega) (by clear * - m6 hs2008500; omega)
    have l2008558 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs2008500; omega) (by clear * - hs2008500; omega)
    have A2008559 := loc2t (s 6 + q)
    have w2008560 := Wc (s 6) (s 6 + q) (by ring)
    have w2008561 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2008562 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008559 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2008500; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j7 p7 g7 w2008560 hR; omega); (next => clear * - j7 p7 g7 w2008560 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j8 k2 k5 p1 p2 p3 p4 p5 p6 p8 g1 g3 g4 g8 w2008498 w2008499 l2008557 l2008558 w2008560 w2008561 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2008560 hR; omega); (next => clear * - j7 j8 p6 p7 p8 p0 g7 g8 w2008499 l2008558 w2008560 w2008561 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2008498 l2008557 w2008560 hR; omega)
    clear A2008559
    have l2008563 := L6 (0) (s 6 + q) (by clear * - hs2008562; omega) (by clear * - hs2008562; omega)
    have l2008564 := L6 (0) (s 6 + q - 1) (by clear * - hs2008562; omega) (by clear * - hs2008562; omega)
    have A2008565 := loc2t (s 1 + q)
    have w2008566 := Wc (s 1) (s 1 + q) (by ring)
    have w2008567 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2008568 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs2008500 hs2008562; omega
    clear A2008565
    have l2008569 := L6 (0) (s 1 + q) (by clear * - hs2008568; omega) (by clear * - hs2008568; omega)
    have l2008570 := L6 (0) (s 1 + q - 1) (by clear * - hs2008568; omega) (by clear * - hs2008568; omega)
    have A2008571 := loc2t (s 2 + q)
    have w2008572 := Wc (s 2) (s 2 + q) (by ring)
    have w2008573 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2008574 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs2008500 hs2008562; omega
    clear A2008571
    have l2008575 := L6 (0) (s 2 + q) (by clear * - hs2008574; omega) (by clear * - hs2008574; omega)
    have l2008576 := L6 (0) (s 2 + q - 1) (by clear * - hs2008574; omega) (by clear * - hs2008574; omega)
    have A2008577 := loc2t (s 3 + q)
    have w2008578 := Wc (s 3) (s 3 + q) (by ring)
    have w2008579 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2008580 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs2008500 hs2008562; omega
    clear A2008577
    have l2008581 := L6 (0) (s 3 + q) (by clear * - hs2008580; omega) (by clear * - hs2008580; omega)
    have l2008582 := L6 (0) (s 3 + q - 1) (by clear * - hs2008580; omega) (by clear * - hs2008580; omega)
    have A2008583 := loc2t (s 4 + q)
    have w2008584 := Wc (s 4) (s 4 + q) (by ring)
    have w2008585 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2008583 (by clear * - m1 m2 m3 hs2008568; omega) (by clear * - m4 m5 hs2008562; omega); clear * - j3 j4 p3 p4 g3 g4 w2008572 l2008575 w2008584 hR; omega)
theorem sub3007910 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3007911 := loc2t (s 0 + q)
  have w3007912 := Wc (s 0) (s 0 + q) (by ring)
  have w3007913 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3007914 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007911 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g7 g8 g9 w3007913 hR; omega); (next => clear * - j1 p1 g1 w3007912 hR; omega); (next => clear * - j1 p1 g1 w3007912 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k5 k6 p3 p4 p5 p6 p7 p8 p9 p0 g3 g4 g7 g8 g9 w3007912 w3007913 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007912 w3007913 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3007912 w3007913 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007912 w3007913 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007912 w3007913 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k5 p1 p2 p3 p4 p5 g1 g3 g4 w3007912 w3007913 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3007913 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3007912 w3007913 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g7 w3007912 w3007913 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g4 g7 g8 w3007912 w3007913 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g4 g7 g8 w3007912 w3007913 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 g8 w3007912 w3007913 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g4 g7 g8 g9 w3007912 hR; omega)
  clear A3007911
  rcases hs3007914 with hs3007914 | hs3007914 | hs3007914
  ·
    have l3007915 := L2 (0) (s 0 + q) (by clear * - hs3007914; omega) (by clear * - m2 hs3007914; omega)
    have l3007916 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3007914; omega) (by clear * - hs3007914; omega)
    have A3007917 := loc2t (s 7 + q)
    have w3007918 := Wc (s 7) (s 7 + q) (by ring)
    have w3007919 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3007920 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007917 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3007914; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3007919 hR; omega); (next => clear * - j7 g7 w3007919 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3007919 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3007919 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3007918 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w3007918 w3007919 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3007913 l3007916 w3007918 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3007913 l3007916 w3007918 hR; omega)
    clear A3007917
    have l3007921 := L0 (1) (s 7 + q) (by clear * - hs3007920; omega) (by clear * - hs3007920; omega)
    have l3007922 := L0 (1) (s 7 + q - 1) (by clear * - hs3007920; omega) (by clear * - hs3007920; omega)
    have A3007923 := loc2t (s 8 + q)
    have w3007924 := Wc (s 8) (s 8 + q) (by ring)
    have w3007925 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs3007926 : s 8 + q = (s 1 + 1 * K) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007923 (by clear * - m7 hs3007920; omega) (by clear * - m8 m9 hlast hs3007914; omega); rcases hR with hR | hR | hR; (next => clear * - j7 j8 p8 g7 g8 w3007919 l3007922 w3007924 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3007913 l3007916 w3007925 hR; omega)
    clear A3007923
    have l3007927 := L1 (1) (s 8 + q) (by clear * - hs3007926; omega) (by clear * - m8 m9 hlast hs3007914; omega)
    have l3007928 := L0 (1) (s 8 + q - 1) (by clear * - m7 hs3007920; omega) (by clear * - hs3007926; omega)
    have A3007929 := loc2t (s 9 + q)
    have w3007930 := Wc (s 9) (s 9 + q) (by ring)
    have w3007931 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs3007932 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by clear * - m8 m9 hlast hs3007914 hs3007926; omega
    clear A3007929
    have l3007933 := L1 (1) (s 9 + q) (by clear * - hs3007932; omega) (by clear * - hs3007932; omega)
    have l3007934 := L1 (1) (s 9 + q - 1) (by clear * - hs3007932; omega) (by clear * - hs3007932; omega)
    have A3007935 := loc2u (s 1 - q)
    have w3007936 := Wc (s 1 - q) (s 1) (by ring)
    have w3007937 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3007938 : s 1 - q = (s 8 - 1 * K) := by clear * - hs3007926; omega
    clear A3007935
    have l3007939 := L8 (-1) (s 1 - q) (by clear * - hs3007926; omega) (by clear * - hs3007932; omega)
    have l3007940 := L7 (-1) (s 1 - q - 1) (by clear * - hs3007920; omega) (by clear * - hs3007926; omega)
    have A3007941 := loc2u (s 2 - q)
    have w3007942 := Wc (s 2 - q) (s 2) (by ring)
    have w3007943 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs3007944 : s 2 - q = (s 0 + 0 * K) := by clear * - hs3007914; omega
    clear A3007941
    have l3007945 := L0 (0) (s 2 - q) (by clear * - hs3007914; omega) (by clear * - hs3007914 hs3007920; omega)
    have l3007946 := L9 (-1) (s 2 - q - 1) (by clear * - hs3007932; omega) (by clear * - hs3007914; omega)
    have A3007947 := loc2t (s 1 + q)
    have w3007948 := Wc (s 1) (s 1 + q) (by ring)
    have w3007949 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3007950 : s 1 + q = (s 3 + 0 * K) ∨ s 1 + q = (s 4 + 0 * K) := by have hR := rT_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007947 (by clear * - hs3007914 hs3007920; omega) (by clear * - hq1 hs3007926; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 j9 p8 p9 p0 g7 g8 g9 w3007912 w3007913 l3007915 l3007916 w3007919 l3007922 w3007948 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p1 p8 p9 p0 g7 g8 g9 w3007913 l3007916 w3007919 l3007922 w3007948 w3007949 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p1 p3 p4 g3 g4 w3007912 l3007915 w3007949 hR; omega); (next => clear * - j3 j4 p1 p3 p4 g3 g4 w3007912 l3007915 w3007949 hR; omega); (next => clear * - j7 j8 j9 p1 p8 p9 p0 g7 g8 g9 w3007913 l3007916 w3007919 l3007922 w3007948 w3007949 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w3007948 w3007949 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3007918 l3007921 w3007948 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3007913 l3007916 w3007948 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3007913 l3007916 w3007948 hR; omega)
    clear A3007947
    rcases hs3007950 with hs3007950 | hs3007950
    ·
      have l3007951 := L3 (0) (s 1 + q) (by clear * - hs3007950; omega) (by clear * - m3 hs3007950; omega)
      have l3007952 := L2 (0) (s 1 + q - 1) (by clear * - hs3007914 hs3007920; omega) (by clear * - hs3007950; omega)
      have A3007953 := loc2t (s 3 + q)
      have w3007954 := Wc (s 3) (s 3 + q) (by ring)
      have w3007955 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007953 (by clear * - hA m3 m4 m5 m6 hs3007920 hs3007926 hs3007950; omega) (by clear * - m3 m4 m5 m6 hs3007920; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j7 j8 p3 p8 g7 g8 w3007912 l3007915 w3007919 l3007922 w3007955 hR; omega); (next => clear * - j7 j8 p3 p8 g7 g8 w3007912 l3007915 w3007919 l3007922 w3007955 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k5 k6 p3 p4 p5 p6 p7 p0 g3 g4 g7 w3007912 l3007915 w3007918 l3007921 w3007955 hR; omega); (next => clear * - j1 j3 p1 p0 g1 g3 w3007913 l3007916 w3007954 w3007955 hR; omega); (next => clear * - j7 j8 j9 p8 p9 p0 g7 g8 g9 w3007913 l3007916 w3007919 l3007922 w3007948 l3007951 w3007954 hR; omega))
    ·
      have l3007956 := L4 (0) (s 1 + q) (by clear * - hs3007950; omega) (by clear * - m4 hs3007950; omega)
      have l3007957 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs3007950; omega) (by clear * - hs3007950; omega)
      have A3007958 := loc2t (s 2 + q)
      have w3007959 := Wc (s 2) (s 2 + q) (by ring)
      have w3007960 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3007961 : s 2 + q = (s 6 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007958 (by clear * - m1 hs3007950; omega) (by clear * - hq1 hs3007914; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 p3 g1 g3 w3007948 w3007949 l3007956 l3007957 w3007959 hR; omega); (next => clear * - j3 j6 p1 p3 p6 p7 g3 g6 w3007919 l3007922 w3007949 l3007957 w3007959 hR; omega); (next => clear * - j1 j3 p2 p3 g1 g3 w3007949 l3007957 w3007959 w3007960 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p2 p3 g1 g3 w3007949 l3007957 w3007959 w3007960 hR; omega); (next => clear * - j5 j6 p2 p5 p6 g5 g6 w3007948 l3007956 w3007960 hR; omega); (next => clear * - j1 j3 p2 p3 g1 g3 w3007949 l3007957 w3007959 w3007960 hR; omega); (next => clear * - j1 j3 p3 g1 g3 w3007924 l3007927 w3007949 l3007957 w3007959 hR; omega); (next => clear * - j1 j3 p3 g1 g3 w3007924 l3007927 w3007949 l3007957 w3007959 hR; omega); (next => clear * - j1 j3 p3 p0 g1 g3 w3007913 l3007916 w3007949 l3007957 w3007959 hR; omega); (next => clear * - j1 j3 p3 p0 g1 g3 w3007913 l3007916 w3007949 l3007957 w3007959 hR; omega)
      clear A3007958
      have l3007962 := L6 (0) (s 2 + q) (by clear * - hs3007961; omega) (by clear * - m6 hs3007961; omega)
      have l3007963 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs3007961; omega) (by clear * - hs3007961; omega)
      have A3007964 := loc2t (s 4 + q)
      have w3007965 := Wc (s 4) (s 4 + q) (by ring)
      have w3007966 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007964 (by clear * - hA m6 hs3007914 hs3007920 hs3007950 hs3007961; omega) (by clear * - m4 m5 m6 hs3007920; omega); clear * - j3 j4 p3 p4 g3 g4 w3007912 l3007915 w3007965 hR; omega)
  ·
    have l3007967 := L5 (0) (s 0 + q) (by clear * - hs3007914; omega) (by clear * - m5 hs3007914; omega)
    have l3007968 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3007914; omega) (by clear * - hs3007914; omega)
    have A3007969 := loc2u (s 0 - q)
    have w3007970 := Wc (s 0 - q) (s 0) (by ring)
    have w3007971 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007969 (by clear * - hq1 hs3007914; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007912 w3007913 l3007967 l3007968 w3007971 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007912 w3007913 l3007967 l3007968 w3007971 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007913 l3007968 w3007970 w3007971 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 k2 p1 p2 p3 p4 p6 g1 g3 g4 g6 w3007912 w3007913 l3007967 l3007968 w3007971 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007913 l3007968 w3007970 w3007971 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3007970 w3007971 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 g1 g3 g4 w3007913 l3007968 w3007970 w3007971 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w3007913 l3007968 w3007970 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w3007913 l3007968 w3007970 hR; omega))
  ·
    have l3007972 := L6 (0) (s 0 + q) (by clear * - hs3007914; omega) (by clear * - m6 hs3007914; omega)
    have l3007973 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3007914; omega) (by clear * - hs3007914; omega)
    have A3007974 := loc2t (s 5 + q)
    have w3007975 := Wc (s 5) (s 5 + q) (by ring)
    have w3007976 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3007977 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007974 (by clear * - m0 m1 m2 m3 m4 hs3007914; omega) (by clear * - hq1 m5 hs3007914; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 g1 g3 g4 g5 w3007912 w3007913 l3007972 l3007973 w3007976 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 g1 g3 g4 g5 w3007912 w3007913 l3007972 l3007973 w3007976 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3007913 l3007973 w3007975 hR; omega); (next => clear * - j5 j8 p8 g5 g8 w3007975 w3007976 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3007913 l3007973 w3007976 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3007913 l3007973 w3007976 hR; omega); (next => clear * - hR; omega)
    clear A3007974
    have l3007978 := L9 (0) (s 5 + q) (by clear * - hs3007977; omega) (by clear * - hs3007977; omega)
    have l3007979 := L9 (0) (s 5 + q - 1) (by clear * - hs3007977; omega) (by clear * - hs3007977; omega)
    have A3007980 := loc2t (s 6 + q)
    have w3007981 := Wc (s 6) (s 6 + q) (by ring)
    have w3007982 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007980 (by clear * - m5 hs3007977; omega) (by clear * - hq1 hs3007914; omega); clear * - j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p5 p0 g1 g3 g4 w3007912 l3007972 w3007976 l3007979 w3007981 hR; omega)

end J10CycleWords
