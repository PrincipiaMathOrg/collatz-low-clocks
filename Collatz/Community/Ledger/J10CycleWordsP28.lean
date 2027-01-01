import Collatz.Community.Ledger.J10CycleWordsLoc3

/-!
# `J = 10` cycle words: generated case analysis, part 28

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-++++++++-, -+++++++++ of the labels `(v 0, …, v 9)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J10CycleWords

set_option maxHeartbeats 4000000

theorem sub2012336 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2012337 := loc2t (s 0 + q)
  have w2012338 := Wc (s 0) (s 0 + q) (by ring)
  have w2012339 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2012337 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g3 g4 g5 g6 g7 g8 w2012339 hR; omega); (next => clear * - j1 p1 g1 w2012338 hR; omega); (next => clear * - j1 p1 g1 w2012338 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w2012338 w2012339 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2012338 hR; omega); (next => clear * - j1 j2 j3 p1 p2 p3 g1 g2 g3 w2012338 hR; omega); (next => clear * - j1 j2 j3 p1 p2 p3 g1 g2 g3 w2012338 hR; omega); (next => clear * - j1 j2 j3 j4 p1 p2 p3 p4 g1 g2 g3 g4 w2012338 hR; omega); (next => clear * - j1 j2 j3 j4 p1 p2 p3 p4 g1 g2 g3 g4 w2012338 hR; omega); (next => clear * - j1 j2 j3 j4 j5 p1 p2 p3 p4 p5 g1 g2 g3 g4 g5 w2012338 hR; omega); (next => clear * - j1 j2 j3 j4 j5 p1 p2 p3 p4 p5 g1 g2 g3 g4 g5 w2012338 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 g6 w2012338 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 g6 w2012338 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g3 g4 g5 g6 g7 w2012338 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g3 g4 g5 g6 g7 w2012338 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g3 g4 g5 g6 g7 g8 w2012338 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g3 g4 g5 g6 g7 g8 w2012338 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g5 g6 g7 g8 w2012338 w2012339 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g3 g4 g5 g6 g7 g8 w2012338 hR; omega))
theorem sub3009966 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3009967 := loc2t (s 0 + q)
  have w3009968 := Wc (s 0) (s 0 + q) (by ring)
  have w3009969 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009967 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 j3 j4 j5 j6 j7 j8 j9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g3 g4 g5 g6 g7 g8 g9 w3009969 hR; omega); (next => clear * - j1 p1 g1 w3009968 hR; omega); (next => clear * - j1 p1 g1 w3009968 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w3009968 w3009969 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3009968 hR; omega); (next => clear * - j1 j2 j3 p1 p2 p3 g1 g2 g3 w3009968 hR; omega); (next => clear * - j1 j2 j3 p1 p2 p3 g1 g2 g3 w3009968 hR; omega); (next => clear * - j1 j2 j3 j4 p1 p2 p3 p4 g1 g2 g3 g4 w3009968 hR; omega); (next => clear * - j1 j2 j3 j4 p1 p2 p3 p4 g1 g2 g3 g4 w3009968 hR; omega); (next => clear * - j1 j2 j3 j4 j5 p1 p2 p3 p4 p5 g1 g2 g3 g4 g5 w3009968 hR; omega); (next => clear * - j1 j2 j3 j4 j5 p1 p2 p3 p4 p5 g1 g2 g3 g4 g5 w3009968 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 g6 w3009968 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 g6 w3009968 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g3 g4 g5 g6 g7 w3009968 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g3 g4 g5 g6 g7 w3009968 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g3 g4 g5 g6 g7 g8 w3009968 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g3 g4 g5 g6 g7 g8 w3009968 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g5 g6 g7 g8 w3009968 w3009969 hR; omega); (next => clear * - j1 j2 j3 j4 j5 j6 j7 j8 j9 p1 p2 p3 p4 p5 p6 p7 p8 p9 g1 g2 g3 g4 g5 g6 g7 g8 g9 w3009968 hR; omega))

end J10CycleWords
