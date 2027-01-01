import Collatz.Community.Ledger.J10CycleWordsLoc3

/-!
# `J = 10` cycle words: generated case analysis, part 6

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
--+-+--+-+, --+-+--++-, --+-+--+++, --+-+-+---, --+-+-+--+, --+-+-+-+-, --+-+-+-++, --+-+-++--, --+-+-++-+ of the labels `(v 0, …, v 9)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J10CycleWords

set_option maxHeartbeats 4000000

theorem sub1004100 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1004076 : s 0 + q = (s 3 + 0 * K))
    (hs1004097 : s 3 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1004074 := Wc (s 0) (s 0 + q) (by ring)
  have w1004075 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1004091 := L3 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - m3 hs1004076; omega)
  have l1004092 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1004076; omega) (by clear * - hs1004076; omega)
  have w1004095 := Wc (s 3 - q) (s 3) (by ring)
  have w1004096 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1004098 := L0 (0) (s 3 - q) (by clear * - hs1004076; omega) (by clear * - m0 hs1004076; omega)
  have l1004099 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1004076; omega) (by clear * - hs1004076; omega)
  have A1004101 := loc2t (s 9 + q)
  have w1004102 := Wc (s 9) (s 9 + q) (by ring)
  have w1004103 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1004104 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) ∨ s 9 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by have hR := rT_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004101 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs1004076; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1004103 hR; omega); (next => clear * - j9 g9 w1004103 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004102 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004102 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1004101
  rcases hs1004104 with hs1004104 | hs1004104 | hs1004104
  ·
    have l1004105 := L0 (1) (s 9 + q) (by clear * - hs1004104; omega) (by clear * - hs1004104; omega)
    have l1004106 := L0 (1) (s 9 + q - 1) (by clear * - hs1004104; omega) (by clear * - hs1004104; omega)
    rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 k1 p1 p2 p0 g2 w1004075 l1004092 w1004102 l1004105; omega) with h1004107 | h1004107
    ·
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j4 j5 j6 j7 j8 j9 k5 k6 k8 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g4 g7 g9 w1004074 w1004075 l1004091 l1004092 h1004107; omega) with h1004108 | h1004108
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004102 l1004105; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004102 l1004105; omega
        have e2 : v 2 = 1 := by clear * - h1004107; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004102 l1004105; omega
        have e4 : v 4 = 1 := by clear * - h1004108; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004102 l1004105; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004102 l1004105; omega
        have e7 : v 7 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g8 g9 w1004074 w1004075 l1004091 l1004092 w1004103 l1004106 h1004107 h1004108; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004102 l1004105; omega
        have e9 : v 9 = 1 := by clear * - j1 j2 j9 p1 p2 p0 g1 g9 w1004075 l1004092 w1004103 l1004106 h1004107; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004102 l1004105; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004102 l1004105; omega
        have e2 : v 2 = 1 := by clear * - h1004107; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004102 l1004105; omega
        have e4 : v 4 = 2 := by clear * - h1004108; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004102 l1004105; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004102 l1004105; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j2 j4 j5 j6 j7 j8 j9 k5 k6 k8 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g7 g9 w1004074 w1004075 l1004091 l1004092 h1004107 h1004108; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004102 l1004105; omega
        have e9 : v 9 = 1 := by clear * - j1 j2 j9 p1 p2 p0 g1 g9 w1004075 l1004092 w1004103 l1004106 h1004107; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
    ·
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004102 l1004105; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004102 l1004105; omega
      have e2 : v 2 = 2 := by clear * - h1004107; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004102 l1004105; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004102 l1004105 h1004107; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004102 l1004105; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004102 l1004105; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004102 l1004105 h1004107; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004102 l1004105; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1004102 w1004103 l1004105 l1004106; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
  ·
    have l1004109 := L2 (1) (s 9 + q) (by clear * - hs1004104; omega) (by clear * - m9 hlast hs1004076; omega)
    have l1004110 := L1 (1) (s 9 + q - 1) (by clear * - m1 hs1004104; omega) (by clear * - hs1004104; omega)
    have A1004111 := loc2u (s 2 - q)
    have w1004112 := Wc (s 2 - q) (s 2) (by ring)
    have w1004113 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1004114 : s 2 - q = (s 9 - 1 * K) := by clear * - hs1004104; omega
    clear A1004111
    have l1004115 := L9 (-1) (s 2 - q) (by clear * - hs1004114; omega) (by clear * - m2 hs1004076; omega)
    have l1004116 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hs1004114; omega) (by clear * - hs1004104; omega)
    have A1004117 := loc2t (s 2 + q)
    have w1004118 := Wc (s 2) (s 2 + q) (by ring)
    have w1004119 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1004120 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004117 (by clear * - m0 m1 hs1004076; omega) (by clear * - hq1 hs1004104; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w1004074 l1004091 w1004119 hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w1004074 l1004091 w1004119 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 g0 g1 g6 w1004075 l1004092 w1004118 w1004119 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 g0 g1 g8 w1004075 l1004092 w1004118 w1004119 hR; omega); (next => clear * - hR; omega)
    clear A1004117
    rcases hs1004120 with hs1004120 | hs1004120 | hs1004120 | hs1004120 | hs1004120 | hs1004120 | hs1004120
    ·
      have l1004121 := L3 (0) (s 2 + q) (by clear * - hs1004120; omega) (by clear * - hs1004120; omega)
      have l1004122 := L3 (0) (s 2 + q - 1) (by clear * - hs1004120; omega) (by clear * - hs1004120; omega)
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j4 j5 j6 j7 j8 k5 k6 k8 p1 p2 p4 p5 p6 p7 p8 p9 g1 g4 g7 w1004075 l1004092 w1004103 l1004110 w1004118 w1004119 l1004121 l1004122; omega) with h1004123 | h1004123
      ·
        rcases (show v 7 = 1 ∨ v 7 = 2 from by clear * - j0 j1 j4 j5 j6 j7 j8 k5 k6 k8 p1 p2 p4 p5 p6 p7 p8 p9 g1 g4 g7 w1004075 l1004092 w1004103 l1004110 w1004118 w1004119 l1004121 l1004122; omega) with h1004124 | h1004124
        ·
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004119 l1004122; omega
          have e2 : v 2 = 1 := by clear * - j2 g2 w1004118 w1004119 l1004121 l1004122; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
          have e4 : v 4 = 1 := by clear * - h1004123; omega
          have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
          have e7 : v 7 = 1 := by clear * - h1004124; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
          have e9 : v 9 = 2 := by clear * - j0 j1 j4 j5 j6 j7 j8 j9 p1 p2 p4 p5 p6 p7 p8 p9 p0 g0 g1 g5 g6 g8 w1004075 l1004092 w1004103 l1004110 w1004118 w1004119 l1004121 l1004122 h1004123 h1004124; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
        ·
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004119 l1004122; omega
          have e2 : v 2 = 1 := by clear * - j2 g2 w1004118 w1004119 l1004121 l1004122; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
          have e4 : v 4 = 1 := by clear * - h1004123; omega
          have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
          have e7 : v 7 = 2 := by clear * - h1004124; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
          have e9 : v 9 = 1 := by clear * - j0 j1 j4 j5 j6 j7 j8 j9 k5 k6 k8 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g4 g9 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122 h1004124; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
      ·
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004119 l1004122; omega
        have e2 : v 2 = 1 := by clear * - j2 g2 w1004118 w1004119 l1004121 l1004122; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
        have e4 : v 4 = 2 := by clear * - h1004123; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j4 j5 j6 j7 j8 k5 k6 k8 p1 p2 p4 p5 p6 p7 p8 p9 g1 g7 w1004075 l1004092 w1004103 l1004110 w1004118 w1004119 l1004121 l1004122 h1004123; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122; omega
        have e9 : v 9 = 1 := by clear * - j0 j1 j4 j5 j6 j7 j8 j9 k5 k6 k8 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g7 g9 w1004075 l1004092 w1004118 w1004119 l1004121 l1004122 h1004123; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
    ·
      have l1004125 := L4 (0) (s 2 + q) (by clear * - hs1004120; omega) (by clear * - m4 hs1004120; omega)
      have l1004126 := L3 (0) (s 2 + q - 1) (by clear * - m0 m1 hs1004076; omega) (by clear * - hs1004120; omega)
      have A1004127 := loc2t (s 1 + q)
      have w1004128 := Wc (s 1) (s 1 + q) (by ring)
      have w1004129 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1004130 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 hs1004076 hs1004120; omega
      clear A1004127
      have l1004131 := L3 (0) (s 1 + q) (by clear * - hs1004130; omega) (by clear * - hs1004130; omega)
      have l1004132 := L3 (0) (s 1 + q - 1) (by clear * - hs1004130; omega) (by clear * - hs1004130; omega)
      have A1004133 := loc2t (s 4 + q)
      have w1004134 := Wc (s 4) (s 4 + q) (by ring)
      have w1004135 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1004136 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004133 (by clear * - hA m4 m5 m6 m7 m8 hs1004104 hs1004120; omega) (by clear * - m4 m5 m6 m7 m8 hs1004104; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w1004119 l1004126 w1004135 hR; omega); (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w1004119 l1004126 w1004135 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1004074 l1004091 w1004134 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1004074 l1004091 w1004134 hR; omega)
      clear A1004133
      have l1004137 := L0 (1) (s 4 + q) (by clear * - hs1004136; omega) (by clear * - hs1004136; omega)
      have l1004138 := L0 (1) (s 4 + q - 1) (by clear * - hs1004136; omega) (by clear * - hs1004136; omega)
      have A1004139 := loc2t (s 7 + q)
      have w1004140 := Wc (s 7) (s 7 + q) (by ring)
      have w1004141 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1004142 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004139 (by clear * - m4 m5 m6 hs1004136; omega) (by clear * - m7 m8 hs1004114; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1004134 l1004137 w1004141 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1004134 l1004137 w1004141 hR; omega); (next => clear * - hR; omega)
      clear A1004139
      have l1004143 := L1 (1) (s 7 + q) (by clear * - hs1004142; omega) (by clear * - hs1004142; omega)
      have l1004144 := L1 (1) (s 7 + q - 1) (by clear * - hs1004142; omega) (by clear * - hs1004142; omega)
      have A1004145 := loc2t (s 3 + q)
      have w1004146 := Wc (s 3) (s 3 + q) (by ring)
      have w1004147 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1004148 : s 3 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ s 3 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004145 (by clear * - m2 hs1004120; omega) (by clear * - hq1 hs1004076; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 p4 g4 w1004146 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p3 p5 p6 g5 g6 w1004118 l1004125 w1004147 hR; omega); (next => clear * - j5 j6 p3 p5 p6 g5 g6 w1004118 l1004125 w1004147 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j8 p1 p3 p8 g0 g1 g8 w1004075 l1004092 w1004140 l1004143 w1004147 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004119 l1004126 w1004146 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004119 l1004126 w1004146 hR; omega)
      clear A1004145
      rcases hs1004148 with hs1004148 | hs1004148 | hs1004148 | hs1004148 | hs1004148
      ·
        have l1004149 := L5 (0) (s 3 + q) (by clear * - hs1004148; omega) (by clear * - m5 hs1004148; omega)
        have l1004150 := L4 (0) (s 3 + q - 1) (by clear * - m2 hs1004120; omega) (by clear * - hs1004148; omega)
        have A1004151 := loc2t (s 8 + q)
        have w1004152 := Wc (s 8) (s 8 + q) (by ring)
        have w1004153 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
        have hs1004154 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m7 m8 hs1004104 hs1004142; omega
        clear A1004151
        have l1004155 := L1 (1) (s 8 + q) (by clear * - hs1004154; omega) (by clear * - hs1004154; omega)
        have l1004156 := L1 (1) (s 8 + q - 1) (by clear * - hs1004154; omega) (by clear * - hs1004154; omega)
        have A1004157 := loc2u (s 0 - q)
        have w1004158 := Wc (s 0 - q) (s 0) (by ring)
        have w1004159 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
        exfalso; (have hR := rU_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004157 (by clear * - m5 m6 m7 m8 m9 hlast hs1004148; omega) (by clear * - hs1004136; omega); clear * - j0 j1 p1 p2 g0 g1 w1004119 l1004126 w1004159 hR; omega)
      ·
        have l1004160 := L5 (0) (s 3 + q) (by clear * - hs1004148; omega) (by clear * - hs1004148; omega)
        have l1004161 := L5 (0) (s 3 + q - 1) (by clear * - hs1004148; omega) (by clear * - hs1004148; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p3 g0 g1 w1004075 l1004092 w1004119 l1004126 w1004146 w1004147 l1004160 l1004161; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004119 l1004126; omega
        have e2 : v 2 = 1 := by clear * - j2 p3 g2 w1004119 l1004126 w1004146 w1004147 l1004160 l1004161; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p3 g1 g3 w1004075 l1004092 w1004119 l1004126 w1004146 w1004147 l1004160 l1004161; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 g4 w1004074 l1004091 w1004134 l1004137; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p3 g1 g5 w1004075 l1004092 w1004119 l1004126 w1004146 w1004147 l1004160 l1004161; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p3 g1 g6 w1004075 l1004092 w1004119 l1004126 w1004146 w1004147 l1004160 l1004161; omega
        have e7 : v 7 = 1 := by clear * - j7 g7 w1004140 w1004141 l1004143 l1004144; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p3 g1 g8 w1004075 l1004092 w1004119 l1004126 w1004146 w1004147 l1004160 l1004161; omega
        have e9 : v 9 = 2 := by clear * - j0 j1 j8 j9 p1 p2 p3 p8 p9 p0 g0 g1 g8 w1004075 l1004092 w1004103 l1004110 w1004119 l1004126 w1004140 l1004143 w1004146 w1004147 l1004160 l1004161; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
      ·
        have l1004162 := L6 (0) (s 3 + q) (by clear * - hs1004148; omega) (by clear * - m6 hs1004148; omega)
        have l1004163 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs1004148; omega) (by clear * - hs1004148; omega)
        have e0 : v 0 = -1 := by clear * - j0 j5 p3 p5 g0 g5 w1004075 l1004092 w1004134 l1004137 w1004147 l1004163; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004119 l1004126; omega
        have e2 : v 2 = 1 := by clear * - j2 j5 p3 p5 g2 g5 w1004074 l1004091 w1004119 l1004126 w1004134 l1004137 w1004147 l1004163; omega
        have e3 : v 3 = -1 := by clear * - j0 j5 k3 p3 p5 g3 g5 w1004075 l1004092 w1004134 l1004137 w1004147 l1004163; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 g4 w1004074 l1004091 w1004134 l1004137; omega
        have e5 : v 5 = -1 := by clear * - j3 j5 p5 g3 g5 w1004074 l1004091 w1004134 l1004137 w1004147 l1004163; omega
        have e6 : v 6 = -1 := by clear * - j0 j5 k6 p3 p5 g5 g6 w1004075 l1004092 w1004134 l1004137 w1004147 l1004163; omega
        have e7 : v 7 = 1 := by clear * - j7 g7 w1004140 w1004141 l1004143 l1004144; omega
        have e8 : v 8 = -1 := by clear * - j0 j5 k8 p3 p5 g5 g8 w1004075 l1004092 w1004134 l1004137 w1004147 l1004163; omega
        have e9 : v 9 = 2 := by clear * - j0 j1 j5 j8 j9 p1 p2 p3 p5 p8 p9 p0 g0 g1 g5 g8 w1004074 w1004075 l1004091 l1004092 w1004103 l1004110 w1004119 l1004126 w1004134 l1004137 w1004140 l1004143 w1004147 l1004163; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
      ·
        have l1004164 := L7 (0) (s 3 + q) (by clear * - hs1004148; omega) (by clear * - hs1004148; omega)
        have l1004165 := L7 (0) (s 3 + q - 1) (by clear * - hs1004148; omega) (by clear * - hs1004148; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p3 g0 g1 w1004075 l1004092 w1004119 l1004126 w1004146 w1004147 l1004164 l1004165; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004119 l1004126; omega
        have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1004140 l1004143 w1004147 l1004165; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p3 g1 g3 w1004075 l1004092 w1004119 l1004126 w1004146 w1004147 l1004164 l1004165; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 g4 w1004074 l1004091 w1004134 l1004137; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p3 g1 g5 w1004075 l1004092 w1004119 l1004126 w1004146 w1004147 l1004164 l1004165; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p3 g1 g6 w1004075 l1004092 w1004119 l1004126 w1004146 w1004147 l1004164 l1004165; omega
        have e7 : v 7 = 1 := by clear * - j7 g7 w1004140 w1004141 l1004143 l1004144; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p3 g1 g8 w1004075 l1004092 w1004119 l1004126 w1004146 w1004147 l1004164 l1004165; omega
        have e9 : v 9 = 2 := by clear * - j0 j1 j8 j9 p1 p3 p8 p9 p0 g0 g1 g8 w1004075 l1004092 w1004103 l1004110 w1004140 l1004143 w1004147 l1004165; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
      ·
        have l1004166 := L8 (0) (s 3 + q) (by clear * - hs1004148; omega) (by clear * - m8 hs1004148; omega)
        have l1004167 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs1004148; omega) (by clear * - hs1004148; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p3 g0 g1 w1004075 l1004092 w1004140 l1004143 w1004147 l1004167; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004119 l1004126; omega
        have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1004140 l1004143 w1004147 l1004167; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p3 g1 g3 w1004075 l1004092 w1004140 l1004143 w1004147 l1004167; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 g4 w1004074 l1004091 w1004134 l1004137; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p3 g1 g5 w1004075 l1004092 w1004140 l1004143 w1004147 l1004167; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p3 g1 g6 w1004075 l1004092 w1004140 l1004143 w1004147 l1004167; omega
        have e7 : v 7 = 1 := by clear * - j7 g7 w1004140 w1004141 l1004143 l1004144; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p3 g1 g8 w1004075 l1004092 w1004140 l1004143 w1004147 l1004167; omega
        have e9 : v 9 = 2 := by clear * - j0 j1 j8 j9 p1 p3 p8 p9 p0 g0 g1 g8 w1004075 l1004092 w1004103 l1004110 w1004140 l1004143 w1004147 l1004167; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
    ·
      have l1004168 := L5 (0) (s 2 + q) (by clear * - hs1004120; omega) (by clear * - hs1004120; omega)
      have l1004169 := L5 (0) (s 2 + q - 1) (by clear * - hs1004120; omega) (by clear * - hs1004120; omega)
      rcases (show v 7 = 1 ∨ v 7 = 2 from by clear * - j0 j1 j6 j7 j8 k6 k8 p1 p2 p6 p7 p8 p9 g1 g7 w1004075 l1004092 w1004103 l1004110 w1004118 w1004119 l1004168 l1004169; omega) with h1004170 | h1004170
      ·
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1004075 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 g1 w1004075 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e2 : v 2 = 1 := by clear * - j2 g2 w1004118 w1004119 l1004168 l1004169; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1004075 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 g1 g4 w1004074 w1004075 l1004091 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w1004075 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1004075 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e7 : v 7 = 1 := by clear * - h1004170; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1004075 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e9 : v 9 = 2 := by clear * - j0 j1 j6 j7 j8 j9 p1 p2 p6 p7 p8 p9 p0 g0 g1 g6 g8 w1004075 l1004092 w1004103 l1004110 w1004118 w1004119 l1004168 l1004169 h1004170; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
      ·
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1004075 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 g1 w1004075 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e2 : v 2 = 1 := by clear * - j2 g2 w1004118 w1004119 l1004168 l1004169; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1004075 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 g1 g4 w1004074 w1004075 l1004091 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w1004075 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1004075 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e7 : v 7 = 2 := by clear * - h1004170; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1004075 l1004092 w1004118 w1004119 l1004168 l1004169; omega
        have e9 : v 9 = 1 := by clear * - j0 j1 j6 j7 j8 j9 k6 k8 p1 p2 p6 p7 p8 p9 p0 g1 g9 w1004075 l1004092 w1004118 w1004119 l1004168 l1004169 h1004170; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
    ·
      have l1004171 := L6 (0) (s 2 + q) (by clear * - hs1004120; omega) (by clear * - hs1004120; omega)
      have l1004172 := L6 (0) (s 2 + q - 1) (by clear * - hs1004120; omega) (by clear * - hs1004120; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1004075 l1004092 w1004118 w1004119 l1004171 l1004172; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 g1 w1004075 l1004092 w1004118 w1004119 l1004171 l1004172; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004118 w1004119 l1004171 l1004172; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1004075 l1004092 w1004118 w1004119 l1004171 l1004172; omega
      have e4 : v 4 = 2 := by clear * - j0 j1 j3 j4 j5 j6 k5 k6 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w1004074 w1004075 l1004091 l1004092 w1004118 w1004119 l1004171 l1004172; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w1004075 l1004092 w1004118 w1004119 l1004171 l1004172; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1004075 l1004092 w1004118 w1004119 l1004171 l1004172; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j7 j8 k8 p1 p7 p8 p9 g1 g7 w1004075 l1004092 w1004103 l1004110 w1004118 l1004171; omega
      have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1004075 l1004092 w1004118 w1004119 l1004171 l1004172; omega
      have e9 : v 9 = 1 := by clear * - j0 j1 j7 j8 j9 k8 p1 p2 p7 p8 p9 p0 g1 g7 g9 w1004075 l1004092 w1004118 w1004119 l1004171 l1004172; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
    ·
      have l1004173 := L7 (0) (s 2 + q) (by clear * - hs1004120; omega) (by clear * - m7 hs1004120; omega)
      have l1004174 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1004120; omega) (by clear * - hs1004120; omega)
      have A1004175 := loc2t (s 7 + q)
      have w1004176 := Wc (s 7) (s 7 + q) (by ring)
      have w1004177 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1004178 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004175 (by clear * - hA m2 m3 m4 m5 m6 hs1004114 hs1004120; omega) (by clear * - m7 m8 hs1004114; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p7 p0 g0 g1 w1004119 l1004174 w1004177 hR; omega); (next => clear * - j0 j1 p1 p2 p7 p0 g0 g1 w1004119 l1004174 w1004177 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p1 g1 g7 w1004176 w1004177 hR; omega); (next => clear * - hR; omega)
      clear A1004175
      rcases hs1004178 with hs1004178 | hs1004178
      ·
        have l1004179 := L0 (1) (s 7 + q) (by clear * - hs1004178; omega) (by clear * - hs1004178; omega)
        have l1004180 := L0 (1) (s 7 + q - 1) (by clear * - hs1004178; omega) (by clear * - hs1004178; omega)
        have A1004181 := loc2u (s 4 - q)
        have w1004182 := Wc (s 4 - q) (s 4) (by ring)
        have w1004183 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
        exfalso; (have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004181 (by clear * - m3 hs1004076; omega) (by clear * - m4 m5 m6 hs1004120; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1004177 l1004180 w1004182 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1004074 l1004091 w1004182 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1004074 l1004091 w1004182 hR; omega))
      ·
        have l1004184 := L1 (1) (s 7 + q) (by clear * - hs1004178; omega) (by clear * - hs1004178; omega)
        have l1004185 := L1 (1) (s 7 + q - 1) (by clear * - hs1004178; omega) (by clear * - hs1004178; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 g0 g1 w1004075 l1004092 w1004118 l1004173 w1004176 l1004184; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 g1 w1004075 l1004092 w1004118 l1004173 w1004176 l1004184; omega
        have e2 : v 2 = 1 := by clear * - j2 p2 g2 w1004118 l1004173 w1004176 l1004184; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 g1 g3 w1004075 l1004092 w1004118 l1004173 w1004176 l1004184; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k6 p1 p4 p5 p6 p7 g1 g4 g7 w1004074 w1004075 l1004091 l1004092 w1004118 l1004173 w1004176 l1004184; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 g1 g5 w1004075 l1004092 w1004118 l1004173 w1004176 l1004184; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 g1 g6 w1004075 l1004092 w1004118 l1004173 w1004176 l1004184; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k6 p1 p4 p5 p6 p7 g1 g4 g7 w1004074 w1004075 l1004091 l1004092 w1004118 l1004173 w1004176 l1004184; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 g1 g8 w1004075 l1004092 w1004118 l1004173 w1004176 l1004184; omega
        have e9 : v 9 = 2 := by clear * - j0 j1 j8 j9 k8 p1 p8 p9 p0 g1 g8 w1004075 l1004092 w1004118 l1004173 w1004176 l1004184; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
    ·
      have l1004186 := L7 (0) (s 2 + q) (by clear * - hs1004120; omega) (by clear * - hs1004120; omega)
      have l1004187 := L7 (0) (s 2 + q - 1) (by clear * - hs1004120; omega) (by clear * - hs1004120; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1004075 l1004092 w1004118 w1004119 l1004186 l1004187; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 g1 w1004075 l1004092 w1004118 w1004119 l1004186 l1004187; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004118 w1004119 l1004186 l1004187; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1004075 l1004092 w1004118 w1004119 l1004186 l1004187; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k6 p1 p2 p4 p5 p6 p7 g1 g4 g7 w1004074 w1004075 l1004091 l1004092 w1004118 w1004119 l1004186 l1004187; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w1004075 l1004092 w1004118 w1004119 l1004186 l1004187; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1004075 l1004092 w1004118 w1004119 l1004186 l1004187; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k6 p1 p2 p4 p5 p6 p7 g1 g4 g7 w1004074 w1004075 l1004091 l1004092 w1004118 w1004119 l1004186 l1004187; omega
      have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1004075 l1004092 w1004118 w1004119 l1004186 l1004187; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 w1004075 l1004092 w1004103 l1004110 w1004118 w1004119 l1004186 l1004187; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
    ·
      have l1004188 := L8 (0) (s 2 + q) (by clear * - hs1004120; omega) (by clear * - hs1004120; omega)
      have l1004189 := L8 (0) (s 2 + q - 1) (by clear * - hs1004120; omega) (by clear * - hs1004120; omega)
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j4 j5 j6 j7 j8 k5 k6 k8 p1 p4 p5 p6 p7 p8 p9 g1 g4 g7 w1004074 w1004075 l1004091 l1004092 w1004103 l1004110 w1004118 l1004188; omega) with h1004190 | h1004190
      ·
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p9 g0 g1 w1004075 l1004092 w1004103 l1004110 w1004118 l1004188; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p9 g1 w1004075 l1004092 w1004103 l1004110 w1004118 l1004188; omega
        have e2 : v 2 = 1 := by clear * - j2 p2 p9 g2 w1004103 l1004110 w1004118 l1004188; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p9 g1 g3 w1004075 l1004092 w1004103 l1004110 w1004118 l1004188; omega
        have e4 : v 4 = 1 := by clear * - h1004190; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p9 g1 g5 w1004075 l1004092 w1004103 l1004110 w1004118 l1004188; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p9 g1 g6 w1004075 l1004092 w1004103 l1004110 w1004118 l1004188; omega
        have e7 : v 7 = 2 := by clear * - j0 j1 j3 j4 j5 j6 j7 j8 k3 k5 k6 k8 p1 p3 p4 p5 p6 p7 p8 p9 g1 g3 g5 g6 g8 w1004075 l1004092 w1004103 l1004110 w1004118 l1004188 h1004190; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p9 g1 g8 w1004075 l1004092 w1004103 l1004110 w1004118 l1004188; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1004075 l1004092 w1004118 l1004188; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
      ·
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p9 g0 g1 w1004075 l1004092 w1004103 l1004110 w1004118 l1004188; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p9 g1 w1004075 l1004092 w1004103 l1004110 w1004118 l1004188; omega
        have e2 : v 2 = 1 := by clear * - j2 p2 p9 g2 w1004103 l1004110 w1004118 l1004188; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p9 g1 g3 w1004075 l1004092 w1004103 l1004110 w1004118 l1004188; omega
        have e4 : v 4 = 2 := by clear * - h1004190; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p9 g1 g5 w1004075 l1004092 w1004103 l1004110 w1004118 l1004188; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p9 g1 g6 w1004075 l1004092 w1004103 l1004110 w1004118 l1004188; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j4 j5 j6 j7 j8 k5 k6 k8 p1 p4 p5 p6 p7 p8 p9 g1 g7 w1004074 w1004075 l1004091 l1004092 w1004103 l1004110 w1004118 l1004188 h1004190; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p9 g1 g8 w1004075 l1004092 w1004103 l1004110 w1004118 l1004188; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1004075 l1004092 w1004118 l1004188; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
  ·
    have l1004191 := L2 (1) (s 9 + q) (by clear * - hs1004104; omega) (by clear * - hs1004104; omega)
    have l1004192 := L2 (1) (s 9 + q - 1) (by clear * - hs1004104; omega) (by clear * - hs1004104; omega)
    have A1004193 := loc2t (s 2 + q)
    have w1004194 := Wc (s 2) (s 2 + q) (by ring)
    have w1004195 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1004196 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004193 (by clear * - m0 m1 hs1004076; omega) (by clear * - hq1 hs1004104; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w1004074 l1004091 w1004195 hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w1004074 l1004091 w1004195 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 j6 p1 p2 p3 p6 g1 g3 g6 w1004074 l1004091 w1004194 w1004195 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 j8 p1 p2 p3 p8 p9 g1 g3 g8 w1004074 l1004091 w1004103 l1004192 w1004195 hR; omega); (next => clear * - j1 j3 j8 p1 p2 p3 p8 p9 g1 g3 g8 w1004074 l1004091 w1004103 l1004192 w1004195 hR; omega); (next => clear * - hR; omega)
    clear A1004193
    rcases hs1004196 with hs1004196 | hs1004196 | hs1004196 | hs1004196 | hs1004196 | hs1004196
    ·
      have l1004197 := L3 (0) (s 2 + q) (by clear * - hs1004196; omega) (by clear * - hs1004196; omega)
      have l1004198 := L3 (0) (s 2 + q - 1) (by clear * - hs1004196; omega) (by clear * - hs1004196; omega)
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j4 j5 j6 j7 j8 j9 k5 k6 k8 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g4 g7 g9 w1004075 l1004092 w1004194 w1004195 l1004197 l1004198; omega) with h1004199 | h1004199
      ·
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1004075 l1004092 w1004194 w1004195 l1004197 l1004198; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004195 l1004198; omega
        have e2 : v 2 = 1 := by clear * - j2 g2 w1004194 w1004195 l1004197 l1004198; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1004075 l1004092 w1004194 w1004195 l1004197 l1004198; omega
        have e4 : v 4 = 1 := by clear * - h1004199; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w1004075 l1004092 w1004194 w1004195 l1004197 l1004198; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1004075 l1004092 w1004194 w1004195 l1004197 l1004198; omega
        have e7 : v 7 = 2 := by clear * - j0 j1 j4 j5 j6 j7 j8 j9 k5 k6 k8 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g5 g6 g8 g9 w1004075 l1004092 w1004103 l1004192 w1004194 w1004195 l1004197 l1004198 h1004199; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1004075 l1004092 w1004194 w1004195 l1004197 l1004198; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
      ·
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1004075 l1004092 w1004194 w1004195 l1004197 l1004198; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004195 l1004198; omega
        have e2 : v 2 = 1 := by clear * - j2 g2 w1004194 w1004195 l1004197 l1004198; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1004075 l1004092 w1004194 w1004195 l1004197 l1004198; omega
        have e4 : v 4 = 2 := by clear * - h1004199; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w1004075 l1004092 w1004194 w1004195 l1004197 l1004198; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1004075 l1004092 w1004194 w1004195 l1004197 l1004198; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j4 j5 j6 j7 j8 j9 k5 k6 k8 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g7 g9 w1004075 l1004092 w1004194 w1004195 l1004197 l1004198 h1004199; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1004075 l1004092 w1004194 w1004195 l1004197 l1004198; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
    ·
      have l1004200 := L4 (0) (s 2 + q) (by clear * - hs1004196; omega) (by clear * - m4 hs1004196; omega)
      have l1004201 := L3 (0) (s 2 + q - 1) (by clear * - m0 m1 hs1004076; omega) (by clear * - hs1004196; omega)
      have A1004202 := loc2t (s 1 + q)
      have w1004203 := Wc (s 1) (s 1 + q) (by ring)
      have w1004204 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1004205 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 hs1004076 hs1004196; omega
      clear A1004202
      have l1004206 := L3 (0) (s 1 + q) (by clear * - hs1004205; omega) (by clear * - hs1004205; omega)
      have l1004207 := L3 (0) (s 1 + q - 1) (by clear * - hs1004205; omega) (by clear * - hs1004205; omega)
      have A1004208 := loc2t (s 7 + q)
      have w1004209 := Wc (s 7) (s 7 + q) (by ring)
      have w1004210 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1004211 : s 7 + q = (s 2 + 1 * K) := by have hR := rT_16_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004208 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 hs1004104; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w1004210 hR; omega); (next => clear * - j5 j6 p5 p6 p7 p9 g5 g6 w1004103 l1004192 w1004194 l1004200 w1004209 w1004210 hR; omega); (next => clear * - j5 j6 p5 p6 p7 p9 g5 g6 w1004103 l1004192 w1004194 l1004200 w1004210 hR; omega); (next => clear * - j5 j6 p5 p6 p7 p9 g5 g6 w1004103 l1004192 w1004194 l1004200 w1004210 hR; omega); (next => clear * - j5 j6 p5 p6 p7 p0 g5 g6 w1004075 l1004092 w1004194 l1004200 w1004210 hR; omega); (next => clear * - j5 j6 p5 p6 p7 p0 g5 g6 w1004075 l1004092 w1004194 l1004200 w1004210 hR; omega); (next => clear * - j5 j6 j8 p5 p6 p7 p8 p9 g5 g6 g8 w1004103 l1004192 w1004194 l1004200 w1004209 w1004210 hR; omega); (next => clear * - j1 j7 p1 g1 g7 w1004209 w1004210 hR; omega); (next => clear * - j0 j1 j8 p1 p8 p9 g0 g1 g8 w1004075 l1004092 w1004103 l1004192 w1004209 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1004194 l1004200 w1004210 hR; omega)
      clear A1004208
      have l1004212 := L2 (1) (s 7 + q) (by clear * - hs1004211; omega) (by clear * - m7 m8 hs1004104; omega)
      have l1004213 := L1 (1) (s 7 + q - 1) (by clear * - hs1004196 hs1004205 hs1004211; omega) (by clear * - hs1004211; omega)
      have A1004214 := loc2t (s 4 + q)
      have w1004215 := Wc (s 4) (s 4 + q) (by ring)
      have w1004216 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1004217 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) ∨ s 4 + q = (s 9 + 0 * K) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004214 (by clear * - hA m0 m7 m8 m9 hlast hs1004196 hs1004205 hs1004211; omega) (by clear * - m4 m5 m6 hs1004211; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j8 p8 p9 g4 g8 w1004103 l1004192 w1004194 l1004200 w1004216 hR; omega); (next => clear * - j4 j8 p8 p9 g4 g8 w1004103 l1004192 w1004194 l1004200 w1004216 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w1004195 l1004201 w1004216 hR; omega); (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w1004195 l1004201 w1004216 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1004074 l1004091 w1004215 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1004074 l1004091 w1004215 hR; omega)
      clear A1004214
      rcases hs1004217 with hs1004217 | hs1004217 | hs1004217
      ·
        have l1004218 := L8 (0) (s 4 + q) (by clear * - hs1004217; omega) (by clear * - hs1004217; omega)
        have l1004219 := L8 (0) (s 4 + q - 1) (by clear * - hs1004217; omega) (by clear * - hs1004217; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p4 p9 g0 g1 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004216 l1004219; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004195 l1004201; omega
        have e2 : v 2 = 1 := by clear * - j2 p4 p9 g2 w1004103 l1004192 w1004195 l1004201 w1004216 l1004219; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p4 p9 g1 g3 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004216 l1004219; omega
        have e4 : v 4 = 1 := by clear * - j4 p9 g4 w1004103 l1004192 w1004194 l1004200 w1004216 l1004219; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p4 p9 g1 g5 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004216 l1004219; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p4 p9 g1 g6 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004216 l1004219; omega
        have e7 : v 7 = 2 := by clear * - j5 j6 j7 j8 p2 p4 p5 p6 p7 p8 p9 g5 g6 g8 w1004103 l1004192 w1004194 w1004195 l1004200 l1004201 w1004209 w1004210 l1004212 l1004213 w1004216 l1004219; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p4 p9 g1 g8 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004216 l1004219; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
      ·
        have l1004220 := L9 (0) (s 4 + q) (by clear * - hs1004217; omega) (by clear * - m9 hlast hs1004217; omega)
        have l1004221 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs1004217; omega) (by clear * - hs1004217; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p4 p9 g0 g1 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004216 l1004221; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004195 l1004201; omega
        have e2 : v 2 = 1 := by clear * - j2 p4 p9 g2 w1004103 l1004192 w1004195 l1004201 w1004216 l1004221; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p4 p9 g1 g3 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004216 l1004221; omega
        have e4 : v 4 = 1 := by clear * - j4 p9 g4 w1004103 l1004192 w1004194 l1004200 w1004216 l1004221; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p4 p9 g1 g5 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004216 l1004221; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p4 p9 g1 g6 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004216 l1004221; omega
        have e7 : v 7 = 2 := by clear * - j5 j6 j7 j8 p2 p4 p5 p6 p7 p8 p9 g5 g6 g8 w1004103 l1004192 w1004194 w1004195 l1004200 l1004201 w1004209 w1004210 l1004212 l1004213 w1004216 l1004221; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p4 p9 g1 g8 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004216 l1004221; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
      ·
        have l1004222 := L0 (1) (s 4 + q) (by clear * - hs1004217; omega) (by clear * - hs1004217; omega)
        have l1004223 := L0 (1) (s 4 + q - 1) (by clear * - hs1004217; omega) (by clear * - hs1004217; omega)
        have A1004224 := loc2t (s 3 + q)
        have w1004225 := Wc (s 3) (s 3 + q) (by ring)
        have w1004226 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs1004227 : s 3 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ s 3 + q = (s 6 + 0 * K) ∨ s 3 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004224 (by clear * - hs1004104 hs1004196; omega) (by clear * - hs1004076 hs1004205 hs1004217; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 p4 g4 w1004225 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p3 p5 p6 g5 g6 w1004194 l1004200 w1004226 hR; omega); (next => clear * - j5 j6 p3 p5 p6 g5 g6 w1004194 l1004200 w1004226 hR; omega); (next => clear * - j5 j6 j8 p2 p5 p6 p7 p8 p9 g5 g6 g8 w1004103 l1004192 w1004194 w1004195 l1004200 l1004201 w1004210 l1004213 w1004225 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004195 l1004201 w1004225 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004195 l1004201 w1004225 hR; omega)
        clear A1004224
        rcases hs1004227 with hs1004227 | hs1004227 | hs1004227 | hs1004227 | hs1004227
        ·
          have l1004228 := L5 (0) (s 3 + q) (by clear * - hs1004227; omega) (by clear * - m5 hs1004227; omega)
          have l1004229 := L4 (0) (s 3 + q - 1) (by clear * - hs1004104 hs1004196; omega) (by clear * - hs1004227; omega)
          have A1004230 := loc2t (s 8 + q)
          have w1004231 := Wc (s 8) (s 8 + q) (by ring)
          have w1004232 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
          have hs1004233 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 m9 hlast hs1004076 hs1004211; omega
          clear A1004230
          have l1004234 := L2 (1) (s 8 + q) (by clear * - hs1004233; omega) (by clear * - hs1004233; omega)
          have l1004235 := L2 (1) (s 8 + q - 1) (by clear * - hs1004233; omega) (by clear * - hs1004233; omega)
          have A1004236 := loc2u (s 0 - q)
          have w1004237 := Wc (s 0 - q) (s 0) (by ring)
          have w1004238 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
          exfalso; (have hR := rU_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004236 (by clear * - hs1004076 hs1004205 hs1004217; omega) (by clear * - hs1004217; omega); clear * - j0 j1 p1 p2 g0 g1 w1004195 l1004201 w1004238 hR; omega)
        ·
          have l1004239 := L5 (0) (s 3 + q) (by clear * - hs1004227; omega) (by clear * - hs1004227; omega)
          have l1004240 := L5 (0) (s 3 + q - 1) (by clear * - hs1004227; omega) (by clear * - hs1004227; omega)
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p3 g0 g1 w1004075 l1004092 w1004195 l1004201 w1004225 w1004226 l1004239 l1004240; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004195 l1004201; omega
          have e2 : v 2 = 1 := by clear * - j2 p3 g2 w1004195 l1004201 w1004225 w1004226 l1004239 l1004240; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p3 g1 g3 w1004075 l1004092 w1004195 l1004201 w1004225 w1004226 l1004239 l1004240; omega
          have e4 : v 4 = 1 := by clear * - j4 p4 g4 w1004074 l1004091 w1004215 l1004222; omega
          have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p3 g1 g5 w1004075 l1004092 w1004195 l1004201 w1004225 w1004226 l1004239 l1004240; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p3 g1 g6 w1004075 l1004092 w1004195 l1004201 w1004225 w1004226 l1004239 l1004240; omega
          have e7 : v 7 = 2 := by clear * - j0 j1 j6 j7 j8 p1 p2 p3 p6 p7 p8 p9 g0 g1 g6 g8 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004209 w1004210 l1004212 l1004213 w1004225 w1004226 l1004239 l1004240; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p3 g1 g8 w1004075 l1004092 w1004195 l1004201 w1004225 w1004226 l1004239 l1004240; omega
          have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
        ·
          have l1004241 := L6 (0) (s 3 + q) (by clear * - hs1004227; omega) (by clear * - m6 hs1004227; omega)
          have l1004242 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs1004227; omega) (by clear * - hs1004227; omega)
          have e0 : v 0 = -1 := by clear * - j0 j5 p3 p5 g0 g5 w1004075 l1004092 w1004215 l1004222 w1004226 l1004242; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004195 l1004201; omega
          have e2 : v 2 = 1 := by clear * - j2 j5 p3 p5 g2 g5 w1004074 l1004091 w1004195 l1004201 w1004215 l1004222 w1004226 l1004242; omega
          have e3 : v 3 = -1 := by clear * - j0 j5 k3 p3 p5 g3 g5 w1004075 l1004092 w1004215 l1004222 w1004226 l1004242; omega
          have e4 : v 4 = 1 := by clear * - j4 p4 g4 w1004074 l1004091 w1004215 l1004222; omega
          have e5 : v 5 = -1 := by clear * - j5 p3 p5 g5 w1004194 l1004200 w1004226 l1004242; omega
          have e6 : v 6 = -1 := by clear * - j0 j5 k6 p3 p5 g5 g6 w1004075 l1004092 w1004215 l1004222 w1004226 l1004242; omega
          have e7 : v 7 = 2 := by clear * - j5 j6 j7 j8 p2 p3 p5 p6 p7 p8 p9 g5 g6 g8 w1004074 l1004091 w1004103 l1004192 w1004194 w1004195 l1004200 l1004201 w1004209 w1004210 l1004212 l1004213 w1004215 l1004222 w1004226 l1004242; omega
          have e8 : v 8 = -1 := by clear * - j0 j5 k8 p3 p5 g5 g8 w1004075 l1004092 w1004215 l1004222 w1004226 l1004242; omega
          have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
        ·
          have l1004243 := L8 (0) (s 3 + q) (by clear * - hs1004227; omega) (by clear * - m8 hs1004227; omega)
          have l1004244 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs1004227; omega) (by clear * - hs1004227; omega)
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p9 g0 g1 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004225 l1004243; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004195 l1004201; omega
          have e2 : v 2 = 1 := by clear * - j2 p9 g2 w1004103 l1004192 w1004195 l1004201 w1004225 l1004243; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p9 g1 g3 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004225 l1004243; omega
          have e4 : v 4 = 1 := by clear * - j4 p4 p9 g4 w1004103 l1004192 w1004194 l1004200 w1004225 l1004243; omega
          have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p9 g1 g5 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004225 l1004243; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p9 g1 g6 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004225 l1004243; omega
          have e7 : v 7 = 2 := by clear * - j5 j6 j7 j8 p2 p5 p6 p7 p8 p9 g5 g6 g8 w1004103 l1004192 w1004194 w1004195 l1004200 l1004201 w1004209 w1004210 l1004212 l1004213 w1004225 l1004243; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p9 g1 g8 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004225 l1004243; omega
          have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
        ·
          have l1004245 := L8 (0) (s 3 + q) (by clear * - hs1004227; omega) (by clear * - hs1004227; omega)
          have l1004246 := L8 (0) (s 3 + q - 1) (by clear * - hs1004227; omega) (by clear * - hs1004227; omega)
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p9 g0 g1 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004225 l1004245; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004074 l1004091 w1004195 l1004201; omega
          have e2 : v 2 = 1 := by clear * - j2 p9 g2 w1004103 l1004192 w1004195 l1004201 w1004225 l1004245; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p9 g1 g3 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004225 l1004245; omega
          have e4 : v 4 = 1 := by clear * - j4 p4 p9 g4 w1004103 l1004192 w1004194 l1004200 w1004225 l1004245; omega
          have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p9 g1 g5 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004225 l1004245; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p9 g1 g6 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004225 l1004245; omega
          have e7 : v 7 = 2 := by clear * - j5 j6 j7 j8 p2 p5 p6 p7 p8 p9 g5 g6 g8 w1004103 l1004192 w1004194 w1004195 l1004200 l1004201 w1004209 w1004210 l1004212 l1004213 w1004225 l1004245; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p9 g1 g8 w1004075 l1004092 w1004103 l1004192 w1004195 l1004201 w1004225 l1004245; omega
          have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
    ·
      have l1004247 := L5 (0) (s 2 + q) (by clear * - hs1004196; omega) (by clear * - hs1004196; omega)
      have l1004248 := L5 (0) (s 2 + q - 1) (by clear * - hs1004196; omega) (by clear * - hs1004196; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1004075 l1004092 w1004194 w1004195 l1004247 l1004248; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 g1 w1004075 l1004092 w1004194 w1004195 l1004247 l1004248; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004194 w1004195 l1004247 l1004248; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1004075 l1004092 w1004194 w1004195 l1004247 l1004248; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 g1 g4 w1004074 w1004075 l1004091 l1004092 w1004194 w1004195 l1004247 l1004248; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w1004075 l1004092 w1004194 w1004195 l1004247 l1004248; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1004075 l1004092 w1004194 w1004195 l1004247 l1004248; omega
      have e7 : v 7 = 2 := by clear * - j0 j1 j6 j7 j8 j9 k6 k8 p1 p2 p6 p7 p8 p9 p0 g1 g6 g8 g9 w1004075 l1004092 w1004103 l1004192 w1004194 w1004195 l1004247 l1004248; omega
      have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1004075 l1004092 w1004194 w1004195 l1004247 l1004248; omega
      have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
    ·
      have l1004249 := L6 (0) (s 2 + q) (by clear * - hs1004196; omega) (by clear * - hs1004196; omega)
      have l1004250 := L6 (0) (s 2 + q - 1) (by clear * - hs1004196; omega) (by clear * - hs1004196; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1004075 l1004092 w1004194 w1004195 l1004249 l1004250; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 g1 w1004075 l1004092 w1004194 w1004195 l1004249 l1004250; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004194 w1004195 l1004249 l1004250; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1004075 l1004092 w1004194 w1004195 l1004249 l1004250; omega
      have e4 : v 4 = 2 := by clear * - j0 j1 j3 j4 j5 j6 k5 k6 p1 p2 p3 p4 p5 p6 g1 g3 g5 g6 w1004074 w1004075 l1004091 l1004092 w1004194 w1004195 l1004249 l1004250; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w1004075 l1004092 w1004194 w1004195 l1004249 l1004250; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1004075 l1004092 w1004194 w1004195 l1004249 l1004250; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j7 j8 j9 k8 p1 p2 p7 p8 p9 p0 g1 g7 g9 w1004075 l1004092 w1004194 w1004195 l1004249 l1004250; omega
      have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1004075 l1004092 w1004194 w1004195 l1004249 l1004250; omega
      have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
    ·
      have l1004251 := L7 (0) (s 2 + q) (by clear * - hs1004196; omega) (by clear * - m7 hs1004196; omega)
      have l1004252 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1004196; omega) (by clear * - hs1004196; omega)
      have A1004253 := loc2t (s 7 + q)
      have w1004254 := Wc (s 7) (s 7 + q) (by ring)
      have w1004255 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1004256 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) ∨ s 7 + q = (s 9 + 0 * K) ∨ ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004253 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1004196; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w1004255 hR; omega); (next => clear * - j7 g7 w1004255 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p7 p0 g0 g1 w1004195 l1004252 w1004255 hR; omega); (next => clear * - j0 j1 p1 p2 p7 p0 g0 g1 w1004195 l1004252 w1004255 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p1 g1 g7 w1004254 w1004255 hR; omega); (next => clear * - j0 j1 j8 p1 p8 p9 g0 g1 g8 w1004075 l1004092 w1004103 l1004192 w1004254 hR; omega)
      clear A1004253
      rcases hs1004256 with hs1004256 | hs1004256 | hs1004256
      ·
        have l1004257 := L8 (0) (s 7 + q) (by clear * - hs1004256; omega) (by clear * - hs1004256; omega)
        have l1004258 := L8 (0) (s 7 + q - 1) (by clear * - hs1004256; omega) (by clear * - hs1004256; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p7 p9 g0 g1 w1004075 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004258; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p7 p9 g1 w1004075 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004258; omega
        have e2 : v 2 = 1 := by clear * - j2 p7 p9 g2 w1004103 l1004192 w1004195 l1004252 w1004255 l1004258; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p7 p9 g1 g3 w1004075 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004258; omega
        have e4 : v 4 = 2 := by clear * - j0 j1 j3 j4 j5 j6 k5 k6 p1 p2 p3 p4 p5 p6 p7 p9 g1 g3 g5 g6 w1004074 w1004075 l1004091 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004258; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p7 p9 g1 g5 w1004075 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004258; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p7 p9 g1 g6 w1004075 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004258; omega
        have e7 : v 7 = 1 := by clear * - j7 p9 g7 w1004103 l1004192 w1004194 l1004251 w1004255 l1004258; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p7 p9 g1 g8 w1004075 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004258; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
      ·
        have l1004259 := L9 (0) (s 7 + q) (by clear * - hs1004256; omega) (by clear * - hs1004076 hs1004104 hs1004256; omega)
        have l1004260 := L8 (0) (s 7 + q - 1) (by clear * - m8 hs1004256; omega) (by clear * - hs1004256; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p7 p9 g0 g1 w1004075 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004260; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p7 p9 g1 w1004075 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004260; omega
        have e2 : v 2 = 1 := by clear * - j2 p7 p9 g2 w1004103 l1004192 w1004195 l1004252 w1004255 l1004260; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p7 p9 g1 g3 w1004075 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004260; omega
        have e4 : v 4 = 2 := by clear * - j0 j1 j3 j4 j5 j6 k5 k6 p1 p2 p3 p4 p5 p6 p7 p9 g1 g3 g5 g6 w1004074 w1004075 l1004091 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004260; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p7 p9 g1 g5 w1004075 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004260; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p7 p9 g1 g6 w1004075 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004260; omega
        have e7 : v 7 = 1 := by clear * - j7 p9 g7 w1004103 l1004192 w1004194 l1004251 w1004255 l1004260; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p7 p9 g1 g8 w1004075 l1004092 w1004103 l1004192 w1004195 l1004252 w1004255 l1004260; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
      ·
        have l1004261 := L0 (1) (s 7 + q) (by clear * - hs1004256; omega) (by clear * - hs1004256; omega)
        have l1004262 := L0 (1) (s 7 + q - 1) (by clear * - hs1004256; omega) (by clear * - hs1004256; omega)
        have e0 : v 0 = -1 := by clear * - j0 j8 p8 p9 g0 g8 w1004075 l1004092 w1004103 l1004192 w1004254 l1004261; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 p7 g1 w1004195 l1004252 w1004255 l1004262; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 j8 k1 p1 p2 p8 p9 g2 g8 w1004075 l1004092 w1004103 l1004192 w1004254 l1004261; omega
        have e3 : v 3 = -1 := by clear * - j0 j8 k3 p8 p9 g3 g8 w1004075 l1004092 w1004103 l1004192 w1004254 l1004261; omega
        have e4 : v 4 = 2 := by clear * - j0 j1 j3 j4 j5 j6 j8 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 g1 g3 g5 g6 g8 w1004074 w1004075 l1004091 l1004092 w1004103 l1004192 w1004195 l1004252 w1004254 w1004255 l1004261 l1004262; omega
        have e5 : v 5 = -1 := by clear * - j0 j8 k5 p8 p9 g5 g8 w1004075 l1004092 w1004103 l1004192 w1004254 l1004261; omega
        have e6 : v 6 = -1 := by clear * - j0 j8 k6 p8 p9 g6 g8 w1004075 l1004092 w1004103 l1004192 w1004254 l1004261; omega
        have e7 : v 7 = 1 := by clear * - j7 g7 w1004254 w1004255 l1004261 l1004262; omega
        have e8 : v 8 = -1 := by clear * - j8 p8 p9 g8 w1004103 l1004192 w1004194 l1004251; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
    ·
      have l1004263 := L8 (0) (s 2 + q) (by clear * - hs1004196; omega) (by clear * - hs1004196; omega)
      have l1004264 := L8 (0) (s 2 + q - 1) (by clear * - hs1004196; omega) (by clear * - hs1004196; omega)
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j4 j5 j6 j7 j8 k5 k6 k8 p1 p2 p4 p5 p6 p7 p8 p9 g1 g4 g7 w1004074 w1004075 l1004091 l1004092 w1004103 l1004192 w1004195 l1004264; omega) with h1004265 | h1004265
      ·
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p9 g0 g1 w1004075 l1004092 w1004103 l1004192 w1004195 l1004264; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p9 g1 w1004075 l1004092 w1004103 l1004192 w1004195 l1004264; omega
        have e2 : v 2 = 1 := by clear * - j2 p9 g2 w1004103 l1004192 w1004195 l1004264; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p9 g1 g3 w1004075 l1004092 w1004103 l1004192 w1004195 l1004264; omega
        have e4 : v 4 = 1 := by clear * - h1004265; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p9 g1 g5 w1004075 l1004092 w1004103 l1004192 w1004195 l1004264; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p9 g1 g6 w1004075 l1004092 w1004103 l1004192 w1004195 l1004264; omega
        have e7 : v 7 = 2 := by clear * - j0 j1 j3 j4 j5 j6 j7 j8 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 g1 g3 g5 g6 g8 w1004074 w1004075 l1004091 l1004092 w1004103 l1004192 w1004195 l1004264 h1004265; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p9 g1 g8 w1004075 l1004092 w1004103 l1004192 w1004195 l1004264; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
      ·
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p9 g0 g1 w1004075 l1004092 w1004103 l1004192 w1004195 l1004264; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p9 g1 w1004075 l1004092 w1004103 l1004192 w1004195 l1004264; omega
        have e2 : v 2 = 1 := by clear * - j2 p9 g2 w1004103 l1004192 w1004195 l1004264; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p9 g1 g3 w1004075 l1004092 w1004103 l1004192 w1004195 l1004264; omega
        have e4 : v 4 = 2 := by clear * - h1004265; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p9 g1 g5 w1004075 l1004092 w1004103 l1004192 w1004195 l1004264; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p9 g1 g6 w1004075 l1004092 w1004103 l1004192 w1004195 l1004264; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j4 j5 j6 j7 j8 k5 k6 k8 p1 p2 p4 p5 p6 p7 p8 p9 g1 g7 w1004074 w1004075 l1004091 l1004092 w1004103 l1004192 w1004195 l1004264 h1004265; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p9 g1 g8 w1004075 l1004092 w1004103 l1004192 w1004195 l1004264; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1004075 l1004092 w1004103 l1004192; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32

theorem sub1004093 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1004076 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1004074 := Wc (s 0) (s 0 + q) (by ring)
  have w1004075 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1004091 := L3 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - m3 hs1004076; omega)
  have l1004092 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1004076; omega) (by clear * - hs1004076; omega)
  have A1004094 := loc2u (s 3 - q)
  have w1004095 := Wc (s 3 - q) (s 3) (by ring)
  have w1004096 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs1004097 : s 3 - q = (s 0 + 0 * K) := by clear * - hs1004076; omega
  clear A1004094
  have l1004098 := L0 (0) (s 3 - q) (by clear * - hs1004076; omega) (by clear * - m0 hs1004076; omega)
  have l1004099 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1004076; omega) (by clear * - hs1004076; omega)
  exact sub1004100 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1004076 hs1004097

theorem sub1004072 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1004073 := loc2t (s 0 + q)
  have w1004074 := Wc (s 0) (s 0 + q) (by ring)
  have w1004075 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1004076 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 0 + q ∧ s 0 + q < (s 8 + 0 * K)) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 9 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004073 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1004075 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1004075 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 p4 g0 g4 w1004074 w1004075 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1004074 w1004075 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1004074 w1004075 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1004075 hR; omega); (next => clear * - j9 p9 p0 g9 w1004075 hR; omega); (next => clear * - hR; omega)
  clear A1004073
  rcases hs1004076 with hs1004076 | hs1004076 | hs1004076 | hs1004076 | hs1004076 | hs1004076 | hs1004076 | hs1004076 | hs1004076 | hs1004076 | hs1004076 | hs1004076
  ·
    have l1004077 := L0 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    have l1004078 := L0 (0) (s 0 + q - 1) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g9 w1004075 l1004078; omega) with h1004079 | h1004079
    ·
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g9 w1004075 l1004078; omega) with h1004080 | h1004080
      ·
        rcases (show v 7 = 1 ∨ v 7 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g9 w1004075 l1004078; omega) with h1004081 | h1004081
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w1004075 l1004078; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004075 l1004078; omega
          have e2 : v 2 = 1 := by clear * - h1004079; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004075 l1004078; omega
          have e4 : v 4 = 1 := by clear * - h1004080; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004075 l1004078; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004075 l1004078; omega
          have e7 : v 7 = 1 := by clear * - h1004081; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004075 l1004078; omega
          have e9 : v 9 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g8 w1004075 l1004078 h1004079 h1004080 h1004081; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w1004075 l1004078; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004075 l1004078; omega
          have e2 : v 2 = 1 := by clear * - h1004079; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004075 l1004078; omega
          have e4 : v 4 = 1 := by clear * - h1004080; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004075 l1004078; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004075 l1004078; omega
          have e7 : v 7 = 2 := by clear * - h1004081; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004075 l1004078; omega
          have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g9 w1004075 l1004078 h1004081; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004075 l1004078; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004075 l1004078; omega
        have e2 : v 2 = 1 := by clear * - h1004079; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004075 l1004078; omega
        have e4 : v 4 = 2 := by clear * - h1004080; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004075 l1004078; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004075 l1004078; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g7 g9 w1004075 l1004078 h1004080; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004075 l1004078; omega
        have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g7 g9 w1004075 l1004078 h1004080; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1004075 l1004078; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004075 l1004078; omega
      have e2 : v 2 = 2 := by clear * - h1004079; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004075 l1004078; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004075 l1004078 h1004079; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004075 l1004078; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004075 l1004078; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004075 l1004078 h1004079; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004075 l1004078; omega
      have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004075 l1004078 h1004079; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
  ·
    have l1004082 := L1 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - m1 hs1004076; omega)
    have l1004083 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs1004076; omega)
    rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g9 w1004074 w1004075 l1004082 l1004083; omega) with h1004084 | h1004084
    ·
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g9 w1004074 w1004075 l1004082 l1004083; omega) with h1004085 | h1004085
      ·
        rcases (show v 7 = 1 ∨ v 7 = 2 from by clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g9 w1004074 w1004075 l1004082 l1004083; omega) with h1004086 | h1004086
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w1004075 l1004083; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004075 l1004083; omega
          have e2 : v 2 = 1 := by clear * - h1004084; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004075 l1004083; omega
          have e4 : v 4 = 1 := by clear * - h1004085; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004075 l1004083; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004075 l1004083; omega
          have e7 : v 7 = 1 := by clear * - h1004086; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004075 l1004083; omega
          have e9 : v 9 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g8 w1004074 w1004075 l1004082 l1004083 h1004084 h1004085 h1004086; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w1004075 l1004083; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004075 l1004083; omega
          have e2 : v 2 = 1 := by clear * - h1004084; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004075 l1004083; omega
          have e4 : v 4 = 1 := by clear * - h1004085; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004075 l1004083; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004075 l1004083; omega
          have e7 : v 7 = 2 := by clear * - h1004086; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004075 l1004083; omega
          have e9 : v 9 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g9 w1004074 w1004075 l1004082 l1004083 h1004086; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004075 l1004083; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004075 l1004083; omega
        have e2 : v 2 = 1 := by clear * - h1004084; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004075 l1004083; omega
        have e4 : v 4 = 2 := by clear * - h1004085; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004075 l1004083; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004075 l1004083; omega
        have e7 : v 7 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g7 g9 w1004074 w1004075 l1004082 l1004083 h1004085; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004075 l1004083; omega
        have e9 : v 9 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g7 g9 w1004074 w1004075 l1004082 l1004083 h1004085; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1004075 l1004083; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004075 l1004083; omega
      have e2 : v 2 = 2 := by clear * - h1004084; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004075 l1004083; omega
      have e4 : v 4 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004074 w1004075 l1004082 l1004083 h1004084; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004075 l1004083; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004075 l1004083; omega
      have e7 : v 7 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004074 w1004075 l1004082 l1004083 h1004084; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004075 l1004083; omega
      have e9 : v 9 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004074 w1004075 l1004082 l1004083 h1004084; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
  ·
    have l1004087 := L2 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    have l1004088 := L2 (0) (s 0 + q - 1) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004074 w1004075 l1004087 l1004088; omega) with h1004089 | h1004089
    ·
      rcases (show v 7 = 1 ∨ v 7 = 2 from by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004074 w1004075 l1004087 l1004088; omega) with h1004090 | h1004090
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 w1004075 l1004087 l1004088; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 w1004075 l1004087 l1004088; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 k1 p1 p2 g2 w1004074 w1004075 l1004087 l1004088; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 w1004075 l1004087 l1004088; omega
        have e4 : v 4 = 1 := by clear * - h1004089; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 w1004075 l1004087 l1004088; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 w1004075 l1004087 l1004088; omega
        have e7 : v 7 = 1 := by clear * - h1004090; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 w1004075 l1004087 l1004088; omega
        have e9 : v 9 = 2 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g6 g8 w1004074 w1004075 l1004087 l1004088 h1004089 h1004090; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 w1004075 l1004087 l1004088; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 w1004075 l1004087 l1004088; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 k1 p1 p2 g2 w1004074 w1004075 l1004087 l1004088; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 w1004075 l1004087 l1004088; omega
        have e4 : v 4 = 1 := by clear * - h1004089; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 w1004075 l1004087 l1004088; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 w1004075 l1004087 l1004088; omega
        have e7 : v 7 = 2 := by clear * - h1004090; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 w1004075 l1004087 l1004088; omega
        have e9 : v 9 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g9 w1004074 w1004075 l1004087 l1004088 h1004090; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 w1004075 l1004087 l1004088; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 w1004075 l1004087 l1004088; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 k1 p1 p2 g2 w1004074 w1004075 l1004087 l1004088; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 w1004075 l1004087 l1004088; omega
      have e4 : v 4 = 2 := by clear * - h1004089; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 w1004075 l1004087 l1004088; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 w1004075 l1004087 l1004088; omega
      have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g7 g9 w1004074 w1004075 l1004087 l1004088 h1004089; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 w1004075 l1004087 l1004088; omega
      have e9 : v 9 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g7 g9 w1004074 w1004075 l1004087 l1004088 h1004089; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
  ·
    have l1004091 := L3 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - m3 hs1004076; omega)
    have l1004092 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1004076; omega) (by clear * - hs1004076; omega)
    exact sub1004093 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1004076
  ·
    have l1004266 := L3 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    have l1004267 := L3 (0) (s 0 + q - 1) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 w1004075 l1004266 l1004267; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 w1004075 l1004266 l1004267; omega
    have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 k1 k3 p1 p2 p3 g1 g3 w1004074 w1004075 l1004266 l1004267; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 w1004075 l1004266 l1004267; omega
    have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j8 j9 k5 k6 k8 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004074 w1004075 l1004266 l1004267; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 w1004075 l1004266 l1004267; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 w1004075 l1004266 l1004267; omega
    have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 j8 j9 k5 k6 k8 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004074 w1004075 l1004266 l1004267; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 w1004075 l1004266 l1004267; omega
    have e9 : v 9 = 1 := by clear * - j0 j4 j5 j6 j7 j8 j9 k5 k6 k8 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004074 w1004075 l1004266 l1004267; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
  ·
    have l1004268 := L4 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    have l1004269 := L4 (0) (s 0 + q - 1) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    rcases (show v 7 = 1 ∨ v 7 = 2 from by clear * - j0 j5 j6 j7 j8 j9 k5 k6 k8 p5 p6 p7 p8 p9 p0 g7 g9 w1004074 w1004075 l1004268 l1004269; omega) with h1004270 | h1004270
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 w1004075 l1004268 l1004269; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 w1004075 l1004268 l1004269; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w1004074 w1004075 l1004268 l1004269; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 w1004075 l1004268 l1004269; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w1004074 w1004075 l1004268 l1004269; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 w1004075 l1004268 l1004269; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 w1004075 l1004268 l1004269; omega
      have e7 : v 7 = 1 := by clear * - h1004270; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 w1004075 l1004268 l1004269; omega
      have e9 : v 9 = 2 := by clear * - j0 j5 j6 j7 j8 j9 k5 k6 k8 p5 p6 p7 p8 p9 p0 g5 g6 g8 w1004074 w1004075 l1004268 l1004269 h1004270; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 w1004075 l1004268 l1004269; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 w1004075 l1004268 l1004269; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w1004074 w1004075 l1004268 l1004269; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 w1004075 l1004268 l1004269; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w1004074 w1004075 l1004268 l1004269; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 w1004075 l1004268 l1004269; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 w1004075 l1004268 l1004269; omega
      have e7 : v 7 = 2 := by clear * - h1004270; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 w1004075 l1004268 l1004269; omega
      have e9 : v 9 = 1 := by clear * - j0 j5 j6 j7 j8 j9 k5 k6 k8 p5 p6 p7 p8 p9 p0 g9 w1004074 w1004075 l1004268 l1004269 h1004270; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
  ·
    have l1004271 := L5 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - m5 hs1004076; omega)
    have l1004272 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1004076; omega) (by clear * - hs1004076; omega)
    have A1004273 := loc2u (s 0 - q)
    have w1004274 := Wc (s 0 - q) (s 0) (by ring)
    have w1004275 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1004276 : ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) ∨ ((s 7 - 1 * K) < s 0 - q ∧ s 0 - q < (s 8 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 9 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004273 (by clear * - hq1 hs1004076; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1004074 l1004271 w1004275 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1004074 l1004271 w1004275 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1004275 hR; omega); (next => clear * - j9 p9 p0 g9 w1004275 hR; omega); (next => clear * - hR; omega)
    clear A1004273
    rcases hs1004276 with hs1004276 | hs1004276 | hs1004276 | hs1004276 | hs1004276
    ·
      have l1004277 := L5 (-1) (s 0 - q) (by clear * - hs1004276; omega) (by clear * - hs1004276; omega)
      have l1004278 := L5 (-1) (s 0 - q - 1) (by clear * - hs1004276; omega) (by clear * - hs1004276; omega)
      rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w1004074 w1004075 l1004271 l1004272 w1004275 l1004278; omega) with h1004279 | h1004279
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 l1004271 w1004275 l1004278; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 l1004271 w1004275 l1004278; omega
        have e2 : v 2 = 1 := by clear * - h1004279; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 l1004271 w1004275 l1004278; omega
        have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 k5 p1 p2 p3 p4 p5 g1 g3 g5 w1004074 l1004271 w1004275 l1004278 h1004279; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 l1004271 w1004275 l1004278; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 l1004271 w1004275 l1004278; omega
        have e7 : v 7 = 1 := by clear * - j0 j6 j7 j8 j9 k6 k8 p6 p7 p8 p9 p0 g7 g9 w1004074 l1004271 w1004275 l1004278; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 l1004271 w1004275 l1004278; omega
        have e9 : v 9 = 1 := by clear * - j0 j6 j7 j8 j9 k6 k8 p6 p7 p8 p9 p0 g7 g9 w1004074 l1004271 w1004275 l1004278; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 l1004271 w1004275 l1004278; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 l1004271 w1004275 l1004278; omega
        have e2 : v 2 = 2 := by clear * - h1004279; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 l1004271 w1004275 l1004278; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g4 w1004074 w1004075 l1004271 l1004272 w1004275 l1004278 h1004279; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 l1004271 w1004275 l1004278; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 l1004271 w1004275 l1004278; omega
        have e7 : v 7 = 1 := by clear * - j0 j6 j7 j8 j9 k6 k8 p6 p7 p8 p9 p0 g7 g9 w1004074 l1004271 w1004275 l1004278; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 l1004271 w1004275 l1004278; omega
        have e9 : v 9 = 1 := by clear * - j0 j6 j7 j8 j9 k6 k8 p6 p7 p8 p9 p0 g7 g9 w1004074 l1004271 w1004275 l1004278; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
    ·
      have l1004280 := L6 (-1) (s 0 - q) (by clear * - hs1004276; omega) (by clear * - m6 hs1004276; omega)
      have l1004281 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1004276; omega) (by clear * - hs1004276; omega)
      rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w1004074 w1004075 l1004271 l1004272 w1004275 l1004281; omega) with h1004282 | h1004282
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 l1004271 w1004275 l1004281; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 l1004271 w1004275 l1004281; omega
        have e2 : v 2 = 1 := by clear * - h1004282; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 l1004271 w1004275 l1004281; omega
        have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 k5 p1 p2 p3 p4 p5 g1 g3 g5 w1004074 l1004271 w1004275 l1004281 h1004282; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 l1004271 w1004275 l1004281; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 l1004271 w1004275 l1004281; omega
        have e7 : v 7 = 1 := by clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1004074 l1004271 w1004274 w1004275 l1004280 l1004281; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 l1004271 w1004275 l1004281; omega
        have e9 : v 9 = 1 := by clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1004074 l1004271 w1004274 w1004275 l1004280 l1004281; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 l1004271 w1004275 l1004281; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 l1004271 w1004275 l1004281; omega
        have e2 : v 2 = 2 := by clear * - h1004282; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 l1004271 w1004275 l1004281; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g4 w1004074 w1004075 l1004271 l1004272 w1004275 l1004281 h1004282; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 l1004271 w1004275 l1004281; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 l1004271 w1004275 l1004281; omega
        have e7 : v 7 = 1 := by clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1004074 l1004271 w1004274 w1004275 l1004280 l1004281; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 l1004271 w1004275 l1004281; omega
        have e9 : v 9 = 1 := by clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1004074 l1004271 w1004274 w1004275 l1004280 l1004281; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
    ·
      have l1004283 := L7 (-1) (s 0 - q) (by clear * - hs1004276; omega) (by clear * - hs1004276; omega)
      have l1004284 := L7 (-1) (s 0 - q - 1) (by clear * - hs1004276; omega) (by clear * - hs1004276; omega)
      rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w1004075 l1004272 w1004274 w1004275 l1004283 l1004284; omega) with h1004285 | h1004285
      ·
        rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w1004075 l1004272 w1004274 w1004275 l1004283 l1004284; omega) with h1004286 | h1004286
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w1004274 w1004275 l1004283 l1004284; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004274 w1004275 l1004283 l1004284; omega
          have e2 : v 2 = 1 := by clear * - h1004285; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004274 w1004275 l1004283 l1004284; omega
          have e4 : v 4 = 1 := by clear * - h1004286; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004274 w1004275 l1004283 l1004284; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004274 w1004275 l1004283 l1004284; omega
          have e7 : v 7 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 w1004074 l1004271 w1004274 w1004275 l1004283 l1004284 h1004285 h1004286; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004274 w1004275 l1004283 l1004284; omega
          have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j8 j9 k8 p1 p2 p3 p4 p8 p9 p0 g1 g3 g9 w1004075 l1004272 w1004275 l1004284 h1004285 h1004286; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w1004274 w1004275 l1004283 l1004284; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004274 w1004275 l1004283 l1004284; omega
          have e2 : v 2 = 1 := by clear * - h1004285; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004274 w1004275 l1004283 l1004284; omega
          have e4 : v 4 = 2 := by clear * - h1004286; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004274 w1004275 l1004283 l1004284; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004274 w1004275 l1004283 l1004284; omega
          have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g2 g7 w1004274 w1004275 l1004283 l1004284 h1004286; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004274 w1004275 l1004283 l1004284; omega
          have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1004274 w1004275 l1004283 l1004284; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004274 w1004275 l1004283 l1004284; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004274 w1004275 l1004283 l1004284; omega
        have e2 : v 2 = 2 := by clear * - h1004285; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004274 w1004275 l1004283 l1004284; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g4 w1004075 l1004272 w1004274 w1004275 l1004283 l1004284 h1004285; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004274 w1004275 l1004283 l1004284; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004274 w1004275 l1004283 l1004284; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g4 g7 w1004274 w1004275 l1004283 l1004284 h1004285; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004274 w1004275 l1004283 l1004284; omega
        have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1004274 w1004275 l1004283 l1004284; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
    ·
      have l1004287 := L8 (-1) (s 0 - q) (by clear * - hs1004276; omega) (by clear * - m8 hs1004276; omega)
      have l1004288 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1004276; omega) (by clear * - hs1004276; omega)
      have A1004289 := loc2t (s 5 + q)
      have w1004290 := Wc (s 5) (s 5 + q) (by ring)
      have w1004291 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1004292 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004289 (by clear * - hA m0 m1 m2 m3 m4 hs1004076 hs1004276; omega) (by clear * - m5 m6 m7 hs1004276; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 j9 p9 g5 g9 w1004290 w1004291 hR; omega); (next => clear * - hR; omega)
      clear A1004289
      rcases hs1004292 with hs1004292 | hs1004292
      ·
        have l1004293 := L8 (0) (s 5 + q) (by clear * - hs1004292; omega) (by clear * - hs1004292; omega)
        have l1004294 := L8 (0) (s 5 + q - 1) (by clear * - hs1004292; omega) (by clear * - hs1004292; omega)
        have A1004295 := loc2t (s 6 + q)
        have w1004296 := Wc (s 6) (s 6 + q) (by ring)
        have w1004297 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004295 (by clear * - m5 hs1004292; omega) (by clear * - m6 m7 hs1004276; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p6 g5 g6 w1004291 l1004294 w1004296 hR; omega); (next => clear * - j0 j6 p6 p0 g0 g6 w1004074 l1004271 w1004296 hR; omega); (next => clear * - j0 j6 p6 p0 g0 g6 w1004074 l1004271 w1004296 hR; omega))
      ·
        have l1004298 := L9 (0) (s 5 + q) (by clear * - hs1004292; omega) (by clear * - hs1004292; omega)
        have l1004299 := L9 (0) (s 5 + q - 1) (by clear * - hs1004292; omega) (by clear * - hs1004292; omega)
        rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 p0 g2 g4 w1004074 w1004075 l1004271 l1004272 w1004290 l1004298; omega) with h1004300 | h1004300
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004074 l1004271 w1004290 l1004298; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004074 l1004271 w1004290 l1004298; omega
          have e2 : v 2 = 1 := by clear * - h1004300; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004074 l1004271 w1004290 l1004298; omega
          have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 k5 p1 p2 p3 p4 p5 p0 g1 g3 g5 w1004074 l1004271 w1004290 l1004298 h1004300; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004074 l1004271 w1004290 l1004298; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004074 l1004271 w1004290 l1004298; omega
          have e7 : v 7 = 1 := by clear * - j0 j6 j7 j8 j9 k6 k8 p6 p7 p8 p9 p0 g7 g9 w1004074 l1004271 w1004290 l1004298; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004074 l1004271 w1004290 l1004298; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1004074 l1004271 w1004274 l1004287 w1004290 l1004298; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004074 l1004271 w1004290 l1004298; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004074 l1004271 w1004290 l1004298; omega
          have e2 : v 2 = 2 := by clear * - h1004300; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004074 l1004271 w1004290 l1004298; omega
          have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 p0 g4 w1004074 w1004075 l1004271 l1004272 w1004290 l1004298 h1004300; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004074 l1004271 w1004290 l1004298; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004074 l1004271 w1004290 l1004298; omega
          have e7 : v 7 = 1 := by clear * - j0 j6 j7 j8 j9 k6 k8 p6 p7 p8 p9 p0 g7 g9 w1004074 l1004271 w1004290 l1004298; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004074 l1004271 w1004290 l1004298; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1004074 l1004271 w1004274 l1004287 w1004290 l1004298; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
    ·
      have l1004301 := L9 (-1) (s 0 - q) (by clear * - hs1004276; omega) (by clear * - hs1004276; omega)
      have l1004302 := L9 (-1) (s 0 - q - 1) (by clear * - hs1004276; omega) (by clear * - hs1004276; omega)
      rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 p0 g2 g4 w1004075 l1004272 w1004274 l1004301; omega) with h1004303 | h1004303
      ·
        rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 p0 g2 g4 w1004075 l1004272 w1004274 l1004301; omega) with h1004304 | h1004304
        ·
          rcases (show v 7 = 1 ∨ v 7 = 2 from by clear * - j0 j1 j2 j3 j4 j6 j7 j8 j9 k6 k8 p1 p2 p3 p4 p6 p7 p8 p9 p0 g1 g3 g7 g9 w1004074 w1004075 l1004271 l1004272 h1004303 h1004304; omega) with h1004305 | h1004305
          ·
            have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004274 l1004301; omega
            have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004274 l1004301; omega
            have e2 : v 2 = 1 := by clear * - h1004303; omega
            have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004274 l1004301; omega
            have e4 : v 4 = 1 := by clear * - h1004304; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004274 l1004301; omega
            have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004274 l1004301; omega
            have e7 : v 7 = 1 := by clear * - h1004305; omega
            have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004274 l1004301; omega
            have e9 : v 9 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g8 w1004074 w1004075 l1004271 l1004272 h1004303 h1004304 h1004305; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
          ·
            have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004274 l1004301; omega
            have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004274 l1004301; omega
            have e2 : v 2 = 1 := by clear * - h1004303; omega
            have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004274 l1004301; omega
            have e4 : v 4 = 1 := by clear * - h1004304; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004274 l1004301; omega
            have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004274 l1004301; omega
            have e7 : v 7 = 2 := by clear * - h1004305; omega
            have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004274 l1004301; omega
            have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j6 j7 j8 j9 k6 k8 p1 p2 p3 p4 p6 p7 p8 p9 p0 g1 g3 g9 w1004074 w1004075 l1004271 l1004272 h1004303 h1004304 h1004305; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004274 l1004301; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004274 l1004301; omega
          have e2 : v 2 = 1 := by clear * - h1004303; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004274 l1004301; omega
          have e4 : v 4 = 2 := by clear * - h1004304; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004274 l1004301; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004274 l1004301; omega
          have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g7 g9 w1004274 l1004301 h1004304; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004274 l1004301; omega
          have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g7 g9 w1004274 l1004301 h1004304; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004274 l1004301; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004274 l1004301; omega
        have e2 : v 2 = 2 := by clear * - h1004303; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004274 l1004301; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 p0 g4 w1004075 l1004272 w1004274 l1004301 h1004303; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004274 l1004301; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004274 l1004301; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004274 l1004301 h1004303; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004274 l1004301; omega
        have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004274 l1004301 h1004303; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
  ·
    have l1004306 := L5 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    have l1004307 := L5 (0) (s 0 + q - 1) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 j5 k1 k3 k5 p1 p2 p3 p4 p5 g2 g4 w1004074 w1004075 l1004306 l1004307; omega) with h1004308 | h1004308
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 w1004075 l1004306 l1004307; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 w1004075 l1004306 l1004307; omega
      have e2 : v 2 = 1 := by clear * - h1004308; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 w1004075 l1004306 l1004307; omega
      have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 k5 p1 p2 p3 p4 p5 g1 g3 g5 w1004074 w1004075 l1004306 l1004307 h1004308; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 w1004075 l1004306 l1004307; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 w1004075 l1004306 l1004307; omega
      have e7 : v 7 = 1 := by clear * - j0 j6 j7 j8 j9 k6 k8 p6 p7 p8 p9 p0 g7 g9 w1004074 w1004075 l1004306 l1004307; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 w1004075 l1004306 l1004307; omega
      have e9 : v 9 = 1 := by clear * - j0 j6 j7 j8 j9 k6 k8 p6 p7 p8 p9 p0 g7 g9 w1004074 w1004075 l1004306 l1004307; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 w1004075 l1004306 l1004307; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 w1004075 l1004306 l1004307; omega
      have e2 : v 2 = 2 := by clear * - h1004308; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 w1004075 l1004306 l1004307; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 k5 p1 p2 p3 p4 p5 g4 w1004074 w1004075 l1004306 l1004307 h1004308; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 w1004075 l1004306 l1004307; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 w1004075 l1004306 l1004307; omega
      have e7 : v 7 = 1 := by clear * - j0 j6 j7 j8 j9 k6 k8 p6 p7 p8 p9 p0 g7 g9 w1004074 w1004075 l1004306 l1004307; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 w1004075 l1004306 l1004307; omega
      have e9 : v 9 = 1 := by clear * - j0 j6 j7 j8 j9 k6 k8 p6 p7 p8 p9 p0 g7 g9 w1004074 w1004075 l1004306 l1004307; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
  ·
    have l1004309 := L6 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - m6 hs1004076; omega)
    have l1004310 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1004076; omega) (by clear * - hs1004076; omega)
    have A1004311 := loc2u (s 0 - q)
    have w1004312 := Wc (s 0 - q) (s 0) (by ring)
    have w1004313 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1004314 : ((s 7 - 1 * K) < s 0 - q ∧ s 0 - q < (s 8 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 9 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by have hR := rU_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004311 (by clear * - hq1 hs1004076; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1004074 l1004309 w1004313 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1004312 w1004313 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1004313 hR; omega); (next => clear * - j9 p9 p0 g9 w1004313 hR; omega); (next => clear * - hR; omega)
    clear A1004311
    rcases hs1004314 with hs1004314 | hs1004314 | hs1004314
    ·
      have l1004315 := L7 (-1) (s 0 - q) (by clear * - hs1004314; omega) (by clear * - hs1004314; omega)
      have l1004316 := L7 (-1) (s 0 - q - 1) (by clear * - hs1004314; omega) (by clear * - hs1004314; omega)
      rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g2 g4 g7 w1004312 w1004313 l1004315 l1004316; omega) with h1004317 | h1004317
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004312 w1004313 l1004315 l1004316; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004312 w1004313 l1004315 l1004316; omega
        have e2 : v 2 = 1 := by clear * - h1004317; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004312 w1004313 l1004315 l1004316; omega
        have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 g7 w1004074 l1004309 w1004312 w1004313 l1004315 l1004316 h1004317; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004312 w1004313 l1004315 l1004316; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004312 w1004313 l1004315 l1004316; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1004074 l1004309 w1004312 l1004315; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004312 w1004313 l1004315 l1004316; omega
        have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1004312 w1004313 l1004315 l1004316; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004312 w1004313 l1004315 l1004316; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004312 w1004313 l1004315 l1004316; omega
        have e2 : v 2 = 2 := by clear * - h1004317; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004312 w1004313 l1004315 l1004316; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g4 g7 w1004312 w1004313 l1004315 l1004316 h1004317; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004312 w1004313 l1004315 l1004316; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004312 w1004313 l1004315 l1004316; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1004074 l1004309 w1004312 l1004315; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004312 w1004313 l1004315 l1004316; omega
        have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1004312 w1004313 l1004315 l1004316; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
    ·
      have l1004318 := L8 (-1) (s 0 - q) (by clear * - hs1004314; omega) (by clear * - m8 hs1004314; omega)
      have l1004319 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1004314; omega) (by clear * - hs1004314; omega)
      have A1004320 := loc2t (s 6 + q)
      have w1004321 := Wc (s 6) (s 6 + q) (by ring)
      have w1004322 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1004323 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004320 (by clear * - hA m0 m1 m2 m3 m4 m5 hs1004076 hs1004314; omega) (by clear * - m6 m7 hs1004314; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 j9 p9 g6 g9 w1004321 w1004322 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1004074 l1004309 w1004321 hR; omega)
      clear A1004320
      have l1004324 := L8 (0) (s 6 + q) (by clear * - hs1004323; omega) (by clear * - hs1004323; omega)
      have l1004325 := L8 (0) (s 6 + q - 1) (by clear * - hs1004323; omega) (by clear * - hs1004323; omega)
      have A1004326 := loc2t (s 1 + q)
      have w1004327 := Wc (s 1) (s 1 + q) (by ring)
      have w1004328 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1004329 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ s 1 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004326 (by clear * - m0 hs1004076; omega) (by clear * - m1 m2 m3 m4 m5 hs1004323; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1004313 l1004319 w1004327 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1004313 l1004319 w1004327 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1004326
      rcases hs1004329 with hs1004329 | hs1004329 | hs1004329
      ·
        have l1004330 := L6 (0) (s 1 + q) (by clear * - hs1004329; omega) (by clear * - hs1004329; omega)
        have l1004331 := L6 (0) (s 1 + q - 1) (by clear * - hs1004329; omega) (by clear * - hs1004329; omega)
        rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p6 g1 g2 g4 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330; omega) with h1004332 | h1004332
        ·
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p6 g0 g1 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 g1 w1004074 l1004309 w1004327 l1004330; omega
          have e2 : v 2 = 1 := by clear * - h1004332; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p6 g1 g3 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330; omega
          have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330 h1004332; omega
          have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p6 g1 g5 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p6 g1 g6 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330; omega
          have e7 : v 7 = 1 := by clear * - j0 j1 j7 j8 k8 p1 p6 p7 p8 g1 g7 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p6 g1 g8 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330; omega
          have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1004075 l1004310 w1004322 l1004325; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
        ·
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p6 g0 g1 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 g1 w1004074 l1004309 w1004327 l1004330; omega
          have e2 : v 2 = 2 := by clear * - h1004332; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p6 g1 g3 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330; omega
          have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330 h1004332; omega
          have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p6 g1 g5 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p6 g1 g6 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330; omega
          have e7 : v 7 = 1 := by clear * - j0 j1 j7 j8 k8 p1 p6 p7 p8 g1 g7 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p6 g1 g8 w1004075 l1004310 w1004321 w1004322 l1004324 l1004325 w1004327 l1004330; omega
          have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1004075 l1004310 w1004322 l1004325; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
      ·
        have l1004333 := L8 (0) (s 1 + q) (by clear * - hs1004329; omega) (by clear * - m1 m2 m3 m4 m5 hs1004323; omega)
        have l1004334 := L7 (0) (s 1 + q - 1) (by clear * - m7 hs1004329; omega) (by clear * - hs1004329; omega)
        rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p6 g1 g2 g4 w1004075 l1004310 w1004322 l1004325 w1004327 l1004333; omega) with h1004335 | h1004335
        ·
          have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1004313 l1004319 w1004328 l1004334; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 p1 g1 w1004313 l1004319 w1004328 l1004334; omega
          have e2 : v 2 = 1 := by clear * - h1004335; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w1004313 l1004319 w1004328 l1004334; omega
          have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1004075 l1004310 w1004322 l1004325 w1004327 l1004333 h1004335; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w1004313 l1004319 w1004328 l1004334; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w1004313 l1004319 w1004328 l1004334; omega
          have e7 : v 7 = 1 := by clear * - j7 p1 p7 g7 w1004074 l1004309 w1004328 l1004334; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1004313 l1004319 w1004328 l1004334; omega
          have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1004075 l1004310 w1004322 l1004325; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
        ·
          have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1004313 l1004319 w1004328 l1004334; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 p1 g1 w1004313 l1004319 w1004328 l1004334; omega
          have e2 : v 2 = 2 := by clear * - h1004335; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w1004313 l1004319 w1004328 l1004334; omega
          have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 w1004075 l1004310 w1004322 l1004325 w1004327 l1004333 h1004335; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w1004313 l1004319 w1004328 l1004334; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w1004313 l1004319 w1004328 l1004334; omega
          have e7 : v 7 = 1 := by clear * - j7 p1 p7 g7 w1004074 l1004309 w1004328 l1004334; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1004313 l1004319 w1004328 l1004334; omega
          have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1004075 l1004310 w1004322 l1004325; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
      ·
        have l1004336 := L8 (0) (s 1 + q) (by clear * - hs1004329; omega) (by clear * - hs1004329; omega)
        have l1004337 := L8 (0) (s 1 + q - 1) (by clear * - hs1004329; omega) (by clear * - hs1004329; omega)
        rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p6 g1 g2 g4 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336; omega) with h1004338 | h1004338
        ·
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p6 g0 g1 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p6 g1 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e2 : v 2 = 1 := by clear * - h1004338; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p6 g1 g3 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336 h1004338; omega
          have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p6 g1 g5 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p6 g1 g6 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e7 : v 7 = 1 := by clear * - j0 j1 j7 j8 k8 p1 p6 p7 p8 g1 g7 w1004074 w1004075 l1004309 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p6 g1 g8 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1004075 l1004310 w1004322 l1004325; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
        ·
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p6 g0 g1 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p6 g1 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e2 : v 2 = 2 := by clear * - h1004338; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p6 g1 g3 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336 h1004338; omega
          have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p6 g1 g5 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p6 g1 g6 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e7 : v 7 = 1 := by clear * - j0 j1 j7 j8 k8 p1 p6 p7 p8 g1 g7 w1004074 w1004075 l1004309 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p6 g1 g8 w1004075 l1004310 w1004322 l1004325 w1004327 l1004336; omega
          have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1004075 l1004310 w1004322 l1004325; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
    ·
      have l1004339 := L9 (-1) (s 0 - q) (by clear * - hs1004314; omega) (by clear * - hs1004314; omega)
      have l1004340 := L9 (-1) (s 0 - q - 1) (by clear * - hs1004314; omega) (by clear * - hs1004314; omega)
      rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g9 w1004312 l1004339; omega) with h1004341 | h1004341
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004312 l1004339; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004312 l1004339; omega
        have e2 : v 2 = 1 := by clear * - h1004341; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004312 l1004339; omega
        have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g7 g9 w1004074 l1004309 w1004312 l1004339 h1004341; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004312 l1004339; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004312 l1004339; omega
        have e7 : v 7 = 1 := by clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1004074 l1004309 w1004312 l1004339; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004312 l1004339; omega
        have e9 : v 9 = 1 := by clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1004074 l1004309 w1004312 l1004339; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004312 l1004339; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004312 l1004339; omega
        have e2 : v 2 = 2 := by clear * - h1004341; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004312 l1004339; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004312 l1004339 h1004341; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004312 l1004339; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004312 l1004339; omega
        have e7 : v 7 = 1 := by clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1004074 l1004309 w1004312 l1004339; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004312 l1004339; omega
        have e9 : v 9 = 1 := by clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1004074 l1004309 w1004312 l1004339; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
  ·
    have l1004342 := L7 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    have l1004343 := L7 (0) (s 0 + q - 1) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g2 g4 g7 w1004074 w1004075 l1004342 l1004343; omega) with h1004344 | h1004344
    ·
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g2 g4 g7 w1004074 w1004075 l1004342 l1004343; omega) with h1004345 | h1004345
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 w1004075 l1004342 l1004343; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 w1004075 l1004342 l1004343; omega
        have e2 : v 2 = 1 := by clear * - h1004344; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 w1004075 l1004342 l1004343; omega
        have e4 : v 4 = 1 := by clear * - h1004345; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 w1004075 l1004342 l1004343; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 w1004075 l1004342 l1004343; omega
        have e7 : v 7 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g6 w1004074 w1004075 l1004342 l1004343 h1004344 h1004345; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 w1004075 l1004342 l1004343; omega
        have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1004074 w1004075 l1004342 l1004343; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 w1004075 l1004342 l1004343; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 w1004075 l1004342 l1004343; omega
        have e2 : v 2 = 1 := by clear * - h1004344; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 w1004075 l1004342 l1004343; omega
        have e4 : v 4 = 2 := by clear * - h1004345; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 w1004075 l1004342 l1004343; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 w1004075 l1004342 l1004343; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g2 g7 w1004074 w1004075 l1004342 l1004343 h1004345; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 w1004075 l1004342 l1004343; omega
        have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1004074 w1004075 l1004342 l1004343; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1004074 w1004075 l1004342 l1004343; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004074 w1004075 l1004342 l1004343; omega
      have e2 : v 2 = 2 := by clear * - h1004344; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004074 w1004075 l1004342 l1004343; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g4 g7 w1004074 w1004075 l1004342 l1004343 h1004344; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004074 w1004075 l1004342 l1004343; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1004074 w1004075 l1004342 l1004343; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g4 g7 w1004074 w1004075 l1004342 l1004343 h1004344; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004074 w1004075 l1004342 l1004343; omega
      have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1004074 w1004075 l1004342 l1004343; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
  ·
    have l1004346 := L8 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - m8 hs1004076; omega)
    have l1004347 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1004076; omega) (by clear * - hs1004076; omega)
    have A1004348 := loc2t (s 1 + q)
    have w1004349 := Wc (s 1) (s 1 + q) (by ring)
    have w1004350 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1004351 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004348 (by clear * - m0 hs1004076; omega) (by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 hs1004076; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004349 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004349 hR; omega)
    clear A1004348
    have l1004352 := L8 (0) (s 1 + q) (by clear * - hs1004351; omega) (by clear * - hs1004351; omega)
    have l1004353 := L8 (0) (s 1 + q - 1) (by clear * - hs1004351; omega) (by clear * - hs1004351; omega)
    have A1004354 := loc2t (s 6 + q)
    have w1004355 := Wc (s 6) (s 6 + q) (by ring)
    have w1004356 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1004357 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004354 (by clear * - m1 m2 m3 m4 m5 hs1004351; omega) (by clear * - hq1 m6 m7 hs1004076; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j6 p1 p0 g0 g1 g6 w1004349 l1004352 w1004355 w1004356 hR; omega); (next => clear * - j0 j1 j7 j8 k8 p1 p7 p8 p0 g1 g7 w1004349 l1004352 w1004355 hR; omega)
    clear A1004354
    have l1004358 := L8 (0) (s 6 + q) (by clear * - hs1004357; omega) (by clear * - hs1004357; omega)
    have l1004359 := L8 (0) (s 6 + q - 1) (by clear * - hs1004357; omega) (by clear * - hs1004357; omega)
    have A1004360 := loc2t (s 2 + q)
    have w1004361 := Wc (s 2) (s 2 + q) (by ring)
    have w1004362 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1004363 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs1004351 hs1004357; omega
    clear A1004360
    have l1004364 := L8 (0) (s 2 + q) (by clear * - hs1004363; omega) (by clear * - hs1004363; omega)
    have l1004365 := L8 (0) (s 2 + q - 1) (by clear * - hs1004363; omega) (by clear * - hs1004363; omega)
    have A1004366 := loc2t (s 3 + q)
    have w1004367 := Wc (s 3) (s 3 + q) (by ring)
    have w1004368 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1004369 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs1004351 hs1004357; omega
    clear A1004366
    have l1004370 := L8 (0) (s 3 + q) (by clear * - hs1004369; omega) (by clear * - hs1004369; omega)
    have l1004371 := L8 (0) (s 3 + q - 1) (by clear * - hs1004369; omega) (by clear * - hs1004369; omega)
    have A1004372 := loc2t (s 4 + q)
    have w1004373 := Wc (s 4) (s 4 + q) (by ring)
    have w1004374 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004372 (by clear * - m1 m2 m3 hs1004351; omega) (by clear * - m4 m5 hs1004357; omega); clear * - j5 j6 p5 p6 g5 g6 w1004355 l1004358 w1004373 hR; omega)
  ·
    have l1004375 := L9 (0) (s 0 + q) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    have l1004376 := L9 (0) (s 0 + q - 1) (by clear * - hs1004076; omega) (by clear * - hs1004076; omega)
    rcases (show v 2 = 1 ∨ v 2 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g9 w1004074 l1004375; omega) with h1004377 | h1004377
    ·
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g9 w1004074 l1004375; omega) with h1004378 | h1004378
      ·
        rcases (show v 7 = 1 ∨ v 7 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g9 w1004074 l1004375; omega) with h1004379 | h1004379
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004074 l1004375; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004074 l1004375; omega
          have e2 : v 2 = 1 := by clear * - h1004377; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004074 l1004375; omega
          have e4 : v 4 = 1 := by clear * - h1004378; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004074 l1004375; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004074 l1004375; omega
          have e7 : v 7 = 1 := by clear * - h1004379; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004074 l1004375; omega
          have e9 : v 9 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g6 g8 w1004074 l1004375 h1004377 h1004378 h1004379; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T28
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004074 l1004375; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004074 l1004375; omega
          have e2 : v 2 = 1 := by clear * - h1004377; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004074 l1004375; omega
          have e4 : v 4 = 1 := by clear * - h1004378; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004074 l1004375; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004074 l1004375; omega
          have e7 : v 7 = 2 := by clear * - h1004379; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004074 l1004375; omega
          have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g9 w1004074 l1004375 h1004379; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T29
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004074 l1004375; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004074 l1004375; omega
        have e2 : v 2 = 1 := by clear * - h1004377; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004074 l1004375; omega
        have e4 : v 4 = 2 := by clear * - h1004378; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004074 l1004375; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004074 l1004375; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g7 g9 w1004074 l1004375 h1004378; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004074 l1004375; omega
        have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g7 g9 w1004074 l1004375 h1004378; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T32
    ·
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004074 l1004375; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004074 l1004375; omega
      have e2 : v 2 = 2 := by clear * - h1004377; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004074 l1004375; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004074 l1004375 h1004377; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004074 l1004375; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1004074 l1004375; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004074 l1004375 h1004377; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004074 l1004375; omega
      have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g9 w1004074 l1004375 h1004377; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T40
theorem sub2001882 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2001749 : ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)))
    (hs2001858 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)))
    (hs2001865 : s 1 + q = (s 6 + 0 * K))
    (hs2001872 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)))
    (hs2001879 : s 6 - q = (s 1 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2001747 := Wc (s 8) (s 8 + q) (by ring)
  have w2001748 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l2001852 := L4 (1) (s 8 + q) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
  have l2001853 := L4 (1) (s 8 + q - 1) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
  have w2001856 := Wc (s 8 - q) (s 8) (by ring)
  have w2001857 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l2001859 := L4 (0) (s 8 - q) (by clear * - hs2001858; omega) (by clear * - hs2001858; omega)
  have l2001860 := L4 (0) (s 8 - q - 1) (by clear * - hs2001858; omega) (by clear * - hs2001858; omega)
  have w2001863 := Wc (s 1) (s 1 + q) (by ring)
  have w2001864 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2001866 := L6 (0) (s 1 + q) (by clear * - hs2001865; omega) (by clear * - m6 hs2001865; omega)
  have l2001867 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2001865; omega) (by clear * - hs2001865; omega)
  have w2001870 := Wc (s 1 - q) (s 1) (by ring)
  have w2001871 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l2001873 := L6 (-1) (s 1 - q) (by clear * - hs2001872; omega) (by clear * - hs2001872; omega)
  have l2001874 := L6 (-1) (s 1 - q - 1) (by clear * - hs2001872; omega) (by clear * - hs2001872; omega)
  have w2001877 := Wc (s 6 - q) (s 6) (by ring)
  have w2001878 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l2001880 := L1 (0) (s 6 - q) (by clear * - hs2001865; omega) (by clear * - m1 hs2001865; omega)
  have l2001881 := L0 (0) (s 6 - q - 1) (by clear * - m0 hs2001865; omega) (by clear * - hs2001865; omega)
  have A2001883 := loc2t (s 0 + q)
  have w2001884 := Wc (s 0) (s 0 + q) (by ring)
  have w2001885 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2001886 : s 0 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001883 (by clear * - m8 m9 hlast hs2001749; omega) (by clear * - m0 hs2001865; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p1 p5 p6 g5 g6 w2001871 l2001874 w2001884 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A2001883
  rcases hs2001886 with hs2001886 | hs2001886
  ·
    have l2001887 := L5 (0) (s 0 + q) (by clear * - hs2001886; omega) (by clear * - m0 hs2001865; omega)
    have l2001888 := L4 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs2001749; omega) (by clear * - hs2001886; omega)
    have A2001889 := loc2t (s 9 + q)
    have w2001890 := Wc (s 9) (s 9 + q) (by ring)
    have w2001891 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs2001892 : ((s 4 + 1 * K) < s 9 + q ∧ s 9 + q < (s 5 + 1 * K)) := by clear * - m8 m9 hlast hs2001749 hs2001886; omega
    clear A2001889
    have l2001893 := L4 (1) (s 9 + q) (by clear * - hs2001892; omega) (by clear * - hs2001892; omega)
    have l2001894 := L4 (1) (s 9 + q - 1) (by clear * - hs2001892; omega) (by clear * - hs2001892; omega)
    have A2001895 := loc2u (s 5 - q)
    have w2001896 := Wc (s 5 - q) (s 5) (by ring)
    have w2001897 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2001898 : s 5 - q = (s 0 + 0 * K) := by clear * - hs2001886; omega
    clear A2001895
    have l2001899 := L0 (0) (s 5 - q) (by clear * - hs2001886; omega) (by clear * - m5 hs2001865; omega)
    have l2001900 := L9 (-1) (s 5 - q - 1) (by clear * - hs2001892; omega) (by clear * - hs2001886; omega)
    have A2001901 := loc2t (s 2 + q)
    have w2001902 := Wc (s 2) (s 2 + q) (by ring)
    have w2001903 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2001904 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001901 (by clear * - m1 hs2001865; omega) (by clear * - hq1 m2 m3 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 j6 p2 p5 p6 p8 g1 g5 g6 w2001748 l2001853 w2001871 l2001874 w2001903 hR; omega)
    clear A2001901
    rcases hs2001904 with hs2001904 | hs2001904
    ·
      have l2001905 := L6 (0) (s 2 + q) (by clear * - hs2001904; omega) (by clear * - hs2001904; omega)
      have l2001906 := L6 (0) (s 2 + q - 1) (by clear * - hs2001904; omega) (by clear * - hs2001904; omega)
      have A2001907 := loc2t (s 3 + q)
      have w2001908 := Wc (s 3) (s 3 + q) (by ring)
      have w2001909 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2001910 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001907 (by clear * - m2 hs2001904; omega) (by clear * - hq1 m3 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j5 j6 p3 p5 p6 p8 g3 g5 g6 w2001748 l2001853 w2001902 l2001905 w2001908 hR; omega); (next => clear * - j3 j5 j6 p3 p5 p6 p8 g3 g5 g6 w2001748 l2001853 w2001902 l2001905 w2001908 hR; omega)
      clear A2001907
      have l2001911 := L6 (0) (s 3 + q) (by clear * - hs2001910; omega) (by clear * - hs2001910; omega)
      have l2001912 := L6 (0) (s 3 + q - 1) (by clear * - hs2001910; omega) (by clear * - hs2001910; omega)
      have A2001913 := loc2t (s 4 + q)
      have w2001914 := Wc (s 4) (s 4 + q) (by ring)
      have w2001915 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2001916 : s 4 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001913 (by clear * - m2 m3 hs2001904; omega) (by clear * - hs2001858; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w2001914 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p8 g3 g5 g6 w2001748 l2001853 w2001902 l2001905 w2001915 hR; omega)
      clear A2001913
      have l2001917 := L7 (0) (s 4 + q) (by clear * - hs2001916; omega) (by clear * - hs2001858; omega)
      have l2001918 := L6 (0) (s 4 + q - 1) (by clear * - m2 m3 hs2001904; omega) (by clear * - hs2001916; omega)
      have A2001919 := loc2u (s 3 - q)
      have w2001920 := Wc (s 3 - q) (s 3) (by ring)
      have w2001921 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs2001922 : ((s 6 - 1 * K) < s 3 - q ∧ s 3 - q < (s 7 - 1 * K)) := by have hR := rU_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001919 (by clear * - m1 m2 hs2001872; omega) (by clear * - m3 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j5 j6 p3 p5 p6 p8 g3 g5 g6 w2001748 l2001853 w2001902 l2001905 w2001920 hR; omega); (next => clear * - j3 j5 j6 p3 p5 p6 p8 g3 g5 g6 w2001748 l2001853 w2001902 l2001905 w2001920 hR; omega)
      clear A2001919
      have l2001923 := L6 (-1) (s 3 - q) (by clear * - hs2001922; omega) (by clear * - hs2001922; omega)
      have l2001924 := L6 (-1) (s 3 - q - 1) (by clear * - hs2001922; omega) (by clear * - hs2001922; omega)
      have A2001925 := loc2t (s 7 + q)
      have w2001926 := Wc (s 7) (s 7 + q) (by ring)
      have w2001927 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_28_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001925 (by clear * - hs2001922; omega) (by clear * - hq1 hs2001916; omega); clear * - j3 j5 j6 p3 p5 p6 p8 g3 g5 g6 w2001748 l2001853 w2001902 l2001905 w2001926 hR; omega)
    ·
      have l2001928 := L7 (0) (s 2 + q) (by clear * - hs2001904; omega) (by clear * - hq1 m2 m3 hs2001749; omega)
      have l2001929 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs2001865; omega) (by clear * - hs2001904; omega)
      have A2001930 := loc2t (s 3 + q)
      have w2001931 := Wc (s 3) (s 3 + q) (by ring)
      have w2001932 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2001933 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m2 m3 hs2001749 hs2001904; omega
      clear A2001930
      have l2001934 := L7 (0) (s 3 + q) (by clear * - hs2001933; omega) (by clear * - hs2001933; omega)
      have l2001935 := L7 (0) (s 3 + q - 1) (by clear * - hs2001933; omega) (by clear * - hs2001933; omega)
      have A2001936 := loc2t (s 4 + q)
      have w2001937 := Wc (s 4) (s 4 + q) (by ring)
      have w2001938 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2001939 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m3 hs2001858 hs2001933; omega
      clear A2001936
      have l2001940 := L7 (0) (s 4 + q) (by clear * - hs2001939; omega) (by clear * - hs2001858; omega)
      have l2001941 := L7 (0) (s 4 + q - 1) (by clear * - hs2001939; omega) (by clear * - hs2001858; omega)
      have A2001942 := loc2t (s 7 + q)
      have w2001943 := Wc (s 7) (s 7 + q) (by ring)
      have w2001944 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001942 (by clear * - hs2001872; omega) (by clear * - hq1 hs2001904; omega); clear * - j1 j5 j6 p5 p6 p8 g1 g5 g6 w2001748 l2001853 w2001871 l2001874 w2001943 hR; omega)
  ·
    have l2001945 := L5 (0) (s 0 + q) (by clear * - hs2001886; omega) (by clear * - hs2001886; omega)
    have l2001946 := L5 (0) (s 0 + q - 1) (by clear * - hs2001886; omega) (by clear * - hs2001886; omega)
    have A2001947 := loc2t (s 2 + q)
    have w2001948 := Wc (s 2) (s 2 + q) (by ring)
    have w2001949 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2001950 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001947 (by clear * - m1 hs2001865; omega) (by clear * - hq1 m2 m3 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j5 p1 p2 p5 p8 g0 g1 g5 w2001748 l2001853 w2001885 l2001946 w2001949 hR; omega)
    clear A2001947
    rcases hs2001950 with hs2001950 | hs2001950
    ·
      have l2001951 := L6 (0) (s 2 + q) (by clear * - hs2001950; omega) (by clear * - hs2001950; omega)
      have l2001952 := L6 (0) (s 2 + q - 1) (by clear * - hs2001950; omega) (by clear * - hs2001950; omega)
      have A2001953 := loc2t (s 3 + q)
      have w2001954 := Wc (s 3) (s 3 + q) (by ring)
      have w2001955 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2001956 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001953 (by clear * - m2 hs2001950; omega) (by clear * - hq1 m3 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j3 j5 p1 p3 p5 p8 g0 g1 g3 g5 w2001748 l2001853 w2001863 l2001866 w2001885 l2001946 w2001948 l2001951 w2001954 hR; omega); (next => clear * - j0 j1 j3 j5 p1 p3 p5 p8 g0 g1 g3 g5 w2001748 l2001853 w2001863 l2001866 w2001885 l2001946 w2001948 l2001951 w2001954 hR; omega)
      clear A2001953
      have l2001957 := L6 (0) (s 3 + q) (by clear * - hs2001956; omega) (by clear * - hs2001956; omega)
      have l2001958 := L6 (0) (s 3 + q - 1) (by clear * - hs2001956; omega) (by clear * - hs2001956; omega)
      have A2001959 := loc2t (s 4 + q)
      have w2001960 := Wc (s 4) (s 4 + q) (by ring)
      have w2001961 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2001962 : s 4 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001959 (by clear * - m2 m3 hs2001950; omega) (by clear * - hs2001858; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j5 p1 p5 g0 g1 g5 w2001863 l2001866 w2001885 l2001946 w2001960 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j3 j5 p1 p3 p4 p5 p8 g0 g1 g3 g5 w2001748 l2001853 w2001863 l2001866 w2001885 l2001946 w2001948 l2001951 w2001961 hR; omega)
      clear A2001959
      have l2001963 := L7 (0) (s 4 + q) (by clear * - hs2001962; omega) (by clear * - hs2001858; omega)
      have l2001964 := L6 (0) (s 4 + q - 1) (by clear * - m2 m3 hs2001950; omega) (by clear * - hs2001962; omega)
      have A2001965 := loc2u (s 3 - q)
      have w2001966 := Wc (s 3 - q) (s 3) (by ring)
      have w2001967 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs2001968 : ((s 6 - 1 * K) < s 3 - q ∧ s 3 - q < (s 7 - 1 * K)) := by have hR := rU_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001965 (by clear * - m1 m2 hs2001872; omega) (by clear * - m3 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j3 j5 p1 p3 p5 p8 g0 g1 g3 g5 w2001748 l2001853 w2001863 l2001866 w2001885 l2001946 w2001948 l2001951 w2001966 hR; omega); (next => clear * - j0 j1 j3 j5 p1 p3 p5 p8 g0 g1 g3 g5 w2001748 l2001853 w2001863 l2001866 w2001885 l2001946 w2001948 l2001951 w2001966 hR; omega)
      clear A2001965
      have l2001969 := L6 (-1) (s 3 - q) (by clear * - hs2001968; omega) (by clear * - hs2001968; omega)
      have l2001970 := L6 (-1) (s 3 - q - 1) (by clear * - hs2001968; omega) (by clear * - hs2001968; omega)
      have A2001971 := loc2t (s 7 + q)
      have w2001972 := Wc (s 7) (s 7 + q) (by ring)
      have w2001973 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_28_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001971 (by clear * - hs2001968; omega) (by clear * - hq1 hs2001962; omega); clear * - j0 j1 j3 j5 p1 p3 p5 p8 g0 g1 g3 g5 w2001748 l2001853 w2001863 l2001866 w2001885 l2001946 w2001948 l2001951 w2001972 hR; omega)
    ·
      have l2001974 := L7 (0) (s 2 + q) (by clear * - hs2001950; omega) (by clear * - hq1 m2 m3 hs2001749; omega)
      have l2001975 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs2001865; omega) (by clear * - hs2001950; omega)
      have A2001976 := loc2t (s 3 + q)
      have w2001977 := Wc (s 3) (s 3 + q) (by ring)
      have w2001978 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2001979 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m2 m3 hs2001749 hs2001950; omega
      clear A2001976
      have l2001980 := L7 (0) (s 3 + q) (by clear * - hs2001979; omega) (by clear * - hs2001979; omega)
      have l2001981 := L7 (0) (s 3 + q - 1) (by clear * - hs2001979; omega) (by clear * - hs2001979; omega)
      have A2001982 := loc2t (s 4 + q)
      have w2001983 := Wc (s 4) (s 4 + q) (by ring)
      have w2001984 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2001985 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m3 hs2001858 hs2001979; omega
      clear A2001982
      have l2001986 := L7 (0) (s 4 + q) (by clear * - hs2001985; omega) (by clear * - hs2001858; omega)
      have l2001987 := L7 (0) (s 4 + q - 1) (by clear * - hs2001985; omega) (by clear * - hs2001858; omega)
      have A2001988 := loc2t (s 7 + q)
      have w2001989 := Wc (s 7) (s 7 + q) (by ring)
      have w2001990 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001988 (by clear * - hs2001872; omega) (by clear * - hq1 hs2001950; omega); clear * - j0 j1 j5 p1 p5 p8 g0 g1 g5 w2001748 l2001853 w2001885 l2001946 w2001989 hR; omega)

theorem sub2001875 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2001749 : ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)))
    (hs2001858 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)))
    (hs2001865 : s 1 + q = (s 6 + 0 * K))
    (hs2001872 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2001747 := Wc (s 8) (s 8 + q) (by ring)
  have w2001748 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l2001852 := L4 (1) (s 8 + q) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
  have l2001853 := L4 (1) (s 8 + q - 1) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
  have w2001856 := Wc (s 8 - q) (s 8) (by ring)
  have w2001857 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l2001859 := L4 (0) (s 8 - q) (by clear * - hs2001858; omega) (by clear * - hs2001858; omega)
  have l2001860 := L4 (0) (s 8 - q - 1) (by clear * - hs2001858; omega) (by clear * - hs2001858; omega)
  have w2001863 := Wc (s 1) (s 1 + q) (by ring)
  have w2001864 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2001866 := L6 (0) (s 1 + q) (by clear * - hs2001865; omega) (by clear * - m6 hs2001865; omega)
  have l2001867 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2001865; omega) (by clear * - hs2001865; omega)
  have w2001870 := Wc (s 1 - q) (s 1) (by ring)
  have w2001871 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l2001873 := L6 (-1) (s 1 - q) (by clear * - hs2001872; omega) (by clear * - hs2001872; omega)
  have l2001874 := L6 (-1) (s 1 - q - 1) (by clear * - hs2001872; omega) (by clear * - hs2001872; omega)
  have A2001876 := loc2u (s 6 - q)
  have w2001877 := Wc (s 6 - q) (s 6) (by ring)
  have w2001878 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have hs2001879 : s 6 - q = (s 1 + 0 * K) := by clear * - hs2001865; omega
  clear A2001876
  have l2001880 := L1 (0) (s 6 - q) (by clear * - hs2001865; omega) (by clear * - m1 hs2001865; omega)
  have l2001881 := L0 (0) (s 6 - q - 1) (by clear * - m0 hs2001865; omega) (by clear * - hs2001865; omega)
  exact sub2001882 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2001749 hs2001858 hs2001865 hs2001872 hs2001879

theorem sub2001868 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2001749 : ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)))
    (hs2001858 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)))
    (hs2001865 : s 1 + q = (s 6 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2001747 := Wc (s 8) (s 8 + q) (by ring)
  have w2001748 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l2001852 := L4 (1) (s 8 + q) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
  have l2001853 := L4 (1) (s 8 + q - 1) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
  have w2001856 := Wc (s 8 - q) (s 8) (by ring)
  have w2001857 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l2001859 := L4 (0) (s 8 - q) (by clear * - hs2001858; omega) (by clear * - hs2001858; omega)
  have l2001860 := L4 (0) (s 8 - q - 1) (by clear * - hs2001858; omega) (by clear * - hs2001858; omega)
  have w2001863 := Wc (s 1) (s 1 + q) (by ring)
  have w2001864 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2001866 := L6 (0) (s 1 + q) (by clear * - hs2001865; omega) (by clear * - m6 hs2001865; omega)
  have l2001867 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2001865; omega) (by clear * - hs2001865; omega)
  have A2001869 := loc2u (s 1 - q)
  have w2001870 := Wc (s 1 - q) (s 1) (by ring)
  have w2001871 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs2001872 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by have hR := rU_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001869 (by clear * - hq1 hs2001865; omega) (by clear * - m1 m2 m3 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j5 j6 p5 p6 p8 g1 g5 g6 w2001748 l2001853 w2001870 w2001871 hR; omega); (next => clear * - j0 j1 j9 p1 p8 p9 p0 g0 g1 g9 w2001747 w2001748 l2001852 l2001853 w2001870 hR; omega)
  clear A2001869
  have l2001873 := L6 (-1) (s 1 - q) (by clear * - hs2001872; omega) (by clear * - hs2001872; omega)
  have l2001874 := L6 (-1) (s 1 - q - 1) (by clear * - hs2001872; omega) (by clear * - hs2001872; omega)
  exact sub2001875 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2001749 hs2001858 hs2001865 hs2001872

theorem sub2001861 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2001749 : ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)))
    (hs2001858 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2001747 := Wc (s 8) (s 8 + q) (by ring)
  have w2001748 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l2001852 := L4 (1) (s 8 + q) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
  have l2001853 := L4 (1) (s 8 + q - 1) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
  have w2001856 := Wc (s 8 - q) (s 8) (by ring)
  have w2001857 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l2001859 := L4 (0) (s 8 - q) (by clear * - hs2001858; omega) (by clear * - hs2001858; omega)
  have l2001860 := L4 (0) (s 8 - q - 1) (by clear * - hs2001858; omega) (by clear * - hs2001858; omega)
  have A2001862 := loc2t (s 1 + q)
  have w2001863 := Wc (s 1) (s 1 + q) (by ring)
  have w2001864 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs2001865 : s 1 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001862 (by clear * - m0 m8 m9 hlast hs2001749; omega) (by clear * - hq1 m1 m2 m3 hs2001749; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j9 k3 p1 p2 p3 p4 p9 p0 g1 g2 g4 g9 w2001747 l2001852 w2001863 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2001747 l2001852 w2001864 hR; omega); (next => clear * - j0 j1 j5 j9 k5 p1 p5 p9 p0 g1 g9 w2001747 l2001852 w2001863 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 j6 p5 p6 p8 g1 g5 g6 w2001748 l2001853 w2001863 w2001864 hR; omega); (next => clear * - j0 j1 j9 p1 p8 p9 p0 g0 g1 g9 w2001747 w2001748 l2001852 l2001853 w2001863 hR; omega)
  clear A2001862
  rcases hs2001865 with hs2001865 | hs2001865
  ·
    have l2001866 := L6 (0) (s 1 + q) (by clear * - hs2001865; omega) (by clear * - m6 hs2001865; omega)
    have l2001867 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2001865; omega) (by clear * - hs2001865; omega)
    exact sub2001868 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2001749 hs2001858 hs2001865
  ·
    have l2001991 := L6 (0) (s 1 + q) (by clear * - hs2001865; omega) (by clear * - hs2001865; omega)
    have l2001992 := L6 (0) (s 1 + q - 1) (by clear * - hs2001865; omega) (by clear * - hs2001865; omega)
    have A2001993 := loc2u (s 1 - q)
    have w2001994 := Wc (s 1 - q) (s 1) (by ring)
    have w2001995 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2001996 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by have hR := rU_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001993 (by clear * - hq1 hs2001865; omega) (by clear * - m1 m2 m3 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j5 j6 p5 p6 p8 g1 g5 g6 w2001748 l2001853 w2001864 l2001992 w2001994 hR; omega); (next => clear * - j1 j5 j6 p5 p6 p8 g1 g5 g6 w2001748 l2001853 w2001864 l2001992 w2001994 hR; omega)
    clear A2001993
    have l2001997 := L6 (-1) (s 1 - q) (by clear * - hs2001996; omega) (by clear * - hs2001996; omega)
    have l2001998 := L6 (-1) (s 1 - q - 1) (by clear * - hs2001996; omega) (by clear * - hs2001996; omega)
    have A2001999 := loc2t (s 2 + q)
    have w2002000 := Wc (s 2) (s 2 + q) (by ring)
    have w2002001 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2002002 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001999 (by clear * - m1 hs2001865; omega) (by clear * - hq1 m2 m3 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 j6 p2 p5 p6 p8 g1 g5 g6 w2001748 l2001853 w2001864 l2001992 w2002001 hR; omega)
    clear A2001999
    rcases hs2002002 with hs2002002 | hs2002002
    ·
      have l2002003 := L6 (0) (s 2 + q) (by clear * - hs2002002; omega) (by clear * - hs2002002; omega)
      have l2002004 := L6 (0) (s 2 + q - 1) (by clear * - hs2002002; omega) (by clear * - hs2002002; omega)
      have A2002005 := loc2t (s 3 + q)
      have w2002006 := Wc (s 3) (s 3 + q) (by ring)
      have w2002007 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2002008 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002005 (by clear * - m1 m2 hs2001865; omega) (by clear * - hq1 m3 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j5 j6 p3 p5 p6 p8 g3 g5 g6 w2001748 l2001853 w2002000 l2002003 w2002006 hR; omega); (next => clear * - j3 j5 j6 p3 p5 p6 p8 g3 g5 g6 w2001748 l2001853 w2002000 l2002003 w2002006 hR; omega)
      clear A2002005
      have l2002009 := L6 (0) (s 3 + q) (by clear * - hs2002008; omega) (by clear * - hs2002008; omega)
      have l2002010 := L6 (0) (s 3 + q - 1) (by clear * - hs2002008; omega) (by clear * - hs2002008; omega)
      have A2002011 := loc2t (s 4 + q)
      have w2002012 := Wc (s 4) (s 4 + q) (by ring)
      have w2002013 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2002014 : s 4 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002011 (by clear * - m1 m2 m3 hs2001865; omega) (by clear * - hs2001858; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w2002012 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p8 g3 g5 g6 w2001748 l2001853 w2002000 l2002003 w2002013 hR; omega)
      clear A2002011
      have l2002015 := L7 (0) (s 4 + q) (by clear * - hs2002014; omega) (by clear * - hs2001858; omega)
      have l2002016 := L6 (0) (s 4 + q - 1) (by clear * - m1 m2 m3 hs2001865; omega) (by clear * - hs2002014; omega)
      have A2002017 := loc2u (s 3 - q)
      have w2002018 := Wc (s 3 - q) (s 3) (by ring)
      have w2002019 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs2002020 : ((s 6 - 1 * K) < s 3 - q ∧ s 3 - q < (s 7 - 1 * K)) := by have hR := rU_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002017 (by clear * - hq1 m1 m2 hs2001865; omega) (by clear * - m3 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j5 j6 p3 p5 p6 p8 g3 g5 g6 w2001748 l2001853 w2002000 l2002003 w2002018 hR; omega); (next => clear * - j3 j5 j6 p3 p5 p6 p8 g3 g5 g6 w2001748 l2001853 w2002000 l2002003 w2002018 hR; omega)
      clear A2002017
      have l2002021 := L6 (-1) (s 3 - q) (by clear * - hs2002020; omega) (by clear * - hs2002020; omega)
      have l2002022 := L6 (-1) (s 3 - q - 1) (by clear * - hs2002020; omega) (by clear * - hs2002020; omega)
      have A2002023 := loc2t (s 7 + q)
      have w2002024 := Wc (s 7) (s 7 + q) (by ring)
      have w2002025 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_28_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002023 (by clear * - hs2002020; omega) (by clear * - hq1 hs2002014; omega); clear * - j3 j5 j6 p3 p5 p6 p8 g3 g5 g6 w2001748 l2001853 w2002000 l2002003 w2002024 hR; omega)
    ·
      have l2002026 := L7 (0) (s 2 + q) (by clear * - hs2002002; omega) (by clear * - hq1 m2 m3 hs2001749; omega)
      have l2002027 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs2001865; omega) (by clear * - hs2002002; omega)
      have A2002028 := loc2t (s 3 + q)
      have w2002029 := Wc (s 3) (s 3 + q) (by ring)
      have w2002030 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2002031 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m2 m3 hs2001749 hs2002002; omega
      clear A2002028
      have l2002032 := L7 (0) (s 3 + q) (by clear * - hs2002031; omega) (by clear * - hs2002031; omega)
      have l2002033 := L7 (0) (s 3 + q - 1) (by clear * - hs2002031; omega) (by clear * - hs2002031; omega)
      have A2002034 := loc2t (s 4 + q)
      have w2002035 := Wc (s 4) (s 4 + q) (by ring)
      have w2002036 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2002037 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m3 hs2001858 hs2002031; omega
      clear A2002034
      have l2002038 := L7 (0) (s 4 + q) (by clear * - hs2002037; omega) (by clear * - hs2001858; omega)
      have l2002039 := L7 (0) (s 4 + q - 1) (by clear * - hs2002037; omega) (by clear * - hs2001858; omega)
      have A2002040 := loc2t (s 7 + q)
      have w2002041 := Wc (s 7) (s 7 + q) (by ring)
      have w2002042 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002040 (by clear * - hs2001996; omega) (by clear * - hq1 hs2002002; omega); clear * - j1 j5 j6 p5 p6 p8 g1 g5 g6 w2001748 l2001853 w2001864 l2001992 w2002041 hR; omega)

theorem sub2001854 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2001749 : ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2001747 := Wc (s 8) (s 8 + q) (by ring)
  have w2001748 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l2001852 := L4 (1) (s 8 + q) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
  have l2001853 := L4 (1) (s 8 + q - 1) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
  have A2001855 := loc2u (s 8 - q)
  have w2001856 := Wc (s 8 - q) (s 8) (by ring)
  have w2001857 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have hs2001858 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)) := by have hR := rU_30_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001855 (by clear * - hq1 hs2001749; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 j8 p5 g5 g8 w2001748 l2001853 w2001856 hR; omega); (next => clear * - j5 j8 p5 g5 g8 w2001748 l2001853 w2001856 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2001747 l2001852 w2001856 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2001748 l2001853 w2001857 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2001748 l2001853 w2001857 hR; omega); (next => clear * - j8 p8 g8 w2001856 hR; omega)
  clear A2001855
  have l2001859 := L4 (0) (s 8 - q) (by clear * - hs2001858; omega) (by clear * - hs2001858; omega)
  have l2001860 := L4 (0) (s 8 - q - 1) (by clear * - hs2001858; omega) (by clear * - hs2001858; omega)
  exact sub2001861 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2001749 hs2001858

theorem sub2001745 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2001746 := loc2t (s 8 + q)
  have w2001747 := Wc (s 8) (s 8 + q) (by ring)
  have w2001748 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs2001749 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) ∨ s 8 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) ∨ s 8 + q = (s 4 + 1 * K) ∨ ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) ∨ ((s 5 + 1 * K) < s 8 + q ∧ s 8 + q < (s 6 + 1 * K)) := by have hR := rT_18_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001746 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2001748 hR; omega); (next => clear * - j8 g8 w2001748 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p0 g0 g8 w2001747 w2001748 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2001747 hR; omega); (next => clear * - j1 j8 p1 g1 g8 w2001747 w2001748 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g7 g8 g9 w2001747 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p3 g3 g8 w2001747 w2001748 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j8 p5 g5 g8 w2001747 w2001748 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2001747 hR; omega); (next => clear * - j7 p7 p8 g7 w2001748 hR; omega); (next => clear * - j7 p7 p8 g7 w2001748 hR; omega); (next => clear * - j8 p8 g8 w2001747 hR; omega)
  clear A2001746
  rcases hs2001749 with hs2001749 | hs2001749 | hs2001749 | hs2001749 | hs2001749 | hs2001749 | hs2001749
  ·
    have l2001750 := L9 (0) (s 8 + q) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
    have l2001751 := L9 (0) (s 8 + q - 1) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
    have A2001752 := loc2t (s 6 + q)
    have w2001753 := Wc (s 6) (s 6 + q) (by ring)
    have w2001754 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2001755 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001752 (by clear * - hq1 hq2; omega) (by clear * - m6 m7 hs2001749; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j7 p7 g7 w2001753 hR; omega); (next => clear * - j7 p7 g7 w2001753 hR; omega); (next => clear * - j6 j8 p8 g6 g8 w2001753 w2001754 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2001753 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2001747 l2001750 w2001753 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2001747 l2001750 w2001753 hR; omega)
    clear A2001752
    have l2001756 := L6 (0) (s 6 + q) (by clear * - hs2001755; omega) (by clear * - hs2001755; omega)
    have l2001757 := L6 (0) (s 6 + q - 1) (by clear * - hs2001755; omega) (by clear * - hs2001755; omega)
    have A2001758 := loc2t (s 0 + q)
    have w2001759 := Wc (s 0) (s 0 + q) (by ring)
    have w2001760 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001758 (by clear * - hA m7 hs2001749 hs2001755; omega) (by clear * - m0 m1 m2 m3 m4 m5 hs2001755; omega); clear * - j7 j8 p7 p8 p0 g7 g8 w2001747 l2001750 w2001760 hR; omega)
  ·
    have l2001761 := L2 (1) (s 8 + q) (by clear * - hs2001749; omega) (by clear * - m2 hs2001749; omega)
    have l2001762 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs2001749; omega) (by clear * - hs2001749; omega)
    have A2001763 := loc2t (s 2 + q)
    have w2001764 := Wc (s 2) (s 2 + q) (by ring)
    have w2001765 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001763 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2001749; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w2001765 hR; omega); (next => clear * - j2 g2 w2001765 hR; omega); (next => clear * - j0 j1 j4 j5 j6 j7 j9 k5 k6 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g4 g7 g9 w2001747 w2001748 l2001761 l2001762 w2001764 w2001765 hR; omega); (next => clear * - j0 j1 j3 j9 k3 p1 p2 p3 p9 p0 g1 g9 w2001747 l2001761 w2001765 hR; omega); (next => clear * - j0 j1 j3 j4 j9 k3 p1 p2 p3 p4 p9 p0 g1 g4 g9 w2001747 l2001761 w2001765 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w2001764 w2001765 hR; omega); (next => clear * - j0 j1 j6 j7 j9 k6 p1 p6 p7 p8 p9 p0 g1 g7 g9 w2001747 w2001748 l2001761 l2001762 w2001764 hR; omega); (next => clear * - j2 j6 p6 g2 g6 w2001764 w2001765 hR; omega); (next => clear * - j2 j7 p2 p7 p8 g2 g7 w2001748 l2001762 w2001764 hR; omega); (next => clear * - j0 j1 j9 p1 p8 p9 p0 g0 g1 g9 w2001747 w2001748 l2001761 l2001762 w2001764 hR; omega); (next => clear * - j0 j1 j9 p1 p8 p9 p0 g0 g1 g9 w2001747 w2001748 l2001761 l2001762 w2001764 hR; omega))
  ·
    have l2001766 := L2 (1) (s 8 + q) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
    have l2001767 := L2 (1) (s 8 + q - 1) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
    have A2001768 := loc2t (s 2 + q)
    have w2001769 := Wc (s 2) (s 2 + q) (by ring)
    have w2001770 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2001771 : s 2 + q = (s 7 + 0 * K) := by have hR := rT_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001768 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2001749; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w2001770 hR; omega); (next => clear * - j2 g2 w2001770 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2001747 l2001766 w2001769 w2001770 hR; omega); (next => clear * - j0 j1 j3 j9 k3 p1 p2 p3 p9 p0 g1 g9 w2001747 l2001766 w2001770 hR; omega); (next => clear * - j0 j1 j3 j4 j9 k3 p1 p2 p3 p4 p9 p0 g1 g4 g9 w2001747 l2001766 w2001770 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w2001769 w2001770 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2001747 l2001766 w2001769 w2001770 hR; omega); (next => clear * - j2 j6 p6 g2 g6 w2001769 w2001770 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2001747 l2001766 w2001769 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j9 p1 p2 p8 p9 p0 g0 g1 g9 w2001747 w2001748 l2001766 l2001767 w2001770 hR; omega)
    clear A2001768
    have l2001772 := L7 (0) (s 2 + q) (by clear * - hs2001771; omega) (by clear * - hq1 hs2001749; omega)
    have l2001773 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs2001771; omega) (by clear * - hs2001771; omega)
    have A2001774 := loc2t (s 7 + q)
    have w2001775 := Wc (s 7) (s 7 + q) (by ring)
    have w2001776 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2001777 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001774 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2001771; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w2001776 hR; omega); (next => clear * - j7 g7 w2001776 hR; omega); (next => clear * - j2 j8 p7 g2 g8 w2001748 l2001767 w2001770 l2001773 w2001776 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p7 p8 p0 g0 g1 g8 w2001770 l2001773 w2001775 w2001776 hR; omega); (next => clear * - j0 j1 p1 p2 p7 p0 g0 g1 w2001770 l2001773 w2001776 hR; omega); (next => clear * - j0 j1 p1 p2 p7 p0 g0 g1 w2001770 l2001773 w2001776 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p1 g1 g7 w2001775 w2001776 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j6 j7 j9 k3 k5 k6 p1 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g7 g9 w2001747 w2001748 l2001766 l2001767 w2001775 hR; omega)
    clear A2001774
    have l2001778 := L0 (1) (s 7 + q) (by clear * - hs2001777; omega) (by clear * - hs2001777; omega)
    have l2001779 := L0 (1) (s 7 + q - 1) (by clear * - hs2001777; omega) (by clear * - hs2001777; omega)
    have A2001780 := loc2u (s 1 - q)
    have w2001781 := Wc (s 1 - q) (s 1) (by ring)
    have w2001782 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (have hR := rU_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001780 (by clear * - hs2001777; omega) (by clear * - m1 hs2001749; omega); clear * - j1 j7 p1 g1 g7 w2001776 l2001779 w2001781 hR; omega)
  ·
    have l2001783 := L3 (1) (s 8 + q) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
    have l2001784 := L3 (1) (s 8 + q - 1) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
    have A2001785 := loc2t (s 0 + q)
    have w2001786 := Wc (s 0) (s 0 + q) (by ring)
    have w2001787 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2001788 : s 0 + q = (s 6 + 0 * K) := by have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001785 (by clear * - m8 m9 hlast hs2001749; omega) (by clear * - hq1 m0 m1 m2 hs2001749; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 j6 j7 j8 k5 k6 p4 p5 p6 p7 p8 g4 g7 g8 w2001747 l2001783 w2001786 w2001787 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w2001786 w2001787 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k5 k6 p4 p5 p6 p7 p8 g4 g7 g8 w2001747 l2001783 w2001786 w2001787 hR; omega); (next => clear * - j4 j9 p4 p9 p0 g4 g9 w2001747 l2001783 w2001787 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k5 k6 p4 p5 p6 p7 p8 g4 g7 g8 w2001747 l2001783 w2001786 w2001787 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k5 k6 p4 p5 p6 p7 p8 g4 g7 g8 w2001747 l2001783 w2001786 w2001787 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w2001786 w2001787 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k5 k6 p4 p5 p6 p7 p8 g4 g7 g8 w2001747 l2001783 w2001786 w2001787 hR; omega)
    clear A2001785
    have l2001789 := L6 (0) (s 0 + q) (by clear * - hs2001788; omega) (by clear * - m6 hs2001788; omega)
    have l2001790 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs2001788; omega) (by clear * - hs2001788; omega)
    have A2001791 := loc2t (s 1 + q)
    have w2001792 := Wc (s 1) (s 1 + q) (by ring)
    have w2001793 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2001794 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001791 (by clear * - m0 hs2001788; omega) (by clear * - hq1 m1 m2 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w2001786 l2001789 w2001792 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w2001786 l2001789 w2001792 hR; omega)
    clear A2001791
    have l2001795 := L6 (0) (s 1 + q) (by clear * - hs2001794; omega) (by clear * - hs2001794; omega)
    have l2001796 := L6 (0) (s 1 + q - 1) (by clear * - hs2001794; omega) (by clear * - hs2001794; omega)
    have A2001797 := loc2t (s 2 + q)
    have w2001798 := Wc (s 2) (s 2 + q) (by ring)
    have w2001799 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001797 (by clear * - m1 hs2001794; omega) (by clear * - hq1 m2 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j7 p3 p7 p8 g3 g7 w2001748 l2001784 w2001798 hR; omega); (next => clear * - j3 j8 p3 p8 g3 g8 w2001747 l2001783 w2001798 hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w2001786 l2001789 w2001799 hR; omega))
  ·
    have l2001800 := L4 (1) (s 8 + q) (by clear * - hs2001749; omega) (by clear * - m4 hs2001749; omega)
    have l2001801 := L3 (1) (s 8 + q - 1) (by clear * - m3 hs2001749; omega) (by clear * - hs2001749; omega)
    have A2001802 := loc2u (s 4 - q)
    have w2001803 := Wc (s 4 - q) (s 4) (by ring)
    have w2001804 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2001805 : s 4 - q = (s 8 - 1 * K) := by clear * - hs2001749; omega
    clear A2001802
    have l2001806 := L8 (-1) (s 4 - q) (by clear * - hs2001749; omega) (by clear * - m8 hs2001749; omega)
    have l2001807 := L7 (-1) (s 4 - q - 1) (by clear * - m7 hs2001749; omega) (by clear * - hs2001749; omega)
    have A2001808 := loc2t (s 2 + q)
    have w2001809 := Wc (s 2) (s 2 + q) (by ring)
    have w2001810 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2001811 : s 2 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001808 (by clear * - m0 m1 m8 m9 hlast hs2001749; omega) (by clear * - hq1 m2 m3 hs2001749; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j9 k3 p1 p2 p3 p4 p9 p0 g1 g2 g4 g9 w2001747 l2001800 w2001810 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w2001809 w2001810 hR; omega); (next => clear * - j0 j1 j5 j9 k5 p1 p2 p5 p9 p0 g1 g9 w2001747 l2001800 w2001810 hR; omega); (next => clear * - j2 j6 p6 g2 g6 w2001809 w2001810 hR; omega); (next => clear * - j3 j7 p3 p7 p8 g3 g7 w2001748 l2001801 w2001809 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A2001808
    rcases hs2001811 with hs2001811 | hs2001811
    ·
      have l2001812 := L7 (0) (s 2 + q) (by clear * - hs2001811; omega) (by clear * - hq1 m2 m3 hs2001749; omega)
      have l2001813 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs2001811; omega) (by clear * - hs2001811; omega)
      have A2001814 := loc2t (s 3 + q)
      have w2001815 := Wc (s 3) (s 3 + q) (by ring)
      have w2001816 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2001817 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m2 m3 hs2001749 hs2001811; omega
      clear A2001814
      have l2001818 := L7 (0) (s 3 + q) (by clear * - hs2001817; omega) (by clear * - hs2001817; omega)
      have l2001819 := L7 (0) (s 3 + q - 1) (by clear * - hs2001817; omega) (by clear * - hs2001817; omega)
      have A2001820 := loc2t (s 4 + q)
      have w2001821 := Wc (s 4) (s 4 + q) (by ring)
      have w2001822 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2001823 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hq1 m2 m3 hs2001749 hs2001811; omega
      clear A2001820
      have l2001824 := L7 (0) (s 4 + q) (by clear * - hs2001823; omega) (by clear * - hs2001823; omega)
      have l2001825 := L7 (0) (s 4 + q - 1) (by clear * - hs2001823; omega) (by clear * - hs2001823; omega)
      have A2001826 := loc2t (s 7 + q)
      have w2001827 := Wc (s 7) (s 7 + q) (by ring)
      have w2001828 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs2001829 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001826 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2001811; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2001821 l2001824 w2001828 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2001747 l2001800 w2001827 w2001828 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2001747 l2001800 w2001828 hR; omega); (next => clear * - j0 j1 j4 p1 p2 p4 p7 p8 p0 g0 g1 g4 w2001747 w2001748 l2001800 l2001801 w2001810 l2001813 w2001827 w2001828 hR; omega); (next => clear * - j0 j1 p1 p2 p7 p0 g0 g1 w2001810 l2001813 w2001828 hR; omega); (next => clear * - j0 j1 p1 p2 p7 p0 g0 g1 w2001810 l2001813 w2001828 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 p7 g1 g5 g6 w2001821 l2001824 w2001827 w2001828 hR; omega); (next => clear * - j0 j1 j9 p1 p9 p0 g0 g1 g9 w2001747 l2001800 w2001821 l2001824 w2001827 hR; omega)
      clear A2001826
      have l2001830 := L0 (1) (s 7 + q) (by clear * - hs2001829; omega) (by clear * - hs2001829; omega)
      have l2001831 := L0 (1) (s 7 + q - 1) (by clear * - hs2001829; omega) (by clear * - hs2001829; omega)
      have A2001832 := loc2u (s 1 - q)
      have w2001833 := Wc (s 1 - q) (s 1) (by ring)
      have w2001834 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      exfalso; (have hR := rU_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001832 (by clear * - hs2001829; omega) (by clear * - m1 m2 m3 hs2001749; omega); clear * - j1 j5 j6 p1 p5 p6 p7 g1 g5 g6 w2001821 l2001824 w2001828 l2001831 w2001833 hR; omega)
    ·
      have l2001835 := L7 (0) (s 2 + q) (by clear * - hs2001811; omega) (by clear * - hs2001811; omega)
      have l2001836 := L7 (0) (s 2 + q - 1) (by clear * - hs2001811; omega) (by clear * - hs2001811; omega)
      have A2001837 := loc2t (s 0 + q)
      have w2001838 := Wc (s 0) (s 0 + q) (by ring)
      have w2001839 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2001840 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001837 (by clear * - m8 m9 hlast hs2001749; omega) (by clear * - m0 m1 hs2001811; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j9 p9 p0 g0 g9 w2001747 l2001800 w2001838 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j6 j7 k6 p1 p2 p6 p7 g1 g7 w2001810 l2001836 w2001839 hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w2001810 l2001836 w2001838 hR; omega); (next => clear * - j0 j1 j7 p1 p2 p7 g0 g1 g7 w2001810 l2001836 w2001839 hR; omega); (next => clear * - j0 j1 j7 p1 p2 p7 g0 g1 g7 w2001810 l2001836 w2001839 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w2001810 l2001836 w2001839 hR; omega)
      clear A2001837
      have l2001841 := L5 (0) (s 0 + q) (by clear * - hs2001840; omega) (by clear * - m5 hs2001840; omega)
      have l2001842 := L4 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs2001749; omega) (by clear * - hs2001840; omega)
      have A2001843 := loc2t (s 3 + q)
      have w2001844 := Wc (s 3) (s 3 + q) (by ring)
      have w2001845 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2001846 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m2 m3 hs2001749 hs2001811; omega
      clear A2001843
      have l2001847 := L7 (0) (s 3 + q) (by clear * - hs2001846; omega) (by clear * - hs2001846; omega)
      have l2001848 := L7 (0) (s 3 + q - 1) (by clear * - hs2001846; omega) (by clear * - hs2001846; omega)
      have A2001849 := loc2t (s 4 + q)
      have w2001850 := Wc (s 4) (s 4 + q) (by ring)
      have w2001851 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001849 (by clear * - m2 m3 hs2001811; omega) (by clear * - hq1 hs2001749; omega); clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2001747 l2001800 w2001810 l2001836 w2001850 hR; omega)
  ·
    have l2001852 := L4 (1) (s 8 + q) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
    have l2001853 := L4 (1) (s 8 + q - 1) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
    exact sub2001854 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2001749
  ·
    have l2002043 := L5 (1) (s 8 + q) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
    have l2002044 := L5 (1) (s 8 + q - 1) (by clear * - hs2001749; omega) (by clear * - hs2001749; omega)
    have A2002045 := loc2t (s 0 + q)
    have w2002046 := Wc (s 0) (s 0 + q) (by ring)
    have w2002047 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2002048 : s 0 + q = (s 6 + 0 * K) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002045 (by clear * - m8 m9 hlast hs2001749; omega) (by clear * - hq1 m0 m1 m2 m3 m4 hs2001749; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j6 j7 j8 k6 p6 p7 p8 g7 g8 w2001747 l2002043 w2002046 w2002047 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 k6 p6 p7 p8 g7 g8 w2001747 l2002043 w2002046 w2002047 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w2002046 w2002047 hR; omega); (next => clear * - j0 j6 j7 j8 k6 p6 p7 p8 g7 g8 w2001747 l2002043 w2002046 w2002047 hR; omega)
    clear A2002045
    have l2002049 := L6 (0) (s 0 + q) (by clear * - hs2002048; omega) (by clear * - m6 hs2002048; omega)
    have l2002050 := L5 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs2001749; omega) (by clear * - hs2002048; omega)
    have A2002051 := loc2t (s 1 + q)
    have w2002052 := Wc (s 1) (s 1 + q) (by ring)
    have w2002053 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002051 (by clear * - m0 hs2002048; omega) (by clear * - hq1 m1 m2 m3 m4 hs2001749; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j6 j9 k6 p1 p6 p9 p0 g1 g9 w2001747 l2002043 w2002052 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w2002046 l2002049 w2002052 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w2002046 l2002049 w2002052 hR; omega))
theorem sub3002695 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3002685 : s 0 + q = (s 3 + 0 * K))
    (hs3002692 : s 3 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3002683 := Wc (s 0) (s 0 + q) (by ring)
  have w3002684 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3002686 := L3 (0) (s 0 + q) (by clear * - hs3002685; omega) (by clear * - m3 hs3002685; omega)
  have l3002687 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3002685; omega) (by clear * - hs3002685; omega)
  have w3002690 := Wc (s 3 - q) (s 3) (by ring)
  have w3002691 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l3002693 := L0 (0) (s 3 - q) (by clear * - hs3002685; omega) (by clear * - m0 hs3002685; omega)
  have l3002694 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs3002685; omega) (by clear * - hs3002685; omega)
  have A3002696 := loc2t (s 7 + q)
  have w3002697 := Wc (s 7) (s 7 + q) (by ring)
  have w3002698 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3002699 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_16_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002696 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3002685; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3002698 hR; omega); (next => clear * - j7 g7 w3002698 hR; omega); (next => clear * - j8 p8 g8 w3002697 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3002698 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3002697 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w3002697 w3002698 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p1 g1 g7 w3002697 w3002698 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3002684 l3002687 w3002697 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3002684 l3002687 w3002697 hR; omega)
  clear A3002696
  rcases hs3002699 with hs3002699 | hs3002699
  ·
    have l3002700 := L0 (1) (s 7 + q) (by clear * - hs3002699; omega) (by clear * - hs3002699; omega)
    have l3002701 := L0 (1) (s 7 + q - 1) (by clear * - hs3002699; omega) (by clear * - hs3002699; omega)
    have A3002702 := loc2t (s 2 + q)
    have w3002703 := Wc (s 2) (s 2 + q) (by ring)
    have w3002704 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3002705 : s 2 + q = (s 4 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002702 (by clear * - m1 hs3002685 hs3002699; omega) (by clear * - hq1 m2 hs3002685; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j8 j9 p1 p2 p8 p9 p0 g1 g8 g9 w3002684 l3002687 w3002697 l3002700 w3002703 w3002704 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w3002683 l3002686 w3002704 hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w3002683 l3002686 w3002704 hR; omega); (next => clear * - j1 j6 p1 p2 p6 p7 g1 g6 w3002698 l3002701 w3002704 hR; omega); (next => clear * - j1 j6 p1 p2 p6 p7 g1 g6 w3002698 l3002701 w3002704 hR; omega); (next => clear * - j1 j8 j9 p1 p2 p8 p9 p0 g1 g8 g9 w3002684 l3002687 w3002697 l3002700 w3002703 w3002704 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3002684 l3002687 w3002703 hR; omega); (next => clear * - j1 j7 p1 p2 g1 g7 w3002698 l3002701 w3002704 hR; omega); (next => clear * - j1 j7 p1 p2 g1 g7 w3002698 l3002701 w3002704 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3002697 l3002700 w3002704 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3002697 l3002700 w3002704 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3002704 hR; omega)
    clear A3002702
    have l3002706 := L4 (0) (s 2 + q) (by clear * - hs3002705; omega) (by clear * - m4 hs3002705; omega)
    have l3002707 := L3 (0) (s 2 + q - 1) (by clear * - m1 hs3002685 hs3002699; omega) (by clear * - hs3002705; omega)
    have A3002708 := loc2t (s 1 + q)
    have w3002709 := Wc (s 1) (s 1 + q) (by ring)
    have w3002710 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3002711 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 hs3002685 hs3002705; omega
    clear A3002708
    have l3002712 := L3 (0) (s 1 + q) (by clear * - hs3002711; omega) (by clear * - hs3002711; omega)
    have l3002713 := L3 (0) (s 1 + q - 1) (by clear * - hs3002711; omega) (by clear * - hs3002711; omega)
    have A3002714 := loc2t (s 3 + q)
    have w3002715 := Wc (s 3) (s 3 + q) (by ring)
    have w3002716 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3002717 : s 3 + q = (s 6 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002714 (by clear * - m2 hs3002705; omega) (by clear * - m4 m5 m6 hs3002685 hs3002699 hs3002711; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 p4 g4 w3002715 hR; omega); (next => clear * - j1 j6 p1 p2 p6 p7 g1 g6 w3002698 l3002701 w3002704 l3002707 w3002715 hR; omega); (next => clear * - j1 j6 p1 p2 p6 p7 g1 g6 w3002698 l3002701 w3002704 l3002707 w3002715 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p3 p5 p6 g5 g6 w3002703 l3002706 w3002716 hR; omega); (next => clear * - j5 j6 p3 p5 p6 g5 g6 w3002703 l3002706 w3002716 hR; omega); (next => clear * - j1 j5 j6 p1 p2 p3 p5 p6 p7 g1 g5 g6 w3002698 l3002701 w3002703 w3002704 l3002706 l3002707 w3002715 w3002716 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3002697 l3002700 w3002704 l3002707 w3002715 hR; omega); (next => clear * - j1 j5 j6 p1 p2 p3 p5 p6 p7 g1 g5 g6 w3002698 l3002701 w3002703 w3002704 l3002706 l3002707 w3002715 w3002716 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3002704 l3002707 w3002715 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3002704 l3002707 w3002715 hR; omega)
    clear A3002714
    have l3002718 := L6 (0) (s 3 + q) (by clear * - hs3002717; omega) (by clear * - m6 hs3002717; omega)
    have l3002719 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs3002717; omega) (by clear * - hs3002717; omega)
    have A3002720 := loc2t (s 4 + q)
    have w3002721 := Wc (s 4) (s 4 + q) (by ring)
    have w3002722 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002720 (by clear * - hA m6 hs3002685 hs3002699 hs3002711 hs3002717; omega) (by clear * - m4 m5 m6 hs3002699; omega); clear * - j5 j6 p5 p6 p7 g5 g6 w3002698 l3002701 w3002721 hR; omega)
  ·
    have l3002723 := L1 (1) (s 7 + q) (by clear * - hs3002699; omega) (by clear * - hs3002699; omega)
    have l3002724 := L1 (1) (s 7 + q - 1) (by clear * - hs3002699; omega) (by clear * - hs3002699; omega)
    have A3002725 := loc2t (s 8 + q)
    have w3002726 := Wc (s 8) (s 8 + q) (by ring)
    have w3002727 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs3002728 : s 8 + q = (s 2 + 1 * K) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002725 (by clear * - m7 hs3002699; omega) (by clear * - m8 m9 hlast hs3002685; omega); rcases hR with hR | hR | hR; (next => clear * - j7 j8 p8 g7 g8 w3002698 l3002724 w3002726 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3002684 l3002687 w3002727 hR; omega)
    clear A3002725
    have l3002729 := L2 (1) (s 8 + q) (by clear * - hs3002728; omega) (by clear * - m2 hs3002728; omega)
    have l3002730 := L1 (1) (s 8 + q - 1) (by clear * - m7 hs3002699; omega) (by clear * - hs3002728; omega)
    have A3002731 := loc2t (s 2 + q)
    have w3002732 := Wc (s 2) (s 2 + q) (by ring)
    have w3002733 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3002734 : s 2 + q = (s 4 + 0 * K) := by have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002731 (by clear * - m0 hs3002685 hs3002699; omega) (by clear * - hq1 hs3002728; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 j9 p2 p8 p9 p0 g7 g8 g9 w3002684 l3002687 w3002698 l3002724 w3002732 w3002733 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w3002683 l3002686 w3002733 hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w3002683 l3002686 w3002733 hR; omega); (next => clear * - j7 j8 j9 p2 p8 p9 p0 g7 g8 g9 w3002684 l3002687 w3002698 l3002724 w3002732 w3002733 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 g0 g1 g6 w3002684 l3002687 w3002732 w3002733 hR; omega); (next => clear * - j0 j1 j7 p1 p7 g0 g1 g7 w3002684 l3002687 w3002697 l3002723 w3002732 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3002684 l3002687 w3002732 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3002684 l3002687 w3002732 hR; omega)
    clear A3002731
    have l3002735 := L4 (0) (s 2 + q) (by clear * - hs3002734; omega) (by clear * - m4 hs3002734; omega)
    have l3002736 := L3 (0) (s 2 + q - 1) (by clear * - m0 hs3002685 hs3002699; omega) (by clear * - hs3002734; omega)
    have A3002737 := loc2t (s 1 + q)
    have w3002738 := Wc (s 1) (s 1 + q) (by ring)
    have w3002739 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3002740 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 hs3002685 hs3002699 hs3002734; omega
    clear A3002737
    have l3002741 := L3 (0) (s 1 + q) (by clear * - hs3002740; omega) (by clear * - hs3002740; omega)
    have l3002742 := L3 (0) (s 1 + q - 1) (by clear * - hs3002740; omega) (by clear * - hs3002740; omega)
    have A3002743 := loc2t (s 4 + q)
    have w3002744 := Wc (s 4) (s 4 + q) (by ring)
    have w3002745 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3002746 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002743 (by clear * - hA m0 m8 m9 hlast hs3002699 hs3002728 hs3002734; omega) (by clear * - m4 m5 m6 hs3002699; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 p2 p4 p8 g7 g8 w3002698 l3002724 w3002733 l3002736 w3002745 hR; omega); (next => clear * - j7 j8 p2 p4 p8 g7 g8 w3002698 l3002724 w3002733 l3002736 w3002745 hR; omega); (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w3002733 l3002736 w3002745 hR; omega); (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w3002733 l3002736 w3002745 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w3002683 l3002686 w3002744 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w3002683 l3002686 w3002744 hR; omega)
    clear A3002743
    have l3002747 := L0 (1) (s 4 + q) (by clear * - hs3002746; omega) (by clear * - hs3002746; omega)
    have l3002748 := L0 (1) (s 4 + q - 1) (by clear * - hs3002746; omega) (by clear * - hs3002746; omega)
    have A3002749 := loc2t (s 3 + q)
    have w3002750 := Wc (s 3) (s 3 + q) (by ring)
    have w3002751 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3002752 : s 3 + q = (s 5 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002749 (by clear * - m2 hs3002734; omega) (by clear * - hq1 hs3002685; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 p4 g4 w3002750 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p2 p3 p8 p9 p0 g7 g8 g9 w3002684 l3002687 w3002698 l3002724 w3002733 l3002736 w3002750 w3002751 hR; omega); (next => clear * - j5 j7 j8 j9 p2 p3 p5 p8 p9 p0 g5 g7 g8 g9 w3002683 w3002684 l3002686 l3002687 w3002698 l3002724 w3002733 l3002736 w3002744 l3002747 w3002751 hR; omega); (next => clear * - j5 j6 p3 p5 p6 g5 g6 w3002732 l3002735 w3002751 hR; omega); (next => clear * - j5 j6 p3 p5 p6 g5 g6 w3002732 l3002735 w3002751 hR; omega); (next => clear * - j8 j9 p3 p8 p9 p0 g8 g9 w3002684 l3002687 w3002751 hR; omega); (next => clear * - j4 j8 p3 p4 p8 g4 g8 w3002732 l3002735 w3002750 w3002751 hR; omega); (next => clear * - j7 j8 p2 p8 g7 g8 w3002698 l3002724 w3002733 l3002736 w3002750 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3002733 l3002736 w3002750 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3002733 l3002736 w3002750 hR; omega)
    clear A3002749
    have l3002753 := L5 (0) (s 3 + q) (by clear * - hs3002752; omega) (by clear * - m5 hs3002752; omega)
    have l3002754 := L4 (0) (s 3 + q - 1) (by clear * - m2 hs3002734; omega) (by clear * - hs3002752; omega)
    have A3002755 := loc2t (s 9 + q)
    have w3002756 := Wc (s 9) (s 9 + q) (by ring)
    have w3002757 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs3002758 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by clear * - m8 m9 hlast hs3002685 hs3002728; omega
    clear A3002755
    have l3002759 := L2 (1) (s 9 + q) (by clear * - hs3002758; omega) (by clear * - hs3002758; omega)
    have l3002760 := L2 (1) (s 9 + q - 1) (by clear * - hs3002758; omega) (by clear * - hs3002758; omega)
    have A3002761 := loc2u (s 0 - q)
    have w3002762 := Wc (s 0 - q) (s 0) (by ring)
    have w3002763 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002761 (by clear * - m5 m6 m7 m8 m9 hlast hs3002752; omega) (by clear * - hs3002746; omega); clear * - j0 j1 p1 p2 g0 g1 w3002733 l3002736 w3002763 hR; omega)

theorem sub3002688 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3002685 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3002683 := Wc (s 0) (s 0 + q) (by ring)
  have w3002684 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3002686 := L3 (0) (s 0 + q) (by clear * - hs3002685; omega) (by clear * - m3 hs3002685; omega)
  have l3002687 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3002685; omega) (by clear * - hs3002685; omega)
  have A3002689 := loc2u (s 3 - q)
  have w3002690 := Wc (s 3 - q) (s 3) (by ring)
  have w3002691 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs3002692 : s 3 - q = (s 0 + 0 * K) := by clear * - hs3002685; omega
  clear A3002689
  have l3002693 := L0 (0) (s 3 - q) (by clear * - hs3002685; omega) (by clear * - m0 hs3002685; omega)
  have l3002694 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs3002685; omega) (by clear * - hs3002685; omega)
  exact sub3002695 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3002685 hs3002692

theorem sub3002681 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3002682 := loc2t (s 0 + q)
  have w3002683 := Wc (s 0) (s 0 + q) (by ring)
  have w3002684 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3002685 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002682 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g8 g9 w3002684 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g8 g9 w3002683 w3002684 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3002684 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3002684 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g8 g9 w3002683 w3002684 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k5 k6 p4 p5 p6 p7 p8 p9 p0 g4 g7 g8 g9 w3002683 w3002684 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w3002683 w3002684 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k5 k6 p5 p6 p7 p8 p9 p0 g7 g8 g9 w3002683 w3002684 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 j9 k6 p6 p7 p8 p9 p0 g7 g8 g9 w3002683 w3002684 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3002684 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3002683 w3002684 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3002684 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3002683 w3002684 hR; omega); (next => clear * - j9 p9 p0 g9 w3002684 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g8 g9 w3002683 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g7 g8 g9 w3002683 hR; omega)
  clear A3002682
  rcases hs3002685 with hs3002685 | hs3002685 | hs3002685
  ·
    have l3002686 := L3 (0) (s 0 + q) (by clear * - hs3002685; omega) (by clear * - m3 hs3002685; omega)
    have l3002687 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3002685; omega) (by clear * - hs3002685; omega)
    exact sub3002688 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3002685
  ·
    have l3002764 := L5 (0) (s 0 + q) (by clear * - hs3002685; omega) (by clear * - m5 hs3002685; omega)
    have l3002765 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3002685; omega) (by clear * - hs3002685; omega)
    have A3002766 := loc2u (s 0 - q)
    have w3002767 := Wc (s 0 - q) (s 0) (by ring)
    have w3002768 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002766 (by clear * - hq1 hs3002685; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j6 j7 j8 j9 k6 p6 p7 p8 p9 p0 g7 g8 g9 w3002683 l3002764 w3002768 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3002683 l3002764 w3002767 w3002768 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3002683 l3002764 w3002768 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3002683 l3002764 w3002768 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3002768 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3002767 w3002768 hR; omega); (next => clear * - j9 p9 p0 g9 w3002768 hR; omega); (next => clear * - j9 p9 p0 g9 w3002768 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k6 p6 p7 p8 p9 p0 g7 g8 g9 w3002683 l3002764 w3002767 hR; omega))
  ·
    have l3002769 := L6 (0) (s 0 + q) (by clear * - hs3002685; omega) (by clear * - m6 hs3002685; omega)
    have l3002770 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3002685; omega) (by clear * - hs3002685; omega)
    have A3002771 := loc2t (s 1 + q)
    have w3002772 := Wc (s 1) (s 1 + q) (by ring)
    have w3002773 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3002774 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002771 (by clear * - m0 hs3002685; omega) (by clear * - hq1 m1 m2 m3 m4 m5 hs3002685; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3002683 l3002769 w3002772 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3002683 l3002769 w3002772 hR; omega); (next => clear * - j1 j7 j8 p1 p7 p8 g1 g7 g8 w3002683 l3002769 w3002772 hR; omega); (next => clear * - j1 j7 j8 p1 p7 p8 g1 g7 g8 w3002683 l3002769 w3002772 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3002772 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3002772 hR; omega)
    clear A3002771
    have l3002775 := L6 (0) (s 1 + q) (by clear * - hs3002774; omega) (by clear * - hs3002774; omega)
    have l3002776 := L6 (0) (s 1 + q - 1) (by clear * - hs3002774; omega) (by clear * - hs3002774; omega)
    have A3002777 := loc2t (s 5 + q)
    have w3002778 := Wc (s 5) (s 5 + q) (by ring)
    have w3002779 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3002780 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002777 (by clear * - m1 m2 m3 m4 hs3002774; omega) (by clear * - hq1 m5 hs3002685; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j5 p1 g0 g1 g5 w3002684 l3002770 w3002772 l3002775 w3002779 hR; omega); (next => clear * - j0 j1 j5 p1 g0 g1 g5 w3002684 l3002770 w3002772 l3002775 w3002779 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3002684 l3002770 w3002778 hR; omega); (next => clear * - j5 j8 p8 g5 g8 w3002778 w3002779 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3002684 l3002770 w3002779 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3002684 l3002770 w3002779 hR; omega); (next => clear * - hR; omega)
    clear A3002777
    have l3002781 := L9 (0) (s 5 + q) (by clear * - hs3002780; omega) (by clear * - hs3002780; omega)
    have l3002782 := L9 (0) (s 5 + q - 1) (by clear * - hs3002780; omega) (by clear * - hs3002780; omega)
    have A3002783 := loc2t (s 6 + q)
    have w3002784 := Wc (s 6) (s 6 + q) (by ring)
    have w3002785 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002783 (by clear * - m5 hs3002780; omega) (by clear * - hq1 hs3002685; omega); clear * - j0 j1 p1 p0 g0 g1 w3002772 l3002775 w3002784 hR; omega)
theorem sub901 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A902 := loc2t (s 2 + q)
  have w903 := Wc (s 2) (s 2 + q) (by ring)
  have w904 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs905 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by have hR := rT_6_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A902 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w904 hR; omega); (next => clear * - j2 g2 w904 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j5 p5 g2 g5 w903 w904 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g6 g7 g8 g9 w904 hR; omega); (next => clear * - j2 j7 p7 g2 g7 w903 w904 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 g9 w904 hR; omega); (next => clear * - j2 j8 p8 g2 g8 w903 w904 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w904 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w904 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w904 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w904 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 p2 g2 w903 hR; omega); (next => clear * - j2 p2 g2 w903 hR; omega)
  clear A902
  rcases hs905 with hs905 | hs905 | hs905 | hs905 | hs905 | hs905
  ·
    have l906 := L3 (0) (s 2 + q) (by clear * - hs905; omega) (by clear * - hs905; omega)
    have l907 := L3 (0) (s 2 + q - 1) (by clear * - hs905; omega) (by clear * - hs905; omega)
    have A908 := loc2t (s 6 + q)
    have w909 := Wc (s 6) (s 6 + q) (by ring)
    have w910 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs911 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) := by have hR := rT_14_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A908 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m6 m7 m8 m9 hlast hs905; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w910 hR; omega); (next => clear * - j6 g6 w910 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w909 w910 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w909 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w909 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w909 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w909 w910 hR; omega); (next => clear * - j0 j7 j8 j9 p7 p8 p9 p0 g0 g7 g8 g9 w909 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w909 w910 hR; omega); (next => clear * - j0 j1 j2 j4 j5 j6 j7 j8 j9 k5 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g6 g7 g8 g9 w903 l906 w909 hR; omega); (next => clear * - j0 j1 j7 j8 j9 p1 p2 p7 p8 p9 p0 g0 g1 g7 g8 g9 w903 w904 l906 l907 w909 hR; omega); (next => clear * - j0 j1 j7 j8 j9 p1 p2 p7 p8 p9 p0 g0 g1 g7 g8 g9 w903 w904 l906 l907 w909 hR; omega); (next => clear * - j2 j6 g2 g6 w904 l907 w909 w910 hR; omega); (next => clear * - j0 j1 j4 j5 j6 j7 j8 j9 k5 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g7 g8 g9 w904 l907 w909 hR; omega)
    clear A908
    have l912 := L7 (0) (s 6 + q) (by clear * - hs911; omega) (by clear * - hs911; omega)
    have l913 := L7 (0) (s 6 + q - 1) (by clear * - hs911; omega) (by clear * - hs911; omega)
    have A914 := loc2t (s 3 + q)
    have w915 := Wc (s 3) (s 3 + q) (by ring)
    have w916 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs917 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A914 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 hs905 hs911; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 p4 g4 w915 hR; omega); (next => clear * - j4 p4 g4 w915 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p6 p8 p9 p0 g0 g1 g8 g9 w904 l907 w910 l913 w915 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p6 p8 p9 p0 g0 g1 g8 g9 w904 l907 w910 l913 w915 hR; omega); (next => clear * - j2 j6 p3 p6 g2 g6 w904 l907 w915 w916 hR; omega); (next => clear * - j0 j1 j4 j5 j6 j8 j9 k5 p1 p2 p4 p5 p6 p8 p9 p0 g1 g4 g6 g8 g9 w904 l907 w910 l913 w915 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 g9 w904 l907 w915 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p3 p8 p9 p0 g0 g1 g8 g9 w903 w904 l906 l907 w916 hR; omega)
    clear A914
    have l918 := L3 (0) (s 3 + q) (by clear * - hs917; omega) (by clear * - hs917; omega)
    have l919 := L3 (0) (s 3 + q - 1) (by clear * - hs917; omega) (by clear * - hs917; omega)
    have A920 := loc2t (s 0 + q)
    have w921 := Wc (s 0) (s 0 + q) (by ring)
    have w922 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A920 (by clear * - hA m4 m5 m8 m9 hlast hs911 hs917; omega) (by clear * - m0 m1 m2 hs917; omega); clear * - j0 j1 p1 p2 g0 g1 w904 l907 w922 hR; omega)
  ·
    have l923 := L4 (0) (s 2 + q) (by clear * - hs905; omega) (by clear * - m4 hs905; omega)
    have l924 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs905; omega) (by clear * - hs905; omega)
    have A925 := loc2t (s 6 + q)
    have w926 := Wc (s 6) (s 6 + q) (by ring)
    have w927 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_14_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A925 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m6 m7 m8 m9 hlast hs905; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w927 hR; omega); (next => clear * - j6 g6 w927 hR; omega); (next => clear * - j0 j1 j3 j5 j8 j9 k3 p1 p2 p3 p5 p6 p8 p9 p0 g1 g5 g8 g9 w903 w904 l923 l924 w927 hR; omega); (next => clear * - j6 j8 p8 g6 g8 w926 w927 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w926 hR; omega); (next => clear * - j0 j1 j3 j5 j9 k3 p1 p2 p3 p5 p6 p9 p0 g1 g5 g9 w903 w904 l923 l924 w927 hR; omega); (next => clear * - j0 j1 j3 j5 k3 p1 p2 p3 p5 p6 p0 g1 g5 w903 w904 l923 l924 w927 hR; omega); (next => clear * - j0 j1 j3 j5 k3 p1 p2 p3 p5 p6 p0 g1 g5 w903 w904 l923 l924 w927 hR; omega); (next => clear * - j0 j7 j8 j9 p7 p8 p9 p0 g0 g7 g8 g9 w926 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w926 w927 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g6 g7 g8 g9 w926 hR; omega); (next => clear * - j0 j1 j3 j7 j8 j9 k3 p1 p2 p3 p7 p8 p9 p0 g1 g7 g8 g9 w904 l924 w926 hR; omega); (next => clear * - j0 j1 j3 j7 j8 j9 k3 p1 p2 p3 p7 p8 p9 p0 g1 g7 g8 g9 w904 l924 w926 hR; omega); (next => clear * - j2 j6 g2 g6 w904 l924 w926 w927 hR; omega); (next => clear * - j0 j1 j4 j5 j6 j7 j8 j9 k5 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g7 g8 g9 w904 l924 w926 hR; omega))
  ·
    have l928 := L4 (0) (s 2 + q) (by clear * - hs905; omega) (by clear * - hs905; omega)
    have l929 := L4 (0) (s 2 + q - 1) (by clear * - hs905; omega) (by clear * - hs905; omega)
    have A930 := loc2t (s 0 + q)
    have w931 := Wc (s 0) (s 0 + q) (by ring)
    have w932 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_2_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A930 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 hs905; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j4 k3 p3 p4 g2 g4 w904 l929 w932 hR; omega); (next => clear * - j0 j2 j3 j4 k3 p3 p4 g2 g4 w904 l929 w932 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w932 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w932 hR; omega); (next => clear * - j0 j1 j3 j4 k3 p1 p2 p3 p4 g1 g4 w904 l929 w932 hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w904 l929 w931 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w903 w904 l928 l929 w932 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w903 w904 l928 l929 w932 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w904 l929 w932 hR; omega))
  ·
    have l933 := L5 (0) (s 2 + q) (by clear * - hs905; omega) (by clear * - hs905; omega)
    have l934 := L5 (0) (s 2 + q - 1) (by clear * - hs905; omega) (by clear * - hs905; omega)
    have A935 := loc2t (s 6 + q)
    have w936 := Wc (s 6) (s 6 + q) (by ring)
    have w937 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_14_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A935 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m6 m7 m8 m9 hlast hs905; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w937 hR; omega); (next => clear * - j6 g6 w937 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p6 p8 p9 p0 g0 g1 g8 g9 w904 l934 w937 hR; omega); (next => clear * - j6 j8 p8 g6 g8 w936 w937 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w936 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p6 p9 p0 g0 g1 g9 w904 l934 w937 hR; omega); (next => clear * - j0 j1 p1 p2 p6 p0 g0 g1 w904 l934 w937 hR; omega); (next => clear * - j0 j1 p1 p2 p6 p0 g0 g1 w904 l934 w937 hR; omega); (next => clear * - j0 j7 j8 j9 p7 p8 p9 p0 g0 g7 g8 g9 w936 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w936 w937 hR; omega); (next => clear * - j2 j6 p2 p6 g2 g6 w903 l933 w936 hR; omega); (next => clear * - j0 j1 j7 j8 j9 p1 p2 p7 p8 p9 p0 g0 g1 g7 g8 g9 w903 w904 l933 l934 w936 hR; omega); (next => clear * - j0 j1 j7 j8 j9 p1 p2 p7 p8 p9 p0 g0 g1 g7 g8 g9 w903 w904 l933 l934 w936 hR; omega); (next => clear * - j3 j6 p3 p6 g3 g6 w903 l933 w936 hR; omega); (next => clear * - j3 j6 p3 p6 g3 g6 w903 l933 w936 hR; omega); (next => clear * - j0 j1 j5 j7 j8 j9 k5 p1 p2 p5 p7 p8 p9 p0 g1 g7 g8 g9 w904 l934 w936 hR; omega); (next => clear * - j0 j1 j7 j8 j9 p1 p2 p6 p7 p8 p9 p0 g0 g1 g7 g8 g9 w904 l934 w936 w937 hR; omega); (next => clear * - j6 p6 g6 w936 hR; omega); (next => clear * - j6 p6 g6 w936 hR; omega))
  ·
    have l938 := L6 (0) (s 2 + q) (by clear * - hs905; omega) (by clear * - m6 hs905; omega)
    have l939 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs905; omega) (by clear * - hs905; omega)
    have A940 := loc2t (s 0 + q)
    have w941 := Wc (s 0) (s 0 + q) (by ring)
    have w942 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs943 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_2_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A940 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 hs905; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j4 j5 j7 j8 j9 k3 k5 p1 p2 p3 p4 p5 p7 p8 p9 p0 g1 g4 g7 g8 g9 w903 w904 l938 l939 w942 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j7 j8 j9 k3 k5 p1 p2 p3 p4 p5 p7 p8 p9 p0 g1 g4 g7 g8 g9 w903 w904 l938 l939 w942 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w942 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w942 hR; omega); (next => clear * - j0 j7 j8 j9 p7 p8 p9 p0 g0 g7 g8 g9 w903 l938 w941 hR; omega); (next => clear * - j0 j3 j7 j8 j9 k3 p3 p7 p8 p9 p0 g7 g8 g9 w903 l938 w941 hR; omega); (next => clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 g1 g4 w904 l939 w942 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w941 w942 hR; omega); (next => clear * - j0 j3 j4 j7 j8 j9 k3 p3 p4 p7 p8 p9 p0 g4 g7 g8 g9 w903 l938 w941 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w904 l939 w942 hR; omega)
    clear A940
    have l944 := L5 (0) (s 0 + q) (by clear * - hs943; omega) (by clear * - m0 m1 hs905; omega)
    have l945 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs943; omega) (by clear * - hs943; omega)
    have A946 := loc2t (s 1 + q)
    have w947 := Wc (s 1) (s 1 + q) (by ring)
    have w948 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs949 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs905 hs943; omega
    clear A946
    have l950 := L5 (0) (s 1 + q) (by clear * - hs949; omega) (by clear * - hs949; omega)
    have l951 := L5 (0) (s 1 + q - 1) (by clear * - hs949; omega) (by clear * - hs949; omega)
    have A952 := loc2t (s 3 + q)
    have w953 := Wc (s 3) (s 3 + q) (by ring)
    have w954 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A952 (by clear * - m2 hs905; omega) (by clear * - hq1 m3 m4 hs943; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j4 j5 j7 j8 j9 k5 p1 p2 p4 p5 p7 p8 p9 p0 g1 g4 g7 g8 g9 w904 l939 w953 hR; omega); (next => clear * - j4 j8 j9 p4 p8 p9 p0 g4 g8 g9 w942 l945 w953 hR; omega); (next => clear * - j4 j8 j9 p4 p8 p9 p0 g4 g8 g9 w942 l945 w953 hR; omega); (next => clear * - j0 j1 j4 j5 j9 k5 p1 p2 p4 p5 p9 p0 g1 g4 g9 w904 l939 w953 hR; omega); (next => clear * - j7 j8 p3 p7 p8 g7 g8 w903 l938 w954 hR; omega); (next => clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 p0 g1 g4 w904 l939 w953 hR; omega); (next => clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 p0 g1 g4 w904 l939 w953 hR; omega))
  ·
    have l955 := L0 (1) (s 2 + q) (by clear * - hs905; omega) (by clear * - hs905; omega)
    have l956 := L0 (1) (s 2 + q - 1) (by clear * - hs905; omega) (by clear * - hs905; omega)
    have A957 := loc2t (s 6 + q)
    have w958 := Wc (s 6) (s 6 + q) (by ring)
    have w959 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A957 (by clear * - m2 m3 m4 m5 hs905; omega) (by clear * - hq1 m6 m7 m8 m9 hlast hs905; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j7 j8 j9 p7 p8 p9 p0 g0 g7 g8 g9 w958 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w958 w959 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g6 g7 g8 g9 w958 hR; omega))
theorem sub1004411 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1004384 : s 9 + q = (s 2 + 1 * K))
    (hs1004408 : s 2 - q = (s 9 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1004382 := Wc (s 9) (s 9 + q) (by ring)
  have w1004383 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1004402 := L2 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - m2 hs1004384; omega)
  have l1004403 := L1 (1) (s 9 + q - 1) (by clear * - m1 hs1004384; omega) (by clear * - hs1004384; omega)
  have w1004406 := Wc (s 2 - q) (s 2) (by ring)
  have w1004407 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1004409 := L9 (-1) (s 2 - q) (by clear * - hs1004384; omega) (by clear * - m9 hlast hs1004408; omega)
  have l1004410 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hs1004384; omega) (by clear * - hs1004384; omega)
  have A1004412 := loc2t (s 6 + q)
  have w1004413 := Wc (s 6) (s 6 + q) (by ring)
  have w1004414 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1004415 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_14_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004412 (by clear * - hq1 hq2; omega) (by clear * - m6 m7 m8 hs1004384; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w1004414 hR; omega); (next => clear * - j6 g6 w1004414 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w1004413 w1004414 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1004413 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 p0 g0 g6 w1004413 w1004414 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1004413 w1004414 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1004383 l1004403 w1004413 hR; omega)
  clear A1004412
  rcases hs1004415 with hs1004415 | hs1004415 | hs1004415 | hs1004415
  ·
    have l1004416 := L7 (0) (s 6 + q) (by clear * - hs1004415; omega) (by clear * - hs1004415; omega)
    have l1004417 := L7 (0) (s 6 + q - 1) (by clear * - hs1004415; omega) (by clear * - hs1004415; omega)
    have A1004418 := loc2t (s 2 + q)
    have w1004419 := Wc (s 2) (s 2 + q) (by ring)
    have w1004420 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1004421 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004418 (by clear * - hA m0 m1 m8 m9 hlast hs1004384 hs1004415; omega) (by clear * - m2 m3 m4 m5 hs1004415; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j3 j4 j5 j6 k3 k5 p1 p2 p3 p4 p5 p6 p0 g1 g4 g6 w1004382 l1004402 w1004419 w1004420 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p0 g0 g1 g6 w1004382 l1004402 w1004414 l1004417 w1004419 w1004420 hR; omega); (next => clear * - hR; omega)
    clear A1004418
    have l1004422 := L7 (0) (s 2 + q) (by clear * - hs1004421; omega) (by clear * - hs1004421; omega)
    have l1004423 := L7 (0) (s 2 + q - 1) (by clear * - hs1004421; omega) (by clear * - hs1004421; omega)
    have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004402 w1004419 w1004420 l1004422 l1004423; omega
    have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p0 g1 w1004382 l1004402 w1004419 w1004420 l1004422 l1004423; omega
    have e2 : v 2 = 1 := by clear * - j2 g2 w1004419 w1004420 l1004422 l1004423; omega
    have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p0 g1 g3 w1004382 l1004402 w1004419 w1004420 l1004422 l1004423; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j3 j4 j5 j6 k3 k5 p1 p2 p3 p4 p5 p6 p0 g1 g4 g6 w1004382 l1004402 w1004413 l1004416 w1004419 w1004420 l1004422 l1004423; omega
    have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p0 g1 g5 w1004382 l1004402 w1004419 w1004420 l1004422 l1004423; omega
    have e6 : v 6 = 1 := by clear * - j6 g6 w1004413 w1004414 l1004416 l1004417; omega
    have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p0 g1 g7 w1004382 l1004402 w1004419 w1004420 l1004422 l1004423; omega
    have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p0 g1 g8 w1004382 l1004402 w1004419 w1004420 l1004422 l1004423; omega
    have e9 : v 9 = 2 := by clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 w1004382 w1004383 l1004402 l1004403 w1004419 w1004420 l1004422 l1004423; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
  ·
    have l1004424 := L9 (0) (s 6 + q) (by clear * - hs1004415; omega) (by clear * - m9 hlast hs1004415; omega)
    have l1004425 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1004415; omega) (by clear * - hs1004415; omega)
    have A1004426 := loc2t (s 2 + q)
    have w1004427 := Wc (s 2) (s 2 + q) (by ring)
    have w1004428 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1004429 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004426 (by clear * - hA m6 m7 m8 hs1004408 hs1004415; omega) (by clear * - hq1 hs1004408; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004413 l1004424 w1004428 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004413 l1004424 w1004428 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p0 g0 g1 g8 w1004382 l1004402 w1004427 w1004428 hR; omega); (next => clear * - hR; omega)
    clear A1004426
    rcases hs1004429 with hs1004429 | hs1004429
    ·
      have l1004430 := L7 (0) (s 2 + q) (by clear * - hs1004429; omega) (by clear * - hs1004429; omega)
      have l1004431 := L7 (0) (s 2 + q - 1) (by clear * - hs1004429; omega) (by clear * - hs1004429; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004402 w1004427 w1004428 l1004430 l1004431; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p0 g1 w1004382 l1004402 w1004427 w1004428 l1004430 l1004431; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004427 w1004428 l1004430 l1004431; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p0 g1 g3 w1004382 l1004402 w1004427 w1004428 l1004430 l1004431; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j3 j4 j5 j6 j7 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g6 w1004382 l1004402 w1004427 w1004428 l1004430 l1004431; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p0 g1 g5 w1004382 l1004402 w1004427 w1004428 l1004430 l1004431; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j3 j4 j5 j6 j7 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g6 w1004382 l1004402 w1004427 w1004428 l1004430 l1004431; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p0 g1 g7 w1004382 l1004402 w1004427 w1004428 l1004430 l1004431; omega
      have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p0 g1 g8 w1004382 l1004402 w1004427 w1004428 l1004430 l1004431; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 w1004382 w1004383 l1004402 l1004403 w1004427 w1004428 l1004430 l1004431; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
    ·
      have l1004432 := L8 (0) (s 2 + q) (by clear * - hs1004429; omega) (by clear * - hs1004429; omega)
      have l1004433 := L8 (0) (s 2 + q - 1) (by clear * - hs1004429; omega) (by clear * - hs1004429; omega)
      have A1004434 := loc2t (s 3 + q)
      have w1004435 := Wc (s 3) (s 3 + q) (by ring)
      have w1004436 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1004437 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - m2 m3 m4 m5 hs1004415 hs1004429; omega
      clear A1004434
      have l1004438 := L8 (0) (s 3 + q) (by clear * - hs1004437; omega) (by clear * - hs1004437; omega)
      have l1004439 := L8 (0) (s 3 + q - 1) (by clear * - hs1004437; omega) (by clear * - hs1004437; omega)
      have A1004440 := loc2t (s 4 + q)
      have w1004441 := Wc (s 4) (s 4 + q) (by ring)
      have w1004442 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1004443 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - m2 m3 m4 m5 hs1004415 hs1004429; omega
      clear A1004440
      have l1004444 := L8 (0) (s 4 + q) (by clear * - hs1004443; omega) (by clear * - hs1004443; omega)
      have l1004445 := L8 (0) (s 4 + q - 1) (by clear * - hs1004443; omega) (by clear * - hs1004443; omega)
      have A1004446 := loc2t (s 5 + q)
      have w1004447 := Wc (s 5) (s 5 + q) (by ring)
      have w1004448 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1004449 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by clear * - m2 m3 m4 m5 hs1004415 hs1004429; omega
      clear A1004446
      have l1004450 := L8 (0) (s 5 + q) (by clear * - hs1004449; omega) (by clear * - hs1004449; omega)
      have l1004451 := L8 (0) (s 5 + q - 1) (by clear * - hs1004449; omega) (by clear * - hs1004449; omega)
      have A1004452 := loc2u (s 4 - q)
      have w1004453 := Wc (s 4 - q) (s 4) (by ring)
      have w1004454 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs1004455 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by have hR := rU_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004452 (by clear * - m2 m3 hs1004384; omega) (by clear * - m4 m5 m6 m7 hs1004429; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 p1 p3 p4 p9 p0 g0 g1 g3 w1004383 l1004403 w1004427 l1004432 w1004454 hR; omega); (next => clear * - j0 j1 j3 p1 p3 p4 p9 p0 g0 g1 g3 w1004383 l1004403 w1004427 l1004432 w1004454 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j3 j4 k3 p1 p3 p4 p0 g1 g4 w1004382 l1004402 w1004453 hR; omega); (next => clear * - j0 j1 j4 p1 p4 p0 g0 g1 g4 w1004382 l1004402 w1004427 l1004432 w1004435 l1004438 w1004453 hR; omega)
      clear A1004452
      have l1004456 := L0 (0) (s 4 - q) (by clear * - hs1004455; omega) (by clear * - hs1004455; omega)
      have l1004457 := L0 (0) (s 4 - q - 1) (by clear * - hs1004455; omega) (by clear * - hs1004455; omega)
      have A1004458 := loc2u (s 6 - q)
      have w1004459 := Wc (s 6 - q) (s 6) (by ring)
      have w1004460 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      exfalso; (have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004458 (by clear * - m4 m5 hs1004455; omega) (by clear * - m6 m7 hs1004429; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j7 j8 p3 p4 p7 p8 g3 g7 g8 w1004427 l1004432 w1004454 l1004457 w1004459 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004413 l1004424 w1004459 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004413 l1004424 w1004459 hR; omega))
  ·
    have l1004461 := L9 (0) (s 6 + q) (by clear * - hs1004415; omega) (by clear * - hs1004415; omega)
    have l1004462 := L9 (0) (s 6 + q - 1) (by clear * - hs1004415; omega) (by clear * - hs1004415; omega)
    have A1004463 := loc2t (s 2 + q)
    have w1004464 := Wc (s 2) (s 2 + q) (by ring)
    have w1004465 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1004466 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_6_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004463 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1004384; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004402 w1004465 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004402 w1004465 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j3 j5 k3 p1 p2 p3 p5 p6 p0 g1 g5 w1004414 l1004462 w1004464 w1004465 hR; omega); (next => clear * - j0 j1 j3 j4 k3 p1 p2 p3 p4 p0 g1 g4 w1004382 l1004402 w1004465 hR; omega); (next => clear * - j0 j1 j3 j4 k3 p1 p2 p3 p4 p0 g1 g4 w1004382 l1004402 w1004465 hR; omega); (next => clear * - j0 j1 p1 p2 p6 p0 g0 g1 w1004414 l1004462 w1004465 hR; omega); (next => clear * - j0 j1 p1 p2 p6 p0 g0 g1 w1004414 l1004462 w1004465 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004413 l1004461 w1004465 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004413 l1004461 w1004465 hR; omega); (next => clear * - j0 j1 j6 j7 k7 p1 p2 p7 p0 g1 g6 w1004414 l1004462 w1004465 hR; omega); (next => clear * - j0 j1 j6 j7 k7 p1 p2 p7 p0 g1 g6 w1004414 l1004462 w1004465 hR; omega); (next => clear * - hR; omega)
    clear A1004463
    rcases hs1004466 with hs1004466 | hs1004466
    ·
      have l1004467 := L3 (0) (s 2 + q) (by clear * - hs1004466; omega) (by clear * - hs1004466; omega)
      have l1004468 := L3 (0) (s 2 + q - 1) (by clear * - hs1004466; omega) (by clear * - hs1004466; omega)
      have A1004469 := loc2t (s 4 + q)
      have w1004470 := Wc (s 4) (s 4 + q) (by ring)
      have w1004471 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004469 (by clear * - hA m4 m5 m6 m7 m8 hs1004408 hs1004466; omega) (by clear * - m4 m5 hs1004415; omega); clear * - j0 j1 p1 p2 p4 p0 g0 g1 w1004465 l1004468 w1004471 hR; omega)
    ·
      have l1004472 := L8 (0) (s 2 + q) (by clear * - hs1004466; omega) (by clear * - hs1004466; omega)
      have l1004473 := L8 (0) (s 2 + q - 1) (by clear * - hs1004466; omega) (by clear * - hs1004466; omega)
      have A1004474 := loc2t (s 3 + q)
      have w1004475 := Wc (s 3) (s 3 + q) (by ring)
      have w1004476 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1004477 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004474 (by clear * - m2 hs1004466; omega) (by clear * - m3 m4 m5 hs1004415; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j3 p1 p3 p9 p0 g0 g1 g3 w1004383 l1004403 w1004464 l1004472 w1004475 hR; omega); (next => clear * - j0 j1 j3 p1 p3 p9 p0 g0 g1 g3 w1004383 l1004403 w1004464 l1004472 w1004475 hR; omega)
      clear A1004474
      have l1004478 := L8 (0) (s 3 + q) (by clear * - hs1004477; omega) (by clear * - hs1004477; omega)
      have l1004479 := L8 (0) (s 3 + q - 1) (by clear * - hs1004477; omega) (by clear * - hs1004477; omega)
      have A1004480 := loc2t (s 4 + q)
      have w1004481 := Wc (s 4) (s 4 + q) (by ring)
      have w1004482 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1004483 : s 4 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004480 (by clear * - m2 m3 hs1004466; omega) (by clear * - m4 m5 hs1004415; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j5 p1 p5 p6 p9 p0 g0 g1 g5 w1004383 l1004403 w1004414 l1004462 w1004481 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j3 p1 p3 p4 p9 p0 g0 g1 g3 w1004383 l1004403 w1004464 l1004472 w1004482 hR; omega)
      clear A1004480
      have l1004484 := L9 (0) (s 4 + q) (by clear * - hs1004483; omega) (by clear * - m4 m5 hs1004415; omega)
      have l1004485 := L8 (0) (s 4 + q - 1) (by clear * - m2 m3 hs1004466; omega) (by clear * - hs1004483; omega)
      have A1004486 := loc2t (s 5 + q)
      have w1004487 := Wc (s 5) (s 5 + q) (by ring)
      have w1004488 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1004489 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m4 m5 hs1004415 hs1004483; omega
      clear A1004486
      have l1004490 := L9 (0) (s 5 + q) (by clear * - hs1004489; omega) (by clear * - hs1004489; omega)
      have l1004491 := L9 (0) (s 5 + q - 1) (by clear * - hs1004489; omega) (by clear * - hs1004489; omega)
      have A1004492 := loc2u (s 4 - q)
      have w1004493 := Wc (s 4 - q) (s 4) (by ring)
      have w1004494 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (have hR := rU_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004492 (by clear * - m2 m3 hs1004384; omega) (by clear * - m4 m5 m6 m7 hs1004466; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 p1 p3 p4 p9 p0 g0 g1 g3 w1004383 l1004403 w1004464 l1004472 w1004494 hR; omega); (next => clear * - j0 j1 j3 p1 p3 p4 p9 p0 g0 g1 g3 w1004383 l1004403 w1004464 l1004472 w1004494 hR; omega); (next => clear * - j0 j5 p5 p6 p0 g0 g5 w1004414 l1004462 w1004493 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004481 l1004484 w1004493 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004481 l1004484 w1004493 hR; omega))
  ·
    have l1004495 := L0 (1) (s 6 + q) (by clear * - hs1004415; omega) (by clear * - hs1004415; omega)
    have l1004496 := L0 (1) (s 6 + q - 1) (by clear * - hs1004415; omega) (by clear * - hs1004415; omega)
    have A1004497 := loc2u (s 9 - q)
    have w1004498 := Wc (s 9 - q) (s 9) (by ring)
    have w1004499 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs1004500 : s 9 - q = (s 4 + 0 * K) := by have hR := rU_26_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004497 (by clear * - hq1 hs1004384; omega) (by clear * - m9 hlast hs1004415; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j7 j8 p7 p8 p9 p0 g0 g7 g8 w1004382 l1004402 w1004413 l1004495 w1004499 hR; omega); (next => clear * - j0 j1 j3 p1 p3 p0 g0 g1 g3 w1004383 l1004403 w1004498 w1004499 hR; omega); (next => clear * - j0 j4 j5 j6 k5 p4 p5 p6 p0 g4 g6 w1004413 l1004495 w1004498 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 p7 p8 p9 p0 g0 g7 g8 w1004413 l1004495 w1004498 w1004499 hR; omega); (next => clear * - j0 j1 j5 p1 p5 p0 g0 g1 g5 w1004383 l1004403 w1004498 w1004499 hR; omega); (next => clear * - j0 j6 p6 p0 g0 g6 w1004413 l1004495 w1004498 hR; omega)
    clear A1004497
    have l1004501 := L4 (0) (s 9 - q) (by clear * - hs1004500; omega) (by clear * - m4 hs1004500; omega)
    have l1004502 := L3 (0) (s 9 - q - 1) (by clear * - m3 hs1004500; omega) (by clear * - hs1004500; omega)
    have A1004503 := loc2t (s 2 + q)
    have w1004504 := Wc (s 2) (s 2 + q) (by ring)
    have w1004505 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1004506 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004503 (by clear * - hA m4 m5 m6 m7 m8 hs1004408 hs1004500; omega) (by clear * - hq1 hs1004408; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004498 l1004501 w1004505 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004498 l1004501 w1004505 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p2 g1 g6 w1004414 l1004496 w1004505 hR; omega); (next => clear * - j1 j6 p1 p2 g1 g6 w1004414 l1004496 w1004505 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p0 g0 g1 g8 w1004382 l1004402 w1004504 w1004505 hR; omega); (next => clear * - j0 j7 j8 p7 p8 p0 g0 g7 g8 w1004382 l1004402 w1004413 l1004495 w1004504 hR; omega)
    clear A1004503
    rcases hs1004506 with hs1004506 | hs1004506 | hs1004506
    ·
      have l1004507 := L5 (0) (s 2 + q) (by clear * - hs1004506; omega) (by clear * - hs1004506; omega)
      have l1004508 := L5 (0) (s 2 + q - 1) (by clear * - hs1004506; omega) (by clear * - hs1004506; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004402 w1004504 w1004505 l1004507 l1004508; omega
      have e1 : v 1 = -1 := by clear * - j1 p1 p2 p6 g1 w1004414 l1004496 w1004505 l1004508; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004504 w1004505 l1004507 l1004508; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p0 g1 g3 w1004382 l1004402 w1004504 w1004505 l1004507 l1004508; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p0 g1 g4 w1004382 l1004402 w1004504 w1004505 l1004507 l1004508; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p0 g1 g5 w1004382 l1004402 w1004504 w1004505 l1004507 l1004508; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w1004413 w1004414 l1004495 l1004496; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p0 g1 g7 w1004382 l1004402 w1004504 w1004505 l1004507 l1004508; omega
      have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p0 g1 g8 w1004382 l1004402 w1004504 w1004505 l1004507 l1004508; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j6 j7 j8 j9 k1 p1 p6 p7 p8 p9 p0 g6 g7 g8 w1004382 w1004383 l1004402 l1004403 w1004413 l1004495 w1004504 l1004507; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
    ·
      have l1004509 := L6 (0) (s 2 + q) (by clear * - hs1004506; omega) (by clear * - m6 hs1004506; omega)
      have l1004510 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1004506; omega) (by clear * - hs1004506; omega)
      have A1004511 := loc2t (s 1 + q)
      have w1004512 := Wc (s 1) (s 1 + q) (by ring)
      have w1004513 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1004514 : s 1 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_9_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004511 (by clear * - hA hs1004384 hs1004415 hs1004500 hs1004506; omega) (by clear * - m1 hs1004506; omega); rcases hR with hR | hR | hR | hR; (next => clear * - j0 j1 p1 p0 g0 g1 w1004498 l1004501 w1004512 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004498 l1004501 w1004512 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1004511
      rcases hs1004514 with hs1004514 | hs1004514
      ·
        have l1004515 := L5 (0) (s 1 + q) (by clear * - hs1004514; omega) (by clear * - m1 hs1004506; omega)
        have l1004516 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs1004514; omega) (by clear * - hs1004514; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1004498 l1004501 w1004513 l1004516; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p1 p0 g1 w1004498 l1004501 w1004513 l1004516; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 p0 g2 g4 w1004498 l1004501 w1004513 l1004516; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w1004498 l1004501 w1004513 l1004516; omega
        have e4 : v 4 = 1 := by clear * - j0 j3 j4 k3 p1 p3 p4 p0 g4 w1004382 l1004402 w1004513 l1004516; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1004498 l1004501 w1004513 l1004516; omega
        have e6 : v 6 = 1 := by clear * - j6 g6 w1004413 w1004414 l1004495 l1004496; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w1004498 l1004501 w1004513 l1004516; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1004498 l1004501 w1004513 l1004516; omega
        have e9 : v 9 = 2 := by clear * - j0 j7 j8 j9 p1 p2 p6 p7 p8 p9 p0 g0 g7 g8 w1004383 l1004403 w1004413 w1004414 l1004495 l1004496 w1004498 l1004501 w1004505 l1004510 w1004513 l1004516; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
      ·
        have l1004517 := L5 (0) (s 1 + q) (by clear * - hs1004514; omega) (by clear * - hs1004514; omega)
        have l1004518 := L5 (0) (s 1 + q - 1) (by clear * - hs1004514; omega) (by clear * - hs1004514; omega)
        have A1004519 := loc2t (s 3 + q)
        have w1004520 := Wc (s 3) (s 3 + q) (by ring)
        have w1004521 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs1004522 : s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004519 (by clear * - m2 hs1004506; omega) (by clear * - m3 hs1004500; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1004499 l1004502 w1004520 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 p3 p7 p8 p0 g0 g7 g8 w1004382 l1004402 w1004413 l1004495 w1004521 hR; omega)
        clear A1004519
        rcases hs1004522 with hs1004522 | hs1004522 | hs1004522
        ·
          have l1004523 := L7 (0) (s 3 + q) (by clear * - hs1004522; omega) (by clear * - m7 hs1004522; omega)
          have l1004524 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs1004506; omega) (by clear * - hs1004522; omega)
          have A1004525 := loc2t (s 4 + q)
          have w1004526 := Wc (s 4) (s 4 + q) (by ring)
          have w1004527 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
          have hs1004528 : s 4 + q = (s 9 + 0 * K) := by clear * - hs1004500; omega
          clear A1004525
          have l1004529 := L9 (0) (s 4 + q) (by clear * - hs1004500; omega) (by clear * - m9 hlast hs1004500; omega)
          have l1004530 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs1004500; omega) (by clear * - hs1004500; omega)
          have A1004531 := loc2t (s 5 + q)
          have w1004532 := Wc (s 5) (s 5 + q) (by ring)
          have w1004533 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
          have hs1004534 : s 5 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004531 (by clear * - m4 hs1004500; omega) (by clear * - m5 hs1004415; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004505 l1004510 w1004532 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
          clear A1004531
          rcases hs1004534 with hs1004534 | hs1004534
          ·
            have l1004535 := L0 (1) (s 5 + q) (by clear * - hs1004534; omega) (by clear * - m5 hs1004415; omega)
            have l1004536 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs1004534; omega) (by clear * - hs1004534; omega)
            have A1004537 := loc2t (s 0 + q)
            have w1004538 := Wc (s 0) (s 0 + q) (by ring)
            have w1004539 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
            have hs1004540 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by have hR := rT_6_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004537 (by clear * - m9 hlast hs1004384; omega) (by clear * - hs1004415 hs1004514 hs1004534; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 g1 g4 w1004505 l1004510 w1004539 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w1004538 w1004539 hR; omega); (next => clear * - hR; omega)
            clear A1004537
            rcases hs1004540 with hs1004540 | hs1004540 | hs1004540
            ·
              have l1004541 := L2 (0) (s 0 + q) (by clear * - hs1004540; omega) (by clear * - hs1004540; omega)
              have l1004542 := L2 (0) (s 0 + q - 1) (by clear * - hs1004540; omega) (by clear * - hs1004540; omega)
              have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004382 l1004402 w1004538 l1004541; omega
              have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004382 l1004402 w1004538 l1004541; omega
              have e2 : v 2 = 1 := by clear * - j2 p6 g2 w1004414 l1004496 w1004505 l1004510 w1004538 l1004541; omega
              have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004382 l1004402 w1004538 l1004541; omega
              have e4 : v 4 = 1 := by clear * - j0 j1 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p0 g1 g4 w1004382 l1004402 w1004505 l1004510 w1004538 l1004541; omega
              have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004382 l1004402 w1004538 l1004541; omega
              have e6 : v 6 = 1 := by clear * - j6 g6 w1004413 w1004414 l1004495 l1004496; omega
              have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1004382 l1004402 w1004538 l1004541; omega
              have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004382 l1004402 w1004538 l1004541; omega
              have e9 : v 9 = 2 := by clear * - j0 j3 j8 j9 p2 p3 p6 p8 p9 p0 g0 g3 g8 w1004382 w1004383 l1004402 l1004403 w1004414 l1004496 w1004505 l1004510 w1004520 l1004523 w1004538 l1004541; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
            ·
              have l1004543 := L3 (0) (s 0 + q) (by clear * - hs1004540; omega) (by clear * - m3 hs1004540; omega)
              have l1004544 := L2 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1004384; omega) (by clear * - hs1004540; omega)
              have A1004545 := loc2u (s 0 - q)
              have w1004546 := Wc (s 0 - q) (s 0) (by ring)
              have w1004547 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
              have hs1004548 : s 0 - q = (s 5 - 1 * K) := by clear * - hs1004534; omega
              clear A1004545
              have l1004549 := L5 (-1) (s 0 - q) (by clear * - hs1004534; omega) (by clear * - hs1004415; omega)
              have l1004550 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs1004534; omega) (by clear * - hs1004534; omega)
              have A1004551 := loc2u (s 3 - q)
              have w1004552 := Wc (s 3 - q) (s 3) (by ring)
              have w1004553 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
              have hs1004554 : s 3 - q = (s 0 + 0 * K) := by clear * - hs1004540; omega
              clear A1004551
              have l1004555 := L0 (0) (s 3 - q) (by clear * - hs1004540; omega) (by clear * - m3 m4 hs1004514; omega)
              have l1004556 := L9 (-1) (s 3 - q - 1) (by clear * - m2 hs1004408; omega) (by clear * - hs1004540; omega)
              have A1004557 := loc2u (s 4 - q)
              have w1004558 := Wc (s 4 - q) (s 4) (by ring)
              have w1004559 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
              have hs1004560 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by clear * - m4 m7 m8 hs1004500 hs1004514 hs1004522 hs1004540; omega
              clear A1004557
              have l1004561 := L0 (0) (s 4 - q) (by clear * - hs1004560; omega) (by clear * - hs1004560; omega)
              have l1004562 := L0 (0) (s 4 - q - 1) (by clear * - hs1004560; omega) (by clear * - hs1004560; omega)
              have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004498 l1004501 w1004558 l1004561; omega
              have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004498 l1004501 w1004558 l1004561; omega
              have e2 : v 2 = 1 := by clear * - j0 j2 j3 j4 k3 p3 p4 p6 p0 g2 g4 w1004414 l1004496 w1004498 l1004501 w1004505 l1004510 w1004558 l1004561; omega
              have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004498 l1004501 w1004558 l1004561; omega
              have e4 : v 4 = 1 := by clear * - j4 p4 g4 w1004538 l1004543 w1004558 l1004561; omega
              have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004498 l1004501 w1004558 l1004561; omega
              have e6 : v 6 = 1 := by clear * - j6 g6 w1004413 w1004414 l1004495 l1004496; omega
              have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1004498 l1004501 w1004558 l1004561; omega
              have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004498 l1004501 w1004558 l1004561; omega
              have e9 : v 9 = 2 := by clear * - j0 j4 j8 j9 p2 p4 p6 p8 p9 p0 g0 g4 g8 w1004383 l1004403 w1004414 l1004496 w1004498 l1004501 w1004505 l1004510 w1004520 l1004523 w1004558 l1004561; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
            ·
              have l1004563 := L4 (0) (s 0 + q) (by clear * - hs1004540; omega) (by clear * - hs1004540; omega)
              have l1004564 := L4 (0) (s 0 + q - 1) (by clear * - hs1004540; omega) (by clear * - hs1004540; omega)
              have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004498 l1004501 w1004538 l1004563; omega
              have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004498 l1004501 w1004538 l1004563; omega
              have e2 : v 2 = 1 := by clear * - j0 j2 j3 j4 k3 p3 p4 p6 p0 g2 g4 w1004414 l1004496 w1004498 l1004501 w1004505 l1004510 w1004538 l1004563; omega
              have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004498 l1004501 w1004538 l1004563; omega
              have e4 : v 4 = 1 := by clear * - j0 j3 j4 k3 p3 p4 p0 g4 w1004382 l1004402 w1004538 l1004563; omega
              have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004498 l1004501 w1004538 l1004563; omega
              have e6 : v 6 = 1 := by clear * - j6 g6 w1004413 w1004414 l1004495 l1004496; omega
              have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1004498 l1004501 w1004538 l1004563; omega
              have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004498 l1004501 w1004538 l1004563; omega
              have e9 : v 9 = 2 := by clear * - j0 j4 j8 j9 p2 p4 p6 p8 p9 p0 g0 g4 g8 w1004383 l1004403 w1004414 l1004496 w1004498 l1004501 w1004505 l1004510 w1004520 l1004523 w1004538 l1004563; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
          ·
            have l1004565 := L0 (1) (s 5 + q) (by clear * - hs1004534; omega) (by clear * - hs1004534; omega)
            have l1004566 := L0 (1) (s 5 + q - 1) (by clear * - hs1004534; omega) (by clear * - hs1004534; omega)
            have e0 : v 0 = -1 := by clear * - j0 p5 p0 g0 w1004498 l1004501 w1004533 l1004566; omega
            have e1 : v 1 = -1 := by clear * - j0 k1 p5 p0 g1 w1004498 l1004501 w1004533 l1004566; omega
            have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 p5 p0 g2 g4 w1004498 l1004501 w1004533 l1004566; omega
            have e3 : v 3 = -1 := by clear * - j0 k3 p5 p0 g3 w1004498 l1004501 w1004533 l1004566; omega
            have e4 : v 4 = 1 := by clear * - j0 j3 j4 k3 p3 p4 p5 p0 g4 w1004382 l1004402 w1004533 l1004566; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p5 p0 g5 w1004498 l1004501 w1004533 l1004566; omega
            have e6 : v 6 = 1 := by clear * - j6 g6 w1004413 w1004414 l1004495 l1004496; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p5 p0 g7 w1004498 l1004501 w1004533 l1004566; omega
            have e8 : v 8 = -1 := by clear * - j0 k8 p5 p0 g8 w1004498 l1004501 w1004533 l1004566; omega
            have e9 : v 9 = 2 := by clear * - j0 j4 j8 j9 p2 p4 p5 p6 p8 p9 p0 g0 g4 g8 w1004383 l1004403 w1004414 l1004496 w1004498 l1004501 w1004505 l1004510 w1004520 l1004523 w1004533 l1004566; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
        ·
          have l1004567 := L7 (0) (s 3 + q) (by clear * - hs1004522; omega) (by clear * - hs1004522; omega)
          have l1004568 := L7 (0) (s 3 + q - 1) (by clear * - hs1004522; omega) (by clear * - hs1004522; omega)
          have e0 : v 0 = -1 := by clear * - j0 j7 p3 p7 p0 g0 g7 w1004382 l1004402 w1004413 l1004495 w1004521 l1004568; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 p6 g1 w1004414 l1004496 w1004505 l1004510; omega
          have e2 : v 2 = 1 := by clear * - j0 j2 j4 j5 j7 k5 p3 p4 p5 p7 p0 g2 g4 g7 w1004382 l1004402 w1004413 l1004495 w1004505 l1004510 w1004520 w1004521 l1004567 l1004568; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1004520 w1004521 l1004567 l1004568; omega
          have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 k5 p1 p2 p3 p4 p5 p0 g1 g4 w1004382 l1004402 w1004505 l1004510 w1004520 w1004521 l1004567 l1004568; omega
          have e5 : v 5 = -1 := by clear * - j0 j7 k5 p3 p7 p0 g5 g7 w1004382 l1004402 w1004413 l1004495 w1004521 l1004568; omega
          have e6 : v 6 = 1 := by clear * - j6 g6 w1004413 w1004414 l1004495 l1004496; omega
          have e7 : v 7 = -1 := by clear * - j0 j7 k7 p3 p7 p0 g7 w1004382 l1004402 w1004413 l1004495 w1004521 l1004568; omega
          have e8 : v 8 = -1 := by clear * - j0 j7 k8 p3 p7 p0 g7 g8 w1004382 l1004402 w1004413 l1004495 w1004521 l1004568; omega
          have e9 : v 9 = 2 := by clear * - j0 j4 j5 j6 j8 j9 k5 p3 p4 p5 p6 p8 p9 p0 g4 g6 g8 w1004382 l1004402 w1004413 l1004495 w1004499 l1004502 w1004520 w1004521 l1004567 l1004568; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
        ·
          have l1004569 := L8 (0) (s 3 + q) (by clear * - hs1004522; omega) (by clear * - m3 hs1004500; omega)
          have l1004570 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs1004522; omega) (by clear * - hs1004522; omega)
          have e0 : v 0 = -1 := by clear * - j0 j7 p3 p7 p0 g0 g7 w1004382 l1004402 w1004413 l1004495 w1004521 l1004570; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 p6 g1 w1004414 l1004496 w1004505 l1004510; omega
          have e2 : v 2 = 1 := by clear * - j0 j1 j2 j7 k1 p1 p2 p3 p7 p0 g2 g7 w1004382 l1004402 w1004413 l1004495 w1004521 l1004570; omega
          have e3 : v 3 = -1 := by clear * - j0 j7 k3 p3 p7 p0 g3 g7 w1004382 l1004402 w1004413 l1004495 w1004521 l1004570; omega
          have e4 : v 4 = 1 := by clear * - j0 j1 j3 j4 j5 j7 k3 k5 p1 p2 p3 p4 p5 p7 p0 g1 g4 g7 w1004382 l1004402 w1004413 l1004495 w1004505 l1004510 w1004521 l1004570; omega
          have e5 : v 5 = -1 := by clear * - j0 j7 k5 p3 p7 p0 g5 g7 w1004382 l1004402 w1004413 l1004495 w1004521 l1004570; omega
          have e6 : v 6 = 1 := by clear * - j6 g6 w1004413 w1004414 l1004495 l1004496; omega
          have e7 : v 7 = -1 := by clear * - j0 j7 k7 p3 p7 p0 g7 w1004382 l1004402 w1004413 l1004495 w1004521 l1004570; omega
          have e8 : v 8 = -1 := by clear * - j0 j7 k8 p3 p7 p0 g7 g8 w1004382 l1004402 w1004413 l1004495 w1004521 l1004570; omega
          have e9 : v 9 = 2 := by clear * - j0 j7 j8 j9 p2 p3 p6 p7 p8 p9 p0 g0 g7 g8 w1004382 w1004383 l1004402 l1004403 w1004413 w1004414 l1004495 l1004496 w1004505 l1004510 w1004521 l1004570; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
    ·
      have l1004571 := L7 (0) (s 2 + q) (by clear * - hs1004506; omega) (by clear * - hs1004506; omega)
      have l1004572 := L7 (0) (s 2 + q - 1) (by clear * - hs1004506; omega) (by clear * - hs1004506; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004402 w1004504 w1004505 l1004571 l1004572; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p0 g1 w1004382 l1004402 w1004504 w1004505 l1004571 l1004572; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004504 w1004505 l1004571 l1004572; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p0 g1 g3 w1004382 l1004402 w1004504 w1004505 l1004571 l1004572; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j3 j4 j5 j6 k3 k5 p1 p2 p3 p4 p5 p6 p0 g1 g4 g6 w1004382 l1004402 w1004413 l1004495 w1004504 w1004505 l1004571 l1004572; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p0 g1 g5 w1004382 l1004402 w1004504 w1004505 l1004571 l1004572; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w1004413 w1004414 l1004495 l1004496; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p0 g1 g7 w1004382 l1004402 w1004504 w1004505 l1004571 l1004572; omega
      have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p0 g1 g8 w1004382 l1004402 w1004504 w1004505 l1004571 l1004572; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 w1004382 w1004383 l1004402 l1004403 w1004504 w1004505 l1004571 l1004572; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31

theorem sub1004404 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1004384 : s 9 + q = (s 2 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1004382 := Wc (s 9) (s 9 + q) (by ring)
  have w1004383 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1004402 := L2 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - m2 hs1004384; omega)
  have l1004403 := L1 (1) (s 9 + q - 1) (by clear * - m1 hs1004384; omega) (by clear * - hs1004384; omega)
  have A1004405 := loc2u (s 2 - q)
  have w1004406 := Wc (s 2 - q) (s 2) (by ring)
  have w1004407 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs1004408 : s 2 - q = (s 9 - 1 * K) := by clear * - hs1004384; omega
  clear A1004405
  have l1004409 := L9 (-1) (s 2 - q) (by clear * - hs1004384; omega) (by clear * - m9 hlast hs1004408; omega)
  have l1004410 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hs1004384; omega) (by clear * - hs1004384; omega)
  exact sub1004411 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1004384 hs1004408

theorem sub1004657 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1004384 : s 9 + q = (s 4 + 1 * K))
    (hs1004647 : s 4 - q = (s 9 - 1 * K))
    (hs1004654 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1004382 := Wc (s 9) (s 9 + q) (by ring)
  have w1004383 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1004641 := L4 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - m4 hs1004384; omega)
  have l1004642 := L3 (1) (s 9 + q - 1) (by clear * - m3 hs1004384; omega) (by clear * - hs1004384; omega)
  have w1004645 := Wc (s 4 - q) (s 4) (by ring)
  have w1004646 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1004648 := L9 (-1) (s 4 - q) (by clear * - hs1004647; omega) (by clear * - m9 hlast hs1004384; omega)
  have l1004649 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hs1004384; omega) (by clear * - hs1004647; omega)
  have w1004652 := Wc (s 2) (s 2 + q) (by ring)
  have w1004653 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1004655 := L5 (0) (s 2 + q) (by clear * - hs1004654; omega) (by clear * - hs1004654; omega)
  have l1004656 := L5 (0) (s 2 + q - 1) (by clear * - hs1004654; omega) (by clear * - hs1004654; omega)
  have A1004658 := loc2t (s 0 + q)
  have w1004659 := Wc (s 0) (s 0 + q) (by ring)
  have w1004660 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1004661 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004658 (by clear * - m9 hlast hs1004384; omega) (by clear * - m0 m1 hs1004654; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1004653 l1004656 w1004660 hR; omega)
  clear A1004658
  rcases hs1004661 with hs1004661 | hs1004661
  ·
    have l1004662 := L4 (0) (s 0 + q) (by clear * - hs1004661; omega) (by clear * - hs1004661; omega)
    have l1004663 := L4 (0) (s 0 + q - 1) (by clear * - hs1004661; omega) (by clear * - hs1004661; omega)
    have A1004664 := loc2t (s 6 + q)
    have w1004665 := Wc (s 6) (s 6 + q) (by ring)
    have w1004666 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1004667 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 9 + 0 * K) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ s 6 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) := by have hR := rT_14_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004664 (by clear * - hq1 hq2; omega) (by clear * - m6 m7 m8 hs1004384; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w1004666 hR; omega); (next => clear * - j6 g6 w1004666 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w1004665 w1004666 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1004665 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p6 p0 g0 g1 w1004653 l1004656 w1004666 hR; omega); (next => clear * - j0 j1 p1 p2 p6 p0 g0 g1 w1004653 l1004656 w1004666 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1004665 w1004666 hR; omega); (next => clear * - j2 j6 p2 p6 g2 g6 w1004652 l1004655 w1004665 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j6 p3 p6 g3 g6 w1004652 l1004655 w1004665 hR; omega); (next => clear * - j3 j6 p3 p6 g3 g6 w1004652 l1004655 w1004665 hR; omega)
    clear A1004664
    rcases hs1004667 with hs1004667 | hs1004667 | hs1004667 | hs1004667 | hs1004667
    ·
      have l1004668 := L7 (0) (s 6 + q) (by clear * - hs1004667; omega) (by clear * - hs1004667; omega)
      have l1004669 := L7 (0) (s 6 + q - 1) (by clear * - hs1004667; omega) (by clear * - hs1004667; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004382 l1004641 w1004659 l1004662; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004382 l1004641 w1004659 l1004662; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004652 w1004653 l1004655 l1004656; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004382 l1004641 w1004659 l1004662; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 p0 g2 g4 w1004382 l1004641 w1004659 l1004662; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004382 l1004641 w1004659 l1004662; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w1004665 w1004666 l1004668 l1004669; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1004382 l1004641 w1004659 l1004662; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004382 l1004641 w1004659 l1004662; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j2 j3 j8 j9 k1 k3 p1 p2 p3 p6 p8 p9 p0 g1 g2 g8 w1004382 w1004383 l1004641 l1004642 w1004653 l1004656 w1004659 l1004662 w1004666 l1004669; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
    ·
      have l1004670 := L9 (0) (s 6 + q) (by clear * - hs1004667; omega) (by clear * - m9 hlast hs1004667; omega)
      have l1004671 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1004667; omega) (by clear * - hs1004667; omega)
      have A1004672 := loc2t (s 4 + q)
      have w1004673 := Wc (s 4) (s 4 + q) (by ring)
      have w1004674 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1004675 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004672 (by clear * - hq2 hs1004647 hs1004667; omega) (by clear * - hq1 hs1004647; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 p1 p2 p3 p4 p0 g0 g1 g3 w1004652 w1004653 l1004655 l1004656 w1004665 l1004670 w1004674 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p4 p0 g0 g1 g3 w1004652 w1004653 l1004655 l1004656 w1004665 l1004670 w1004674 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j3 j8 p1 p2 p3 p4 p8 p0 g0 g1 g3 g8 w1004382 l1004641 w1004652 w1004653 l1004655 l1004656 w1004673 w1004674 hR; omega); (next => clear * - hR; omega)
      clear A1004672
      rcases hs1004675 with hs1004675 | hs1004675
      ·
        have l1004676 := L7 (0) (s 4 + q) (by clear * - hs1004675; omega) (by clear * - hs1004675; omega)
        have l1004677 := L7 (0) (s 4 + q - 1) (by clear * - hs1004675; omega) (by clear * - hs1004675; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004382 l1004641 w1004659 l1004662; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004382 l1004641 w1004659 l1004662; omega
        have e2 : v 2 = 1 := by clear * - j2 g2 w1004652 w1004653 l1004655 l1004656; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004382 l1004641 w1004659 l1004662; omega
        have e4 : v 4 = 1 := by clear * - j4 g4 w1004673 w1004674 l1004676 l1004677; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004382 l1004641 w1004659 l1004662; omega
        have e6 : v 6 = 1 := by clear * - j0 j3 j6 j7 k7 p3 p4 p6 p7 p0 g3 g6 w1004382 l1004641 w1004652 l1004655 w1004659 l1004662 w1004674 l1004677; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1004382 l1004641 w1004659 l1004662; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004382 l1004641 w1004659 l1004662; omega
        have e9 : v 9 = 2 := by clear * - j0 j1 j3 j8 j9 p1 p2 p3 p4 p8 p9 p0 g0 g1 g3 g8 w1004382 w1004383 l1004641 l1004642 w1004652 w1004653 l1004655 l1004656 w1004673 w1004674 l1004676 l1004677; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
      ·
        have l1004678 := L8 (0) (s 4 + q) (by clear * - hs1004675; omega) (by clear * - hs1004675; omega)
        have l1004679 := L8 (0) (s 4 + q - 1) (by clear * - hs1004675; omega) (by clear * - hs1004675; omega)
        have A1004680 := loc2t (s 5 + q)
        have w1004681 := Wc (s 5) (s 5 + q) (by ring)
        have w1004682 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        have hs1004683 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by clear * - m5 hs1004661 hs1004667 hs1004675; omega
        clear A1004680
        have l1004684 := L8 (0) (s 5 + q) (by clear * - hs1004683; omega) (by clear * - hs1004683; omega)
        have l1004685 := L8 (0) (s 5 + q - 1) (by clear * - hs1004683; omega) (by clear * - hs1004683; omega)
        have A1004686 := loc2u (s 2 - q)
        have w1004687 := Wc (s 2 - q) (s 2) (by ring)
        have w1004688 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
        have hs1004689 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by have hR := rU_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004686 (by clear * - m0 m1 m9 hlast hs1004667; omega) (by clear * - m6 m7 hs1004384 hs1004654 hs1004675; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004665 l1004670 w1004688 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004665 l1004670 w1004688 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p0 g0 g1 g8 w1004382 l1004641 w1004673 l1004678 w1004688 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p0 g0 g1 g8 w1004382 l1004641 w1004673 l1004678 w1004688 hR; omega); (next => clear * - hR; omega)
        clear A1004686
        have l1004690 := L8 (-1) (s 2 - q) (by clear * - hs1004689; omega) (by clear * - hs1004689; omega)
        have l1004691 := L8 (-1) (s 2 - q - 1) (by clear * - hs1004689; omega) (by clear * - hs1004689; omega)
        have A1004692 := loc2u (s 3 - q)
        have w1004693 := Wc (s 3 - q) (s 3) (by ring)
        have w1004694 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
        have hs1004695 : ((s 8 - 1 * K) < s 3 - q ∧ s 3 - q < (s 9 - 1 * K)) := by clear * - m2 m3 hs1004647 hs1004689; omega
        clear A1004692
        have l1004696 := L8 (-1) (s 3 - q) (by clear * - hs1004695; omega) (by clear * - hs1004695; omega)
        have l1004697 := L8 (-1) (s 3 - q - 1) (by clear * - hs1004695; omega) (by clear * - hs1004695; omega)
        have A1004698 := loc2u (s 6 - q)
        have w1004699 := Wc (s 6 - q) (s 6) (by ring)
        have w1004700 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
        exfalso; (have hR := rU_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004698 (by clear * - hs1004654; omega) (by clear * - m6 m7 hs1004675; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j7 j8 p1 p2 p7 p8 p0 g0 g1 g7 g8 w1004382 l1004641 w1004652 w1004653 l1004655 l1004656 w1004673 l1004678 w1004699 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1004652 w1004653 l1004655 l1004656 w1004665 l1004670 w1004699 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1004652 w1004653 l1004655 l1004656 w1004665 l1004670 w1004699 hR; omega))
    ·
      have l1004701 := L0 (1) (s 6 + q) (by clear * - hs1004667; omega) (by clear * - hs1004667; omega)
      have l1004702 := L0 (1) (s 6 + q - 1) (by clear * - hs1004667; omega) (by clear * - hs1004667; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004382 l1004641 w1004659 l1004662; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004382 l1004641 w1004659 l1004662; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004652 w1004653 l1004655 l1004656; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004382 l1004641 w1004659 l1004662; omega
      have e4 : v 4 = 1 := by clear * - j0 j2 j3 j4 k3 p3 p4 p6 p0 g2 g4 w1004382 l1004641 w1004653 l1004656 w1004659 l1004662 w1004666 l1004702; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004382 l1004641 w1004659 l1004662; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w1004665 w1004666 l1004701 l1004702; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1004382 l1004641 w1004659 l1004662; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004382 l1004641 w1004659 l1004662; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j2 j6 j7 j8 j9 k1 k7 k8 p1 p2 p6 p7 p8 p9 p0 g2 g6 g7 g8 w1004382 l1004641 w1004652 l1004655 w1004659 l1004662 w1004665 l1004701; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
    ·
      have l1004703 := L2 (1) (s 6 + q) (by clear * - hs1004667; omega) (by clear * - m2 hs1004667; omega)
      have l1004704 := L1 (1) (s 6 + q - 1) (by clear * - m1 hs1004667; omega) (by clear * - hs1004667; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004382 l1004641 w1004659 l1004662; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004382 l1004641 w1004659 l1004662; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004652 w1004653 l1004655 l1004656; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004382 l1004641 w1004659 l1004662; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 p0 g2 g4 w1004382 l1004641 w1004659 l1004662; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004382 l1004641 w1004659 l1004662; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 g6 w1004652 l1004655 w1004665 l1004703; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1004382 l1004641 w1004659 l1004662; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004382 l1004641 w1004659 l1004662; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j2 j3 j7 j8 j9 k1 k3 p1 p2 p3 p7 p8 p9 p0 g1 g2 g7 g8 w1004382 w1004383 l1004641 l1004642 w1004652 w1004653 l1004655 l1004656 w1004659 l1004662 w1004665 l1004703; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
    ·
      have l1004705 := L2 (1) (s 6 + q) (by clear * - hs1004667; omega) (by clear * - hs1004667; omega)
      have l1004706 := L2 (1) (s 6 + q - 1) (by clear * - hs1004667; omega) (by clear * - hs1004667; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004382 l1004641 w1004659 l1004662; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004382 l1004641 w1004659 l1004662; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004652 w1004653 l1004655 l1004656; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004382 l1004641 w1004659 l1004662; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 p0 g2 g4 w1004382 l1004641 w1004659 l1004662; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004382 l1004641 w1004659 l1004662; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 g6 w1004652 l1004655 w1004665 l1004705; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1004382 l1004641 w1004659 l1004662; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004382 l1004641 w1004659 l1004662; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j2 j3 j7 j8 j9 k1 k3 p1 p2 p3 p7 p8 p9 p0 g1 g2 g7 g8 w1004382 w1004383 l1004641 l1004642 w1004652 w1004653 l1004655 l1004656 w1004659 l1004662 w1004665 l1004705; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
  ·
    have l1004707 := L5 (0) (s 0 + q) (by clear * - hs1004661; omega) (by clear * - m0 m1 hs1004654; omega)
    have l1004708 := L4 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1004384; omega) (by clear * - hs1004661; omega)
    have A1004709 := loc2t (s 1 + q)
    have w1004710 := Wc (s 1) (s 1 + q) (by ring)
    have w1004711 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1004712 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs1004654 hs1004661; omega
    clear A1004709
    have l1004713 := L5 (0) (s 1 + q) (by clear * - hs1004712; omega) (by clear * - hs1004712; omega)
    have l1004714 := L5 (0) (s 1 + q - 1) (by clear * - hs1004712; omega) (by clear * - hs1004712; omega)
    have A1004715 := loc2u (s 5 - q)
    have w1004716 := Wc (s 5 - q) (s 5) (by ring)
    have w1004717 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs1004718 : s 5 - q = (s 0 + 0 * K) := by clear * - hs1004661; omega
    clear A1004715
    have l1004719 := L0 (0) (s 5 - q) (by clear * - hs1004661; omega) (by clear * - hs1004712; omega)
    have l1004720 := L9 (-1) (s 5 - q - 1) (by clear * - m4 hs1004384; omega) (by clear * - hs1004661; omega)
    have A1004721 := loc2u (s 6 - q)
    have w1004722 := Wc (s 6 - q) (s 6) (by ring)
    have w1004723 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1004724 : ((s 2 + 0 * K) < s 6 - q ∧ s 6 - q < (s 3 + 0 * K)) ∨ s 6 - q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 6 - q ∧ s 6 - q < (s 5 + 0 * K)) := by have hR := rU_26_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004721 (by clear * - hs1004654; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j6 p3 p6 g3 g6 w1004652 l1004655 w1004722 hR; omega); (next => clear * - j3 j6 p3 p6 g3 g6 w1004652 l1004655 w1004722 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j6 p6 g6 w1004722 hR; omega); (next => clear * - j6 p6 g6 w1004722 hR; omega)
    clear A1004721
    rcases hs1004724 with hs1004724 | hs1004724 | hs1004724
    ·
      have l1004725 := L2 (0) (s 6 - q) (by clear * - hs1004654; omega) (by clear * - hs1004724; omega)
      have l1004726 := L2 (0) (s 6 - q - 1) (by clear * - hs1004654; omega) (by clear * - hs1004724; omega)
      have A1004727 := loc2t (s 4 + q)
      have w1004728 := Wc (s 4) (s 4 + q) (by ring)
      have w1004729 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1004730 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004727 (by clear * - m3 hs1004724; omega) (by clear * - hq1 hs1004384; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j6 p3 p4 p6 g3 g6 w1004652 l1004655 w1004729 hR; omega); (next => clear * - j3 j6 p3 p4 p6 g3 g6 w1004652 l1004655 w1004729 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j3 j8 p1 p2 p3 p4 p8 p0 g0 g1 g3 g8 w1004382 l1004641 w1004652 w1004653 l1004655 l1004656 w1004728 w1004729 hR; omega); (next => clear * - j0 j1 j7 j8 p1 p2 p7 p8 p0 g0 g1 g7 g8 w1004382 l1004641 w1004652 w1004653 l1004655 l1004656 w1004722 l1004725 w1004728 hR; omega)
      clear A1004727
      have l1004731 := L7 (0) (s 4 + q) (by clear * - hs1004730; omega) (by clear * - hs1004730; omega)
      have l1004732 := L7 (0) (s 4 + q - 1) (by clear * - hs1004730; omega) (by clear * - hs1004730; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 j3 p1 p2 p3 p4 p0 g0 g1 g3 w1004382 l1004641 w1004652 w1004653 l1004655 l1004656 w1004728 w1004729 l1004731 l1004732; omega
      have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004653 l1004656 w1004659 l1004707; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004652 w1004653 l1004655 l1004656; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 j3 k3 p1 p2 p3 p4 p0 g1 g3 w1004382 l1004641 w1004652 w1004653 l1004655 l1004656 w1004728 w1004729 l1004731 l1004732; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w1004728 w1004729 l1004731 l1004732; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 j3 k5 p1 p2 p3 p4 p0 g1 g3 g5 w1004382 l1004641 w1004652 w1004653 l1004655 l1004656 w1004728 w1004729 l1004731 l1004732; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 g6 w1004652 l1004655 w1004722 l1004725; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 j3 k7 p1 p2 p3 p4 p0 g1 g3 g7 w1004382 l1004641 w1004652 w1004653 l1004655 l1004656 w1004728 w1004729 l1004731 l1004732; omega
      have e8 : v 8 = -1 := by clear * - j0 j1 j3 k8 p1 p2 p3 p4 p0 g1 g3 g8 w1004382 l1004641 w1004652 w1004653 l1004655 l1004656 w1004728 w1004729 l1004731 l1004732; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j3 j8 j9 p1 p2 p3 p4 p8 p9 p0 g0 g1 g3 g8 w1004382 w1004383 l1004641 l1004642 w1004652 w1004653 l1004655 l1004656 w1004728 w1004729 l1004731 l1004732; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
    ·
      have l1004733 := L4 (0) (s 6 - q) (by clear * - hs1004724; omega) (by clear * - m4 hs1004724; omega)
      have l1004734 := L3 (0) (s 6 - q - 1) (by clear * - m3 hs1004724; omega) (by clear * - hs1004724; omega)
      have A1004735 := loc2t (s 3 + q)
      have w1004736 := Wc (s 3) (s 3 + q) (by ring)
      have w1004737 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1004738 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - m2 m3 hs1004654 hs1004724; omega
      clear A1004735
      have l1004739 := L5 (0) (s 3 + q) (by clear * - hs1004738; omega) (by clear * - hs1004738; omega)
      have l1004740 := L5 (0) (s 3 + q - 1) (by clear * - hs1004738; omega) (by clear * - hs1004738; omega)
      have A1004741 := loc2t (s 4 + q)
      have w1004742 := Wc (s 4) (s 4 + q) (by ring)
      have w1004743 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1004744 : s 4 + q = (s 6 + 0 * K) := by clear * - hs1004724; omega
      clear A1004741
      have l1004745 := L6 (0) (s 4 + q) (by clear * - hs1004724; omega) (by clear * - m6 hs1004724; omega)
      have l1004746 := L5 (0) (s 4 + q - 1) (by clear * - m2 m3 hs1004654; omega) (by clear * - hs1004724; omega)
      have A1004747 := loc2u (s 0 - q)
      have w1004748 := Wc (s 0 - q) (s 0) (by ring)
      have w1004749 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      have hs1004750 : ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) := by have hR := rU_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004747 (by clear * - hq1 hs1004661; omega) (by clear * - m0 m1 m2 m3 hs1004384; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 g0 g1 w1004653 l1004656 w1004749 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1004653 l1004656 w1004749 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j5 j7 k5 p1 p2 p5 p7 g1 g7 w1004653 l1004656 w1004722 l1004733 w1004749 hR; omega); (next => clear * - j0 j1 j5 j7 k5 p1 p2 p5 p7 g1 g7 w1004653 l1004656 w1004722 l1004733 w1004749 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p9 g0 g1 g3 w1004383 l1004642 w1004652 w1004653 l1004655 l1004656 w1004749 hR; omega)
      clear A1004747
      rcases hs1004750 with hs1004750 | hs1004750
      ·
        have l1004751 := L6 (-1) (s 0 - q) (by clear * - hs1004750; omega) (by clear * - hs1004750; omega)
        have l1004752 := L6 (-1) (s 0 - q - 1) (by clear * - hs1004750; omega) (by clear * - hs1004750; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1004748 w1004749 l1004751 l1004752; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1004748 w1004749 l1004751 l1004752; omega
        have e2 : v 2 = 1 := by clear * - j2 g2 w1004652 w1004653 l1004655 l1004656; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1004748 w1004749 l1004751 l1004752; omega
        have e4 : v 4 = 1 := by clear * - j0 j4 j5 k5 p4 p5 p6 g4 w1004723 l1004734 w1004748 w1004749 l1004751 l1004752; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1004748 w1004749 l1004751 l1004752; omega
        have e6 : v 6 = 1 := by clear * - j6 p6 g6 w1004659 l1004707 w1004748 l1004751; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1004748 w1004749 l1004751 l1004752; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1004748 w1004749 l1004751 l1004752; omega
        have e9 : v 9 = 2 := by clear * - j0 j7 j8 j9 p6 p7 p8 p9 p0 g0 g7 g8 w1004383 l1004642 w1004659 l1004707 w1004723 l1004734 w1004748 w1004749 l1004751 l1004752; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
      ·
        have l1004753 := L7 (-1) (s 0 - q) (by clear * - hs1004750; omega) (by clear * - m7 hs1004750; omega)
        have l1004754 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1004750; omega) (by clear * - hs1004750; omega)
        have A1004755 := loc2t (s 5 + q)
        have w1004756 := Wc (s 5) (s 5 + q) (by ring)
        have w1004757 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        exfalso; (have hR := rT_19_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004755 (by clear * - hA m6 hs1004647 hs1004661 hs1004724 hs1004750; omega) (by clear * - hq1 hs1004661; omega); rcases hR with hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004653 l1004656 w1004756 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004653 l1004656 w1004756 hR; omega))
    ·
      have l1004758 := L4 (0) (s 6 - q) (by clear * - hs1004724; omega) (by clear * - hs1004724; omega)
      have l1004759 := L4 (0) (s 6 - q - 1) (by clear * - hs1004724; omega) (by clear * - hs1004724; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p6 p0 g0 g1 w1004382 l1004641 w1004653 l1004656 w1004723 l1004759; omega
      have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004653 l1004656 w1004659 l1004707; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004652 w1004653 l1004655 l1004656; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p6 p0 g1 g3 w1004382 l1004641 w1004653 l1004656 w1004723 l1004759; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p6 p0 g1 g2 g4 w1004382 l1004641 w1004653 l1004656 w1004723 l1004759; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p6 p0 g1 g5 w1004382 l1004641 w1004653 l1004656 w1004723 l1004759; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w1004722 w1004723 l1004758 l1004759; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p6 p0 g1 g7 w1004382 l1004641 w1004653 l1004656 w1004723 l1004759; omega
      have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p6 p0 g1 g8 w1004382 l1004641 w1004653 l1004656 w1004723 l1004759; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j2 j3 j7 j8 j9 k3 p1 p2 p3 p6 p7 p8 p9 p0 g1 g2 g7 g8 w1004382 w1004383 l1004641 l1004642 w1004653 l1004656 w1004722 w1004723 l1004758 l1004759; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31

theorem sub1004650 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1004384 : s 9 + q = (s 4 + 1 * K))
    (hs1004647 : s 4 - q = (s 9 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1004382 := Wc (s 9) (s 9 + q) (by ring)
  have w1004383 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1004641 := L4 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - m4 hs1004384; omega)
  have l1004642 := L3 (1) (s 9 + q - 1) (by clear * - m3 hs1004384; omega) (by clear * - hs1004384; omega)
  have w1004645 := Wc (s 4 - q) (s 4) (by ring)
  have w1004646 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1004648 := L9 (-1) (s 4 - q) (by clear * - hs1004647; omega) (by clear * - m9 hlast hs1004384; omega)
  have l1004649 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hs1004384; omega) (by clear * - hs1004647; omega)
  have A1004651 := loc2t (s 2 + q)
  have w1004652 := Wc (s 2) (s 2 + q) (by ring)
  have w1004653 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1004654 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004651 (by clear * - m0 m1 m9 hlast hs1004647; omega) (by clear * - hq1 m2 m3 hs1004647; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004641 w1004653 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004641 w1004653 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p2 p5 p6 p0 g1 g6 w1004382 l1004641 w1004653 hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p2 p5 p6 p0 g1 g6 w1004382 l1004641 w1004653 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j8 p8 g2 g8 w1004652 w1004653 hR; omega); (next => clear * - hR; omega)
  clear A1004651
  rcases hs1004654 with hs1004654 | hs1004654 | hs1004654 | hs1004654
  ·
    have l1004655 := L5 (0) (s 2 + q) (by clear * - hs1004654; omega) (by clear * - hs1004654; omega)
    have l1004656 := L5 (0) (s 2 + q - 1) (by clear * - hs1004654; omega) (by clear * - hs1004654; omega)
    exact sub1004657 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1004384 hs1004647 hs1004654
  ·
    have l1004760 := L6 (0) (s 2 + q) (by clear * - hs1004654; omega) (by clear * - m6 hs1004654; omega)
    have l1004761 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1004654; omega) (by clear * - hs1004654; omega)
    have A1004762 := loc2t (s 0 + q)
    have w1004763 := Wc (s 0) (s 0 + q) (by ring)
    have w1004764 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1004765 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004762 (by clear * - m9 hlast hs1004384; omega) (by clear * - m0 m1 hs1004654; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1004653 l1004761 w1004764 hR; omega)
    clear A1004762
    rcases hs1004765 with hs1004765 | hs1004765
    ·
      have l1004766 := L4 (0) (s 0 + q) (by clear * - hs1004765; omega) (by clear * - hs1004765; omega)
      have l1004767 := L4 (0) (s 0 + q - 1) (by clear * - hs1004765; omega) (by clear * - hs1004765; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1004382 l1004641 w1004763 l1004766; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1004382 l1004641 w1004763 l1004766; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 p0 g2 g4 w1004382 l1004641 w1004763 l1004766; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1004382 l1004641 w1004763 l1004766; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 p0 g2 g4 w1004382 l1004641 w1004763 l1004766; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1004382 l1004641 w1004763 l1004766; omega
      have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 k3 k5 p3 p4 p5 p6 p0 g4 g6 w1004382 l1004641 w1004652 l1004760 w1004763 l1004766; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1004382 l1004641 w1004763 l1004766; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1004382 l1004641 w1004763 l1004766; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j2 j3 j4 j7 j8 j9 k1 k3 p1 p2 p3 p4 p7 p8 p9 p0 g2 g4 g7 g8 w1004382 w1004383 l1004641 l1004642 w1004652 l1004760 w1004763 l1004766; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
    ·
      have l1004768 := L5 (0) (s 0 + q) (by clear * - hs1004765; omega) (by clear * - m0 m1 hs1004654; omega)
      have l1004769 := L4 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1004384; omega) (by clear * - hs1004765; omega)
      have A1004770 := loc2t (s 1 + q)
      have w1004771 := Wc (s 1) (s 1 + q) (by ring)
      have w1004772 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1004773 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs1004654 hs1004765; omega
      clear A1004770
      have l1004774 := L5 (0) (s 1 + q) (by clear * - hs1004773; omega) (by clear * - hs1004773; omega)
      have l1004775 := L5 (0) (s 1 + q - 1) (by clear * - hs1004773; omega) (by clear * - hs1004773; omega)
      have A1004776 := loc2u (s 2 - q)
      have w1004777 := Wc (s 2 - q) (s 2) (by ring)
      have w1004778 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs1004779 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 8 - 1 * K)) := by have hR := rU_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004776 (by clear * - hq1 hs1004654; omega) (by clear * - m2 m3 hs1004384; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j6 p1 p2 p6 g1 g6 w1004763 l1004768 w1004778 hR; omega); (next => clear * - j1 j6 p1 p2 p6 g1 g6 w1004763 l1004768 w1004778 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1004652 l1004760 w1004777 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1004652 l1004760 w1004777 hR; omega)
      clear A1004776
      have l1004780 := L7 (-1) (s 2 - q) (by clear * - hs1004779; omega) (by clear * - hs1004779; omega)
      have l1004781 := L7 (-1) (s 2 - q - 1) (by clear * - hs1004779; omega) (by clear * - hs1004779; omega)
      have A1004782 := loc2t (s 4 + q)
      have w1004783 := Wc (s 4) (s 4 + q) (by ring)
      have w1004784 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1004785 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004782 (by clear * - m2 m3 hs1004654; omega) (by clear * - hq1 hs1004384; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j3 j6 p1 p2 p3 p4 p6 g1 g3 g6 w1004763 l1004768 w1004777 w1004778 l1004780 l1004781 w1004784 hR; omega); (next => clear * - j1 j3 j6 p1 p2 p3 p4 p6 g1 g3 g6 w1004763 l1004768 w1004777 w1004778 l1004780 l1004781 w1004784 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p0 g0 g1 g8 w1004382 l1004641 w1004778 l1004781 w1004783 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p0 g0 g1 g8 w1004382 l1004641 w1004778 l1004781 w1004783 hR; omega)
      clear A1004782
      have l1004786 := L7 (0) (s 4 + q) (by clear * - hs1004785; omega) (by clear * - hs1004785; omega)
      have l1004787 := L7 (0) (s 4 + q - 1) (by clear * - hs1004785; omega) (by clear * - hs1004785; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004641 w1004778 l1004781 w1004783 l1004786; omega
      have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1004653 l1004761 w1004763 l1004768; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w1004777 w1004778 l1004780 l1004781; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p0 g1 g3 w1004382 l1004641 w1004778 l1004781 w1004783 l1004786; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w1004783 w1004784 l1004786 l1004787; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p0 g1 g5 w1004382 l1004641 w1004778 l1004781 w1004783 l1004786; omega
      have e6 : v 6 = 1 := by clear * - j1 j6 p1 p2 p6 g1 g6 w1004652 l1004760 w1004763 l1004768 w1004777 w1004778 l1004780 l1004781; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p0 g1 g7 w1004382 l1004641 w1004778 l1004781 w1004783 l1004786; omega
      have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p0 g1 g8 w1004382 l1004641 w1004778 l1004781 w1004783 l1004786; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j8 j9 k8 p1 p2 p8 p9 p0 g1 g8 w1004382 l1004641 w1004778 l1004781 w1004783 l1004786; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
  ·
    have l1004788 := L7 (0) (s 2 + q) (by clear * - hs1004654; omega) (by clear * - hs1004654; omega)
    have l1004789 := L7 (0) (s 2 + q - 1) (by clear * - hs1004654; omega) (by clear * - hs1004654; omega)
    have A1004790 := loc2t (s 4 + q)
    have w1004791 := Wc (s 4) (s 4 + q) (by ring)
    have w1004792 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1004793 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004790 (by clear * - m2 m3 hs1004654; omega) (by clear * - hq1 hs1004384; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p0 g0 g1 g8 w1004382 l1004641 w1004653 l1004789 w1004791 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p0 g0 g1 g8 w1004382 l1004641 w1004653 l1004789 w1004791 hR; omega)
    clear A1004790
    have l1004794 := L7 (0) (s 4 + q) (by clear * - hs1004793; omega) (by clear * - hs1004793; omega)
    have l1004795 := L7 (0) (s 4 + q - 1) (by clear * - hs1004793; omega) (by clear * - hs1004793; omega)
    have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004641 w1004653 l1004789 w1004791 l1004794; omega
    have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p0 g1 w1004382 l1004641 w1004653 l1004789 w1004791 l1004794; omega
    have e2 : v 2 = 1 := by clear * - j2 g2 w1004652 w1004653 l1004788 l1004789; omega
    have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p0 g1 g3 w1004382 l1004641 w1004653 l1004789 w1004791 l1004794; omega
    have e4 : v 4 = 1 := by clear * - j4 g4 w1004791 w1004792 l1004794 l1004795; omega
    have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p0 g1 g5 w1004382 l1004641 w1004653 l1004789 w1004791 l1004794; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j5 j6 j7 k5 k7 p1 p2 p5 p6 p7 p0 g1 g6 w1004382 l1004641 w1004653 l1004789 w1004791 l1004794; omega
    have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p0 g1 g7 w1004382 l1004641 w1004653 l1004789 w1004791 l1004794; omega
    have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p0 g1 g8 w1004382 l1004641 w1004653 l1004789 w1004791 l1004794; omega
    have e9 : v 9 = 2 := by clear * - j0 j1 j8 j9 k8 p1 p2 p8 p9 p0 g1 g8 w1004382 l1004641 w1004653 l1004789 w1004791 l1004794; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
  ·
    have l1004796 := L8 (0) (s 2 + q) (by clear * - hs1004654; omega) (by clear * - hs1004654; omega)
    have l1004797 := L8 (0) (s 2 + q - 1) (by clear * - hs1004654; omega) (by clear * - hs1004654; omega)
    have A1004798 := loc2t (s 3 + q)
    have w1004799 := Wc (s 3) (s 3 + q) (by ring)
    have w1004800 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1004801 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - hq1 m2 m3 hs1004384 hs1004654; omega
    clear A1004798
    have l1004802 := L8 (0) (s 3 + q) (by clear * - hs1004801; omega) (by clear * - hs1004801; omega)
    have l1004803 := L8 (0) (s 3 + q - 1) (by clear * - hs1004801; omega) (by clear * - hs1004801; omega)
    have A1004804 := loc2t (s 4 + q)
    have w1004805 := Wc (s 4) (s 4 + q) (by ring)
    have w1004806 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1004807 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - hq1 m2 m3 hs1004647 hs1004654; omega
    clear A1004804
    have l1004808 := L8 (0) (s 4 + q) (by clear * - hs1004807; omega) (by clear * - hs1004807; omega)
    have l1004809 := L8 (0) (s 4 + q - 1) (by clear * - hs1004807; omega) (by clear * - hs1004807; omega)
    have A1004810 := loc2t (s 6 + q)
    have w1004811 := Wc (s 6) (s 6 + q) (by ring)
    have w1004812 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1004813 : s 6 + q = (s 9 + 0 * K) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004810 (by clear * - m2 m3 m4 m5 hs1004654; omega) (by clear * - hq1 m6 m7 hs1004654; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 p7 p8 g7 g8 w1004811 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j5 p1 p2 p5 p6 p0 g0 g1 g5 w1004653 l1004797 w1004805 l1004808 w1004812 hR; omega); (next => clear * - j0 j1 j5 p1 p2 p5 p6 p0 g0 g1 g5 w1004653 l1004797 w1004805 l1004808 w1004812 hR; omega); (next => clear * - j5 j7 j8 p5 p6 p7 p8 g5 g7 g8 w1004805 l1004808 w1004811 w1004812 hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p5 p6 p0 g1 g6 w1004382 l1004641 w1004811 hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p5 p6 p0 g1 g6 w1004382 l1004641 w1004811 hR; omega)
    clear A1004810
    have l1004814 := L9 (0) (s 6 + q) (by clear * - hs1004813; omega) (by clear * - m9 hlast hs1004813; omega)
    have l1004815 := L8 (0) (s 6 + q - 1) (by clear * - m2 m3 m4 m5 hs1004654; omega) (by clear * - hs1004813; omega)
    have A1004816 := loc2t (s 5 + q)
    have w1004817 := Wc (s 5) (s 5 + q) (by ring)
    have w1004818 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1004819 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by clear * - m2 m3 m4 m5 hs1004654 hs1004813; omega
    clear A1004816
    have l1004820 := L8 (0) (s 5 + q) (by clear * - hs1004819; omega) (by clear * - hs1004819; omega)
    have l1004821 := L8 (0) (s 5 + q - 1) (by clear * - hs1004819; omega) (by clear * - hs1004819; omega)
    have A1004822 := loc2u (s 2 - q)
    have w1004823 := Wc (s 2 - q) (s 2) (by ring)
    have w1004824 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1004825 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by clear * - m2 m3 m4 hs1004384 hs1004654 hs1004819; omega
    clear A1004822
    have l1004826 := L8 (-1) (s 2 - q) (by clear * - hs1004825; omega) (by clear * - hs1004825; omega)
    have l1004827 := L8 (-1) (s 2 - q - 1) (by clear * - hs1004825; omega) (by clear * - hs1004825; omega)
    have A1004828 := loc2u (s 3 - q)
    have w1004829 := Wc (s 3 - q) (s 3) (by ring)
    have w1004830 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1004831 : ((s 8 - 1 * K) < s 3 - q ∧ s 3 - q < (s 9 - 1 * K)) := by clear * - m2 m3 m4 hs1004647 hs1004654 hs1004819; omega
    clear A1004828
    have l1004832 := L8 (-1) (s 3 - q) (by clear * - hs1004831; omega) (by clear * - hs1004831; omega)
    have l1004833 := L8 (-1) (s 3 - q - 1) (by clear * - hs1004831; omega) (by clear * - hs1004831; omega)
    have A1004834 := loc2u (s 6 - q)
    have w1004835 := Wc (s 6 - q) (s 6) (by ring)
    have w1004836 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    exfalso; (have hR := rU_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004834 (by clear * - m4 m5 hs1004384; omega) (by clear * - m6 m7 hs1004654; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j5 p1 p2 p5 p6 p0 g0 g1 g5 w1004653 l1004797 w1004805 l1004808 w1004836 hR; omega); (next => clear * - j0 j1 j5 p1 p2 p5 p6 p0 g0 g1 g5 w1004653 l1004797 w1004805 l1004808 w1004836 hR; omega); (next => clear * - j0 j1 j2 j7 j8 k1 p1 p2 p7 p8 p0 g2 g7 g8 w1004382 l1004641 w1004652 l1004796 w1004805 l1004808 w1004835 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004811 l1004814 w1004835 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004811 l1004814 w1004835 hR; omega))

theorem sub1004643 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1004384 : s 9 + q = (s 4 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1004382 := Wc (s 9) (s 9 + q) (by ring)
  have w1004383 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1004641 := L4 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - m4 hs1004384; omega)
  have l1004642 := L3 (1) (s 9 + q - 1) (by clear * - m3 hs1004384; omega) (by clear * - hs1004384; omega)
  have A1004644 := loc2u (s 4 - q)
  have w1004645 := Wc (s 4 - q) (s 4) (by ring)
  have w1004646 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs1004647 : s 4 - q = (s 9 - 1 * K) := by clear * - hs1004384; omega
  clear A1004644
  have l1004648 := L9 (-1) (s 4 - q) (by clear * - hs1004647; omega) (by clear * - m9 hlast hs1004384; omega)
  have l1004649 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hs1004384; omega) (by clear * - hs1004647; omega)
  exact sub1004650 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1004384 hs1004647

theorem sub1004380 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1004381 := loc2t (s 9 + q)
  have w1004382 := Wc (s 9) (s 9 + q) (by ring)
  have w1004383 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1004384 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) ∨ s 9 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) ∨ s 9 + q = (s 4 + 1 * K) ∨ ((s 4 + 1 * K) < s 9 + q ∧ s 9 + q < (s 5 + 1 * K)) ∨ ((s 5 + 1 * K) < s 9 + q ∧ s 9 + q < (s 6 + 1 * K)) ∨ s 9 + q = (s 6 + 1 * K) ∨ ((s 7 + 1 * K) < s 9 + q ∧ s 9 + q < (s 8 + 1 * K)) := by have hR := rT_20_38 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004381 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1004383 hR; omega); (next => clear * - j9 g9 w1004383 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004382 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004382 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j9 p3 g3 g9 w1004382 w1004383 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j9 p5 g5 g9 w1004382 w1004383 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1004383 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1004383 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1004382 hR; omega); (next => clear * - j9 p9 g9 w1004382 hR; omega)
  clear A1004381
  rcases hs1004384 with hs1004384 | hs1004384 | hs1004384 | hs1004384 | hs1004384 | hs1004384 | hs1004384 | hs1004384 | hs1004384
  ·
    have l1004385 := L0 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - hs1004384; omega)
    have l1004386 := L0 (1) (s 9 + q - 1) (by clear * - hs1004384; omega) (by clear * - hs1004384; omega)
    have A1004387 := loc2u (s 2 - q)
    have w1004388 := Wc (s 2 - q) (s 2) (by ring)
    have w1004389 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1004390 : ((s 0 + 0 * K) < s 2 - q ∧ s 2 - q < (s 1 + 0 * K)) := by have hR := rU_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004387 (by clear * - m1 hs1004384; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004389 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004389 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 p2 g2 w1004388 hR; omega); (next => clear * - j2 p2 g2 w1004388 hR; omega)
    clear A1004387
    have l1004391 := L0 (0) (s 2 - q) (by clear * - hs1004390; omega) (by clear * - hs1004390; omega)
    have l1004392 := L0 (0) (s 2 - q - 1) (by clear * - hs1004390; omega) (by clear * - hs1004390; omega)
    have A1004393 := loc2u (s 6 - q)
    have w1004394 := Wc (s 6 - q) (s 6) (by ring)
    have w1004395 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1004396 : ((s 4 + 0 * K) < s 6 - q ∧ s 6 - q < (s 5 + 0 * K)) := by have hR := rU_22_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004393 (by clear * - m2 m3 m4 m5 hs1004390; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1004383 l1004386 w1004394 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1004394 w1004395 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 k3 k5 p2 p3 p4 p5 p6 p0 g2 g4 g6 w1004382 l1004385 w1004394 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1004383 l1004386 w1004388 l1004391 w1004394 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1004383 l1004386 w1004388 l1004391 w1004394 hR; omega); (next => clear * - j3 j6 p3 g3 g6 w1004394 w1004395 hR; omega); (next => clear * - j0 j4 j5 j6 k5 p4 p5 p6 p0 g4 g6 w1004382 l1004385 w1004394 hR; omega); (next => clear * - j0 j3 j5 j7 j8 k5 p3 p5 p6 p7 p8 p9 p0 g3 g7 g8 w1004382 w1004383 l1004385 l1004386 w1004388 l1004391 w1004394 w1004395 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 p6 g6 w1004394 hR; omega); (next => clear * - j6 p6 g6 w1004394 hR; omega)
    clear A1004393
    have l1004397 := L4 (0) (s 6 - q) (by clear * - hs1004396; omega) (by clear * - hs1004396; omega)
    have l1004398 := L4 (0) (s 6 - q - 1) (by clear * - hs1004396; omega) (by clear * - hs1004396; omega)
    have A1004399 := loc2t (s 1 + q)
    have w1004400 := Wc (s 1) (s 1 + q) (by ring)
    have w1004401 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004399 (by clear * - hA m1 m2 m3 m6 m7 m8 hs1004384 hs1004396; omega) (by clear * - m1 m2 m3 hs1004396; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j3 j4 k3 p2 p3 p4 p0 g2 g4 w1004382 l1004385 w1004400 hR; omega); (next => clear * - j1 j7 j8 p1 p6 p7 p8 p9 g1 g7 g8 w1004383 l1004386 w1004394 w1004395 l1004397 l1004398 w1004400 hR; omega); (next => clear * - j1 j7 j8 p1 p6 p7 p8 p9 g1 g7 g8 w1004383 l1004386 w1004394 w1004395 l1004397 l1004398 w1004400 hR; omega))
  ·
    have l1004402 := L2 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - m2 hs1004384; omega)
    have l1004403 := L1 (1) (s 9 + q - 1) (by clear * - m1 hs1004384; omega) (by clear * - hs1004384; omega)
    exact sub1004404 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1004384
  ·
    have l1004573 := L2 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - hs1004384; omega)
    have l1004574 := L2 (1) (s 9 + q - 1) (by clear * - hs1004384; omega) (by clear * - hs1004384; omega)
    have A1004575 := loc2t (s 6 + q)
    have w1004576 := Wc (s 6) (s 6 + q) (by ring)
    have w1004577 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1004578 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_14_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004575 (by clear * - hq1 hq2; omega) (by clear * - m6 m7 m8 hs1004384; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w1004577 hR; omega); (next => clear * - j6 g6 w1004577 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w1004576 w1004577 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1004576 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 p0 g0 g6 w1004576 w1004577 hR; omega); (next => clear * - j0 j7 j8 p7 p8 p9 p0 g0 g7 g8 w1004382 w1004383 l1004573 l1004574 w1004576 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1004576 w1004577 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j6 j7 j8 k3 k5 p1 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g7 g8 w1004382 w1004383 l1004573 l1004574 w1004576 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1004383 l1004574 w1004576 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1004383 l1004574 w1004576 hR; omega)
    clear A1004575
    rcases hs1004578 with hs1004578 | hs1004578 | hs1004578
    ·
      have l1004579 := L7 (0) (s 6 + q) (by clear * - hs1004578; omega) (by clear * - hs1004578; omega)
      have l1004580 := L7 (0) (s 6 + q - 1) (by clear * - hs1004578; omega) (by clear * - hs1004578; omega)
      have A1004581 := loc2t (s 2 + q)
      have w1004582 := Wc (s 2) (s 2 + q) (by ring)
      have w1004583 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1004584 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) := by have hR := rT_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004581 (by clear * - hq1 hq2; omega) (by clear * - m3 m4 m5 hs1004384 hs1004578; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004573 w1004583 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004573 w1004583 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j8 p5 p6 p8 p9 g5 g8 w1004383 l1004574 w1004577 l1004580 w1004582 hR; omega); (next => clear * - j0 j1 j3 j4 k3 p1 p2 p3 p4 p0 g1 g4 w1004382 l1004573 w1004583 hR; omega); (next => clear * - j0 j1 j3 j4 k3 p1 p2 p3 p4 p0 g1 g4 w1004382 l1004573 w1004583 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p6 p8 p9 p0 g0 g1 g8 w1004382 w1004383 l1004573 l1004574 w1004577 l1004580 w1004583 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p6 p8 p9 p0 g0 g1 g8 w1004382 w1004383 l1004573 l1004574 w1004577 l1004580 w1004583 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j6 k3 k5 p1 p2 p3 p4 p5 p6 p0 g1 g4 g6 w1004382 l1004573 w1004582 w1004583 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j6 k3 k5 p1 p2 p3 p4 p5 p6 p0 g1 g4 g6 w1004382 l1004573 w1004577 l1004580 w1004582 w1004583 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p9 p0 g0 g1 g8 w1004382 w1004383 l1004573 l1004574 w1004583 hR; omega)
      clear A1004581
      have l1004585 := L3 (0) (s 2 + q) (by clear * - hs1004584; omega) (by clear * - hs1004584; omega)
      have l1004586 := L3 (0) (s 2 + q - 1) (by clear * - hs1004584; omega) (by clear * - hs1004584; omega)
      have A1004587 := loc2t (s 3 + q)
      have w1004588 := Wc (s 3) (s 3 + q) (by ring)
      have w1004589 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004587 (by clear * - hA m8 hs1004384 hs1004578 hs1004584; omega) (by clear * - m4 m5 hs1004578 hs1004584; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j4 j5 j6 k5 p1 p2 p4 p5 p6 p0 g1 g4 g6 w1004382 l1004573 w1004582 w1004583 l1004585 l1004586 w1004588 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p9 p0 g0 g1 g8 w1004382 w1004383 l1004573 l1004574 w1004583 l1004586 w1004588 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p9 p0 g0 g1 g8 w1004382 w1004383 l1004573 l1004574 w1004583 l1004586 w1004588 hR; omega))
    ·
      have l1004590 := L9 (0) (s 6 + q) (by clear * - hs1004578; omega) (by clear * - m9 hlast hs1004578; omega)
      have l1004591 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1004578; omega) (by clear * - hs1004578; omega)
      have A1004592 := loc2t (s 4 + q)
      have w1004593 := Wc (s 4) (s 4 + q) (by ring)
      have w1004594 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1004595 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004592 (by clear * - hA m3 m6 m7 m8 hs1004384 hs1004578; omega) (by clear * - m4 m5 hs1004578; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j6 p3 p4 p9 g3 g6 w1004383 l1004574 w1004577 l1004591 w1004594 hR; omega); (next => clear * - j3 j6 p3 p4 p9 g3 g6 w1004383 l1004574 w1004577 l1004591 w1004594 hR; omega); (next => clear * - j3 j8 p3 p4 p8 p9 g3 g8 w1004383 l1004574 w1004594 hR; omega); (next => clear * - j3 j8 p3 p4 p8 p9 g3 g8 w1004383 l1004574 w1004594 hR; omega); (next => clear * - hR; omega)
      clear A1004592
      have l1004596 := L8 (0) (s 4 + q) (by clear * - hs1004595; omega) (by clear * - hs1004595; omega)
      have l1004597 := L8 (0) (s 4 + q - 1) (by clear * - hs1004595; omega) (by clear * - hs1004595; omega)
      have A1004598 := loc2t (s 5 + q)
      have w1004599 := Wc (s 5) (s 5 + q) (by ring)
      have w1004600 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1004601 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by clear * - m4 m5 hs1004578 hs1004595; omega
      clear A1004598
      have l1004602 := L8 (0) (s 5 + q) (by clear * - hs1004601; omega) (by clear * - hs1004601; omega)
      have l1004603 := L8 (0) (s 5 + q - 1) (by clear * - hs1004601; omega) (by clear * - hs1004601; omega)
      have A1004604 := loc2u (s 2 - q)
      have w1004605 := Wc (s 2 - q) (s 2) (by ring)
      have w1004606 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs1004607 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by have hR := rU_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004604 (by clear * - m0 m1 m9 hlast hs1004578; omega) (by clear * - hs1004384; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004576 l1004590 w1004606 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004576 l1004590 w1004606 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p9 p0 g0 g1 g8 w1004382 w1004383 l1004573 l1004574 w1004606 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p9 p0 g0 g1 g8 w1004382 w1004383 l1004573 l1004574 w1004606 hR; omega); (next => clear * - hR; omega)
      clear A1004604
      have l1004608 := L8 (-1) (s 2 - q) (by clear * - hs1004607; omega) (by clear * - hs1004384; omega)
      have l1004609 := L8 (-1) (s 2 - q - 1) (by clear * - hs1004607; omega) (by clear * - hs1004384; omega)
      have A1004610 := loc2u (s 6 - q)
      have w1004611 := Wc (s 6 - q) (s 6) (by ring)
      have w1004612 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      exfalso; (have hR := rU_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004610 (by clear * - m3 m4 m5 hs1004384; omega) (by clear * - hA m6 m7 hs1004384 hs1004578 hs1004601; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j5 p1 p2 p5 p6 p0 g0 g1 g5 w1004593 l1004596 w1004606 l1004609 w1004612 hR; omega); (next => clear * - j0 j1 j5 p1 p2 p5 p6 p0 g0 g1 g5 w1004593 l1004596 w1004606 l1004609 w1004612 hR; omega); (next => clear * - j0 j7 j8 p7 p8 p9 p0 g0 g7 g8 w1004382 w1004383 l1004573 l1004574 w1004611 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004576 l1004590 w1004611 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004576 l1004590 w1004611 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1004383 l1004574 w1004611 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1004383 l1004574 w1004611 hR; omega))
    ·
      have l1004613 := L9 (0) (s 6 + q) (by clear * - hs1004578; omega) (by clear * - hs1004578; omega)
      have l1004614 := L9 (0) (s 6 + q - 1) (by clear * - hs1004578; omega) (by clear * - hs1004578; omega)
      have A1004615 := loc2t (s 4 + q)
      have w1004616 := Wc (s 4) (s 4 + q) (by ring)
      have w1004617 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1004618 : s 4 + q = (s 9 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004615 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 hs1004578; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w1004617 hR; omega); (next => clear * - j4 g4 w1004617 hR; omega); (next => clear * - j3 j7 j8 p3 p4 p6 p7 p8 p9 g3 g7 g8 w1004383 l1004574 w1004576 w1004577 l1004613 l1004614 w1004617 hR; omega); (next => clear * - j3 j7 j8 p3 p4 p6 p7 p8 p9 g3 g7 g8 w1004383 l1004574 w1004576 w1004577 l1004613 l1004614 w1004617 hR; omega); (next => clear * - j3 j6 p3 p4 g3 g6 w1004382 l1004573 w1004577 l1004614 w1004617 hR; omega); (next => clear * - j3 j6 p3 p4 g3 g6 w1004382 l1004573 w1004577 l1004614 w1004617 hR; omega); (next => clear * - j3 j8 p3 p4 p8 p9 g3 g8 w1004383 l1004574 w1004617 hR; omega); (next => clear * - j3 j8 p3 p4 p8 p9 g3 g8 w1004383 l1004574 w1004617 hR; omega); (next => clear * - j5 j7 j8 p5 p6 p7 p8 g5 g7 g8 w1004576 w1004577 l1004613 l1004614 w1004616 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 j8 p3 p4 p7 p8 p9 g3 g7 g8 w1004383 l1004574 w1004576 l1004613 w1004617 hR; omega)
      clear A1004615
      have l1004619 := L9 (0) (s 4 + q) (by clear * - hs1004618; omega) (by clear * - m4 m5 hs1004578; omega)
      have l1004620 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs1004618; omega) (by clear * - hs1004618; omega)
      have A1004621 := loc2t (s 5 + q)
      have w1004622 := Wc (s 5) (s 5 + q) (by ring)
      have w1004623 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1004624 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m4 m5 hs1004578 hs1004618; omega
      clear A1004621
      have l1004625 := L9 (0) (s 5 + q) (by clear * - hs1004624; omega) (by clear * - hs1004624; omega)
      have l1004626 := L9 (0) (s 5 + q - 1) (by clear * - hs1004624; omega) (by clear * - hs1004624; omega)
      have A1004627 := loc2u (s 2 - q)
      have w1004628 := Wc (s 2 - q) (s 2) (by ring)
      have w1004629 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs1004630 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by have hR := rU_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004627 (by clear * - m0 m1 hs1004578; omega) (by clear * - hs1004384; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004576 l1004613 w1004629 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004576 l1004613 w1004629 hR; omega); (next => clear * - j0 j1 j6 j7 k7 p1 p2 p7 p0 g1 g6 w1004577 l1004614 w1004629 hR; omega); (next => clear * - j0 j1 j6 j7 k7 p1 p2 p7 p0 g1 g6 w1004577 l1004614 w1004629 hR; omega); (next => clear * - hR; omega)
      clear A1004627
      have l1004631 := L8 (-1) (s 2 - q) (by clear * - hs1004630; omega) (by clear * - hs1004384; omega)
      have l1004632 := L8 (-1) (s 2 - q - 1) (by clear * - hs1004630; omega) (by clear * - hs1004384; omega)
      have A1004633 := loc2u (s 4 - q)
      have w1004634 := Wc (s 4 - q) (s 4) (by ring)
      have w1004635 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (have hR := rU_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004633 (by clear * - m3 hs1004384; omega) (by clear * - hA m0 m1 hs1004384 hs1004578 hs1004618; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 p1 p2 p3 p4 p9 p0 g0 g1 g3 w1004383 l1004574 w1004629 l1004632 w1004635 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p4 p9 p0 g0 g1 g3 w1004383 l1004574 w1004629 l1004632 w1004635 hR; omega); (next => clear * - j0 j5 p5 p6 p0 g0 g5 w1004577 l1004614 w1004634 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004616 l1004619 w1004634 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004616 l1004619 w1004634 hR; omega); (next => clear * - j0 j1 j5 p1 p2 p5 p6 p9 p0 g0 g1 g5 w1004383 l1004574 w1004577 l1004614 w1004629 l1004632 w1004634 hR; omega); (next => clear * - j0 j1 j5 p1 p2 p5 p6 p9 p0 g0 g1 g5 w1004383 l1004574 w1004577 l1004614 w1004629 l1004632 w1004634 hR; omega))
  ·
    have l1004636 := L3 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - hs1004384; omega)
    have l1004637 := L3 (1) (s 9 + q - 1) (by clear * - hs1004384; omega) (by clear * - hs1004384; omega)
    have A1004638 := loc2t (s 2 + q)
    have w1004639 := Wc (s 2) (s 2 + q) (by ring)
    have w1004640 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004638 (by clear * - m0 m1 m9 hlast hs1004384; omega) (by clear * - hq1 m2 hs1004384; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004636 w1004640 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004636 w1004640 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1004382 l1004636 w1004639 w1004640 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1004382 l1004636 w1004640 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1004382 l1004636 w1004639 w1004640 hR; omega); (next => clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 p0 g1 g4 w1004382 l1004636 w1004640 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1004382 l1004636 w1004639 w1004640 hR; omega); (next => clear * - j0 j1 j4 j5 j6 k5 p1 p2 p4 p5 p6 p0 g1 g4 g6 w1004382 l1004636 w1004640 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1004382 l1004636 w1004639 w1004640 hR; omega); (next => clear * - j0 j1 j4 j5 j6 j7 j8 k5 k7 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g8 w1004382 w1004383 l1004636 l1004637 w1004640 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1004382 l1004636 w1004639 w1004640 hR; omega))
  ·
    have l1004641 := L4 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - m4 hs1004384; omega)
    have l1004642 := L3 (1) (s 9 + q - 1) (by clear * - m3 hs1004384; omega) (by clear * - hs1004384; omega)
    exact sub1004643 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1004384
  ·
    have l1004837 := L4 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - hs1004384; omega)
    have l1004838 := L4 (1) (s 9 + q - 1) (by clear * - hs1004384; omega) (by clear * - hs1004384; omega)
    have A1004839 := loc2u (s 6 - q)
    have w1004840 := Wc (s 6 - q) (s 6) (by ring)
    have w1004841 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1004842 : s 6 - q = (s 2 + 0 * K) := by have hR := rU_20_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004839 (by clear * - m5 hs1004384; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j7 j8 p5 p6 p7 p8 p9 g5 g7 g8 w1004383 l1004838 w1004840 w1004841 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w1004840 w1004841 hR; omega); (next => clear * - j5 j7 j8 p5 p6 p7 p8 p9 g5 g7 g8 w1004383 l1004838 w1004840 w1004841 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1004840 w1004841 hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p5 p6 p0 g1 g6 w1004382 l1004837 w1004840 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j7 j8 p5 p6 p7 p8 p9 g5 g7 g8 w1004383 l1004838 w1004840 w1004841 hR; omega); (next => clear * - j3 j6 p3 g3 g6 w1004840 w1004841 hR; omega); (next => clear * - j4 j7 j8 p4 p7 p8 p9 g4 g7 g8 w1004383 l1004838 w1004840 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1004383 l1004838 w1004840 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1004383 l1004838 w1004840 hR; omega); (next => clear * - j6 p6 g6 w1004840 hR; omega); (next => clear * - j6 p6 g6 w1004840 hR; omega)
    clear A1004839
    have l1004843 := L2 (0) (s 6 - q) (by clear * - hs1004842; omega) (by clear * - m2 hs1004842; omega)
    have l1004844 := L1 (0) (s 6 - q - 1) (by clear * - m1 hs1004842; omega) (by clear * - hs1004842; omega)
    have A1004845 := loc2t (s 0 + q)
    have w1004846 := Wc (s 0) (s 0 + q) (by ring)
    have w1004847 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1004848 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004845 (by clear * - m9 hlast hs1004384; omega) (by clear * - m0 m1 hs1004842; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j7 j8 k3 p3 p4 p7 p8 p9 p0 g4 g7 g8 w1004382 w1004383 l1004837 l1004838 w1004840 l1004843 w1004846 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p6 g0 g1 w1004841 l1004844 w1004847 hR; omega)
    clear A1004845
    have l1004849 := L5 (0) (s 0 + q) (by clear * - hs1004848; omega) (by clear * - m0 m1 hs1004842; omega)
    have l1004850 := L4 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1004384; omega) (by clear * - hs1004848; omega)
    have A1004851 := loc2t (s 1 + q)
    have w1004852 := Wc (s 1) (s 1 + q) (by ring)
    have w1004853 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1004854 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs1004842 hs1004848; omega
    clear A1004851
    have l1004855 := L5 (0) (s 1 + q) (by clear * - hs1004854; omega) (by clear * - hs1004854; omega)
    have l1004856 := L5 (0) (s 1 + q - 1) (by clear * - hs1004854; omega) (by clear * - hs1004854; omega)
    have A1004857 := loc2t (s 2 + q)
    have w1004858 := Wc (s 2) (s 2 + q) (by ring)
    have w1004859 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1004860 : s 2 + q = (s 6 + 0 * K) := by clear * - hs1004842; omega
    clear A1004857
    have l1004861 := L6 (0) (s 2 + q) (by clear * - hs1004842; omega) (by clear * - m6 hs1004842; omega)
    have l1004862 := L5 (0) (s 2 + q - 1) (by clear * - m1 hs1004854; omega) (by clear * - hs1004842; omega)
    have A1004863 := loc2t (s 3 + q)
    have w1004864 := Wc (s 3) (s 3 + q) (by ring)
    have w1004865 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1004866 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004863 (by clear * - m2 hs1004842; omega) (by clear * - hq1 m3 hs1004384; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j4 j7 j8 p4 p7 p8 p9 g4 g7 g8 w1004383 l1004838 w1004864 hR; omega); (next => clear * - j4 j8 p4 p8 p9 g4 g8 w1004383 l1004838 w1004864 hR; omega); (next => clear * - j4 j8 p4 p8 p9 g4 g8 w1004383 l1004838 w1004864 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p3 p7 p8 g7 g8 w1004840 l1004843 w1004865 hR; omega)
    clear A1004863
    have l1004867 := L8 (0) (s 3 + q) (by clear * - hs1004866; omega) (by clear * - hq1 m3 hs1004384; omega)
    have l1004868 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs1004866; omega) (by clear * - hs1004866; omega)
    have A1004869 := loc2t (s 4 + q)
    have w1004870 := Wc (s 4) (s 4 + q) (by ring)
    have w1004871 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1004872 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - hq1 m3 hs1004384 hs1004866; omega
    clear A1004869
    have l1004873 := L8 (0) (s 4 + q) (by clear * - hs1004872; omega) (by clear * - hs1004872; omega)
    have l1004874 := L8 (0) (s 4 + q - 1) (by clear * - hs1004872; omega) (by clear * - hs1004872; omega)
    have A1004875 := loc2t (s 5 + q)
    have w1004876 := Wc (s 5) (s 5 + q) (by ring)
    have w1004877 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004875 (by clear * - hs1004384 hs1004872; omega) (by clear * - hq1 hs1004848; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j3 j4 j7 j8 k3 p1 p3 p4 p6 p7 p8 p9 p0 g1 g4 g7 g8 w1004382 w1004383 l1004837 l1004838 w1004840 w1004841 l1004843 l1004844 w1004876 hR; omega); (next => clear * - j0 j1 p1 p6 p0 g0 g1 w1004841 l1004844 w1004876 hR; omega); (next => clear * - j0 j1 p1 p6 p0 g0 g1 w1004841 l1004844 w1004876 hR; omega))
  ·
    have l1004878 := L5 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - hs1004384; omega)
    have l1004879 := L5 (1) (s 9 + q - 1) (by clear * - hs1004384; omega) (by clear * - hs1004384; omega)
    have A1004880 := loc2t (s 2 + q)
    have w1004881 := Wc (s 2) (s 2 + q) (by ring)
    have w1004882 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1004883 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004880 (by clear * - m0 m1 m9 hlast hs1004384; omega) (by clear * - hq1 m2 m3 m4 hs1004384; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004878 w1004882 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004878 w1004882 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 p0 g0 g1 g6 w1004382 l1004878 w1004882 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 p0 g0 g1 g6 w1004382 l1004878 w1004882 hR; omega); (next => clear * - j0 j1 j6 j7 k7 p1 p2 p6 p7 p0 g1 g6 w1004382 l1004878 w1004882 hR; omega); (next => clear * - j0 j1 j6 j7 k7 p1 p2 p6 p7 p0 g1 g6 w1004382 l1004878 w1004882 hR; omega); (next => clear * - hR; omega)
    clear A1004880
    have l1004884 := L8 (0) (s 2 + q) (by clear * - hs1004883; omega) (by clear * - hs1004883; omega)
    have l1004885 := L8 (0) (s 2 + q - 1) (by clear * - hs1004883; omega) (by clear * - hs1004883; omega)
    have A1004886 := loc2t (s 3 + q)
    have w1004887 := Wc (s 3) (s 3 + q) (by ring)
    have w1004888 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1004889 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - hq1 m2 m3 m4 hs1004384 hs1004883; omega
    clear A1004886
    have l1004890 := L8 (0) (s 3 + q) (by clear * - hs1004889; omega) (by clear * - hs1004889; omega)
    have l1004891 := L8 (0) (s 3 + q - 1) (by clear * - hs1004889; omega) (by clear * - hs1004889; omega)
    have A1004892 := loc2t (s 4 + q)
    have w1004893 := Wc (s 4) (s 4 + q) (by ring)
    have w1004894 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004892 (by clear * - m2 m3 hs1004883; omega) (by clear * - hq1 m4 hs1004384; omega); clear * - j0 j1 j5 p1 p2 p5 p0 g0 g1 g5 w1004382 l1004878 w1004882 l1004885 w1004893 hR; omega)
  ·
    have l1004895 := L6 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - m6 hs1004384; omega)
    have l1004896 := L5 (1) (s 9 + q - 1) (by clear * - m5 hs1004384; omega) (by clear * - hs1004384; omega)
    have A1004897 := loc2t (s 6 + q)
    have w1004898 := Wc (s 6) (s 6 + q) (by ring)
    have w1004899 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1004900 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004897 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1004384; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j6 g6 w1004899 hR; omega); (next => clear * - j6 g6 w1004899 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1004898 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1004898 hR; omega)
    clear A1004897
    have l1004901 := L7 (0) (s 6 + q) (by clear * - hs1004900; omega) (by clear * - hs1004900; omega)
    have l1004902 := L7 (0) (s 6 + q - 1) (by clear * - hs1004900; omega) (by clear * - hs1004900; omega)
    have A1004903 := loc2t (s 1 + q)
    have w1004904 := Wc (s 1) (s 1 + q) (by ring)
    have w1004905 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1004906 : s 1 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004903 (by clear * - m0 m9 hlast hs1004384; omega) (by clear * - m1 m2 m3 m4 m5 hs1004900; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 p1 p0 g0 g1 w1004382 l1004895 w1004904 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A1004903
    rcases hs1004906 with hs1004906 | hs1004906
    ·
      have l1004907 := L7 (0) (s 1 + q) (by clear * - hs1004906; omega) (by clear * - m1 m2 m3 m4 m5 hs1004900; omega)
      have l1004908 := L6 (0) (s 1 + q - 1) (by clear * - m0 m9 hlast hs1004384; omega) (by clear * - hs1004906; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1004382 l1004895 w1004905 l1004908; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p1 p0 g1 w1004382 l1004895 w1004905 l1004908; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k5 p1 p2 p3 p4 p5 p6 p0 g2 g4 g6 w1004382 l1004895 w1004905 l1004908; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w1004382 l1004895 w1004905 l1004908; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k5 p1 p2 p3 p4 p5 p6 p0 g2 g4 g6 w1004382 l1004895 w1004905 l1004908; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1004382 l1004895 w1004905 l1004908; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w1004898 w1004899 l1004901 l1004902; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w1004382 l1004895 w1004905 l1004908; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1004382 l1004895 w1004905 l1004908; omega
      have e9 : v 9 = 2 := by clear * - j0 j7 j8 j9 p1 p6 p7 p8 p9 p0 g0 g7 g8 w1004382 w1004383 l1004895 l1004896 w1004898 w1004899 l1004901 l1004902 w1004905 l1004908; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
    ·
      have l1004909 := L7 (0) (s 1 + q) (by clear * - hs1004906; omega) (by clear * - hs1004906; omega)
      have l1004910 := L7 (0) (s 1 + q - 1) (by clear * - hs1004906; omega) (by clear * - hs1004906; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p0 g0 g1 w1004382 l1004895 w1004898 l1004901 w1004904 l1004909; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p0 g1 w1004382 l1004895 w1004898 l1004901 w1004904 l1004909; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k5 p1 p2 p3 p4 p5 p6 p0 g1 g2 g4 g6 w1004382 l1004895 w1004898 l1004901 w1004904 l1004909; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p0 g1 g3 w1004382 l1004895 w1004898 l1004901 w1004904 l1004909; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k5 p1 p2 p3 p4 p5 p6 p0 g1 g2 g4 g6 w1004382 l1004895 w1004898 l1004901 w1004904 l1004909; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p0 g1 g5 w1004382 l1004895 w1004898 l1004901 w1004904 l1004909; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w1004898 w1004899 l1004901 l1004902; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p0 g1 g7 w1004382 l1004895 w1004898 l1004901 w1004904 l1004909; omega
      have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p0 g1 g8 w1004382 l1004895 w1004898 l1004901 w1004904 l1004909; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j8 j9 p1 p6 p8 p9 p0 g0 g1 g8 w1004382 w1004383 l1004895 l1004896 w1004898 w1004899 l1004901 l1004902 w1004904 l1004909; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T31
  ·
    have l1004911 := L7 (1) (s 9 + q) (by clear * - hs1004384; omega) (by clear * - hs1004384; omega)
    have l1004912 := L7 (1) (s 9 + q - 1) (by clear * - hs1004384; omega) (by clear * - hs1004384; omega)
    have A1004913 := loc2t (s 2 + q)
    have w1004914 := Wc (s 2) (s 2 + q) (by ring)
    have w1004915 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1004916 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004913 (by clear * - m0 m1 m9 hlast hs1004384; omega) (by clear * - hq1 m2 m3 m4 m5 m6 hs1004384; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004911 w1004915 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1004382 l1004911 w1004915 hR; omega); (next => clear * - hR; omega)
    clear A1004913
    have l1004917 := L8 (0) (s 2 + q) (by clear * - hs1004916; omega) (by clear * - hs1004916; omega)
    have l1004918 := L8 (0) (s 2 + q - 1) (by clear * - hs1004916; omega) (by clear * - hs1004916; omega)
    have A1004919 := loc2t (s 3 + q)
    have w1004920 := Wc (s 3) (s 3 + q) (by ring)
    have w1004921 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1004922 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - hq1 m2 m3 m4 m5 m6 hs1004384 hs1004916; omega
    clear A1004919
    have l1004923 := L8 (0) (s 3 + q) (by clear * - hs1004922; omega) (by clear * - hs1004922; omega)
    have l1004924 := L8 (0) (s 3 + q - 1) (by clear * - hs1004922; omega) (by clear * - hs1004922; omega)
    have A1004925 := loc2t (s 4 + q)
    have w1004926 := Wc (s 4) (s 4 + q) (by ring)
    have w1004927 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1004928 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - hq1 m2 m3 m4 m5 m6 hs1004384 hs1004916; omega
    clear A1004925
    have l1004929 := L8 (0) (s 4 + q) (by clear * - hs1004928; omega) (by clear * - hs1004928; omega)
    have l1004930 := L8 (0) (s 4 + q - 1) (by clear * - hs1004928; omega) (by clear * - hs1004928; omega)
    have A1004931 := loc2t (s 5 + q)
    have w1004932 := Wc (s 5) (s 5 + q) (by ring)
    have w1004933 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1004934 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by clear * - hq1 m2 m3 m4 m5 m6 hs1004384 hs1004916; omega
    clear A1004931
    have l1004935 := L8 (0) (s 5 + q) (by clear * - hs1004934; omega) (by clear * - hs1004934; omega)
    have l1004936 := L8 (0) (s 5 + q - 1) (by clear * - hs1004934; omega) (by clear * - hs1004934; omega)
    have A1004937 := loc2t (s 6 + q)
    have w1004938 := Wc (s 6) (s 6 + q) (by ring)
    have w1004939 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004937 (by clear * - m2 m3 m4 m5 hs1004916; omega) (by clear * - hq1 m6 hs1004384; omega); clear * - j0 j1 j7 p1 p2 p7 p0 g0 g1 g7 w1004382 l1004911 w1004915 l1004918 w1004938 hR; omega)
theorem sub2002054 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2002055 := loc2t (s 2 + q)
  have w2002056 := Wc (s 2) (s 2 + q) (by ring)
  have w2002057 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs2002058 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by have hR := rT_6_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002055 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w2002057 hR; omega); (next => clear * - j2 g2 w2002057 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j5 p5 g2 g5 w2002056 w2002057 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p7 g2 g7 w2002056 w2002057 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g6 g8 g9 w2002057 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j6 j7 j8 j9 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g8 g9 w2002056 w2002057 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2002057 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2002057 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 p2 g2 w2002056 hR; omega); (next => clear * - j2 p2 g2 w2002056 hR; omega)
  clear A2002055
  rcases hs2002058 with hs2002058 | hs2002058 | hs2002058 | hs2002058 | hs2002058 | hs2002058 | hs2002058 | hs2002058 | hs2002058
  ·
    have l2002059 := L3 (0) (s 2 + q) (by clear * - hs2002058; omega) (by clear * - hs2002058; omega)
    have l2002060 := L3 (0) (s 2 + q - 1) (by clear * - hs2002058; omega) (by clear * - hs2002058; omega)
    have A2002061 := loc2t (s 8 + q)
    have w2002062 := Wc (s 8) (s 8 + q) (by ring)
    have w2002063 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2002064 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) := by have hR := rT_18_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002061 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m8 m9 hlast hs2002058; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2002063 hR; omega); (next => clear * - j8 g8 w2002063 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p0 g0 g8 w2002062 w2002063 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2002062 hR; omega); (next => clear * - j1 j8 p1 g1 g8 w2002062 w2002063 hR; omega); (next => clear * - j0 j1 j2 j4 j5 j6 j7 j8 j9 k5 k7 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g6 g8 g9 w2002056 l2002059 w2002062 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2002056 w2002057 l2002059 l2002060 w2002062 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2002056 w2002057 l2002059 l2002060 w2002062 hR; omega); (next => clear * - j2 j8 g2 g8 w2002057 l2002060 w2002062 w2002063 hR; omega); (next => clear * - j0 j1 j4 j5 j6 j7 j8 j9 k5 k7 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g8 g9 w2002057 l2002060 w2002062 hR; omega)
    clear A2002061
    have l2002065 := L9 (0) (s 8 + q) (by clear * - hs2002064; omega) (by clear * - hs2002064; omega)
    have l2002066 := L9 (0) (s 8 + q - 1) (by clear * - hs2002064; omega) (by clear * - hs2002064; omega)
    have A2002067 := loc2t (s 4 + q)
    have w2002068 := Wc (s 4) (s 4 + q) (by ring)
    have w2002069 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002067 (by clear * - hA m0 m1 m4 m5 m6 m7 hs2002058 hs2002064; omega) (by clear * - m4 m5 m6 m7 hs2002064; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w2002057 l2002060 w2002062 l2002065 w2002069 hR; omega); (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w2002057 l2002060 w2002062 l2002065 w2002069 hR; omega); (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w2002057 l2002060 w2002069 hR; omega))
  ·
    have l2002070 := L4 (0) (s 2 + q) (by clear * - hs2002058; omega) (by clear * - m4 hs2002058; omega)
    have l2002071 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs2002058; omega) (by clear * - hs2002058; omega)
    have A2002072 := loc2t (s 8 + q)
    have w2002073 := Wc (s 8) (s 8 + q) (by ring)
    have w2002074 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2002075 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) := by have hR := rT_18_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002072 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m8 m9 hlast hs2002058; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2002074 hR; omega); (next => clear * - j8 g8 w2002074 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p0 g0 g8 w2002073 w2002074 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2002073 hR; omega); (next => clear * - j1 j8 p1 g1 g8 w2002073 w2002074 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g6 g8 g9 w2002073 hR; omega); (next => clear * - j0 j1 j3 j9 k3 p1 p2 p3 p9 p0 g1 g9 w2002057 l2002071 w2002073 hR; omega); (next => clear * - j0 j1 j3 j9 k3 p1 p2 p3 p9 p0 g1 g9 w2002057 l2002071 w2002073 hR; omega); (next => clear * - j2 j8 g2 g8 w2002057 l2002071 w2002073 w2002074 hR; omega); (next => clear * - j0 j1 j4 j5 j6 j7 j8 j9 k5 k7 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g8 g9 w2002057 l2002071 w2002073 hR; omega)
    clear A2002072
    have l2002076 := L9 (0) (s 8 + q) (by clear * - hs2002075; omega) (by clear * - hs2002075; omega)
    have l2002077 := L9 (0) (s 8 + q - 1) (by clear * - hs2002075; omega) (by clear * - hs2002075; omega)
    have A2002078 := loc2t (s 4 + q)
    have w2002079 := Wc (s 4) (s 4 + q) (by ring)
    have w2002080 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002078 (by clear * - hA m0 m1 m2 m3 hs2002058 hs2002075; omega) (by clear * - m4 m5 m6 m7 hs2002075; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w2002057 l2002071 w2002073 l2002076 w2002080 hR; omega); (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w2002057 l2002071 w2002073 l2002076 w2002080 hR; omega); (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w2002057 l2002071 w2002080 hR; omega))
  ·
    have l2002081 := L4 (0) (s 2 + q) (by clear * - hs2002058; omega) (by clear * - hs2002058; omega)
    have l2002082 := L4 (0) (s 2 + q - 1) (by clear * - hs2002058; omega) (by clear * - hs2002058; omega)
    have A2002083 := loc2t (s 0 + q)
    have w2002084 := Wc (s 0) (s 0 + q) (by ring)
    have w2002085 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_2_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002083 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 hs2002058; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j4 k3 p3 p4 g2 g4 w2002057 l2002082 w2002085 hR; omega); (next => clear * - j0 j2 j3 j4 k3 p3 p4 g2 g4 w2002057 l2002082 w2002085 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w2002085 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w2002085 hR; omega); (next => clear * - j0 j1 j3 j4 k3 p1 p2 p3 p4 g1 g4 w2002057 l2002082 w2002085 hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w2002057 l2002082 w2002084 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w2002056 w2002057 l2002081 l2002082 w2002085 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w2002056 w2002057 l2002081 l2002082 w2002085 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w2002057 l2002082 w2002085 hR; omega))
  ·
    have l2002086 := L5 (0) (s 2 + q) (by clear * - hs2002058; omega) (by clear * - hs2002058; omega)
    have l2002087 := L5 (0) (s 2 + q - 1) (by clear * - hs2002058; omega) (by clear * - hs2002058; omega)
    have A2002088 := loc2t (s 8 + q)
    have w2002089 := Wc (s 8) (s 8 + q) (by ring)
    have w2002090 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2002091 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) := by have hR := rT_18_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002088 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m8 m9 hlast hs2002058; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2002090 hR; omega); (next => clear * - j8 g8 w2002090 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p0 g0 g8 w2002089 w2002090 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2002089 hR; omega); (next => clear * - j1 j8 p1 g1 g8 w2002089 w2002090 hR; omega); (next => clear * - j0 j1 j2 j6 j7 j8 j9 k7 p1 p2 p6 p7 p8 p9 p0 g1 g2 g6 g8 g9 w2002056 l2002086 w2002089 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2002056 w2002057 l2002086 l2002087 w2002089 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2002056 w2002057 l2002086 l2002087 w2002089 hR; omega); (next => clear * - j3 j8 p3 g3 g8 w2002089 w2002090 hR; omega); (next => clear * - j0 j1 j3 j6 j7 j8 j9 k7 p1 p2 p3 p6 p7 p8 p9 p0 g1 g3 g6 g8 g9 w2002056 w2002057 l2002086 l2002087 w2002089 hR; omega); (next => clear * - j0 j1 j5 j9 k5 p1 p2 p5 p9 p0 g1 g9 w2002057 l2002087 w2002089 hR; omega); (next => clear * - j0 j1 j5 j9 k5 p1 p2 p5 p9 p0 g1 g9 w2002057 l2002087 w2002089 hR; omega); (next => clear * - j5 j8 p5 g5 g8 w2002089 w2002090 hR; omega); (next => clear * - j0 j1 j6 j7 j8 j9 k7 p1 p2 p6 p7 p8 p9 p0 g1 g6 g8 g9 w2002057 l2002087 w2002089 hR; omega)
    clear A2002088
    have l2002092 := L9 (0) (s 8 + q) (by clear * - hs2002091; omega) (by clear * - hs2002091; omega)
    have l2002093 := L9 (0) (s 8 + q - 1) (by clear * - hs2002091; omega) (by clear * - hs2002091; omega)
    have A2002094 := loc2t (s 3 + q)
    have w2002095 := Wc (s 3) (s 3 + q) (by ring)
    have w2002096 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2002097 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002094 (by clear * - m2 hs2002058; omega) (by clear * - m3 m4 m6 m7 hs2002058 hs2002091; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j6 p3 p6 g3 g6 w2002056 l2002086 w2002095 hR; omega); (next => clear * - j3 j6 p3 p6 g3 g6 w2002056 l2002086 w2002095 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p8 p0 g0 g1 g3 w2002056 w2002057 l2002086 l2002087 w2002090 l2002093 w2002095 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p8 p0 g0 g1 g3 w2002056 w2002057 l2002086 l2002087 w2002090 l2002093 w2002095 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w2002056 w2002057 l2002086 l2002087 w2002089 l2002092 w2002095 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w2002056 w2002057 l2002086 l2002087 w2002089 l2002092 w2002095 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w2002056 w2002057 l2002086 l2002087 w2002095 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w2002056 w2002057 l2002086 l2002087 w2002095 hR; omega)
    clear A2002094
    have l2002098 := L5 (0) (s 3 + q) (by clear * - hs2002097; omega) (by clear * - hs2002097; omega)
    have l2002099 := L5 (0) (s 3 + q - 1) (by clear * - hs2002097; omega) (by clear * - hs2002097; omega)
    have A2002100 := loc2t (s 4 + q)
    have w2002101 := Wc (s 4) (s 4 + q) (by ring)
    have w2002102 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2002103 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002100 (by clear * - m2 m3 hs2002058; omega) (by clear * - m4 m6 m7 hs2002058 hs2002091; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j5 j7 k5 p1 p2 p5 p7 p8 p0 g1 g7 w2002057 l2002087 w2002090 l2002093 w2002101 hR; omega); (next => clear * - j3 j6 p3 p4 p6 g3 g6 w2002056 l2002086 w2002102 hR; omega); (next => clear * - j3 j6 p3 p4 p6 g3 g6 w2002056 l2002086 w2002102 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p4 p8 p0 g0 g1 g3 w2002056 w2002057 l2002086 l2002087 w2002090 l2002093 w2002102 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p4 p8 p0 g0 g1 g3 w2002056 w2002057 l2002086 l2002087 w2002090 l2002093 w2002102 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p4 p0 g0 g1 g3 w2002056 w2002057 l2002086 l2002087 w2002089 l2002092 w2002102 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p4 p0 g0 g1 g3 w2002056 w2002057 l2002086 l2002087 w2002089 l2002092 w2002102 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p4 p0 g0 g1 g3 w2002056 w2002057 l2002086 l2002087 w2002102 hR; omega)
    clear A2002100
    have l2002104 := L5 (0) (s 4 + q) (by clear * - hs2002103; omega) (by clear * - hs2002103; omega)
    have l2002105 := L5 (0) (s 4 + q - 1) (by clear * - hs2002103; omega) (by clear * - hs2002103; omega)
    have A2002106 := loc2t (s 5 + q)
    have w2002107 := Wc (s 5) (s 5 + q) (by ring)
    have w2002108 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2002109 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002106 (by clear * - hq1 hq2; omega) (by clear * - m6 m7 hs2002058 hs2002091; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 p6 g6 w2002107 hR; omega); (next => clear * - j6 p6 g6 w2002107 hR; omega); (next => clear * - j0 j1 p1 p2 p8 p0 g0 g1 w2002057 l2002087 w2002090 l2002093 w2002107 hR; omega); (next => clear * - j0 j1 p1 p2 p8 p0 g0 g1 w2002057 l2002087 w2002090 l2002093 w2002107 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2002057 l2002087 w2002089 l2002092 w2002107 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2002057 l2002087 w2002089 l2002092 w2002107 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2002057 l2002087 w2002107 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2002057 l2002087 w2002107 hR; omega)
    clear A2002106
    have l2002110 := L5 (0) (s 5 + q) (by clear * - hs2002109; omega) (by clear * - hs2002109; omega)
    have l2002111 := L5 (0) (s 5 + q - 1) (by clear * - hs2002109; omega) (by clear * - hs2002109; omega)
    have A2002112 := loc2t (s 0 + q)
    have w2002113 := Wc (s 0) (s 0 + q) (by ring)
    have w2002114 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002112 (by clear * - hA m6 m7 hs2002091 hs2002109; omega) (by clear * - m0 m1 m2 m3 m4 hs2002109; omega); clear * - j0 j1 p1 p2 g0 g1 w2002057 l2002087 w2002114 hR; omega)
  ·
    have l2002115 := L6 (0) (s 2 + q) (by clear * - hs2002058; omega) (by clear * - m6 hs2002058; omega)
    have l2002116 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs2002058; omega) (by clear * - hs2002058; omega)
    have A2002117 := loc2u (s 6 - q)
    have w2002118 := Wc (s 6 - q) (s 6) (by ring)
    have w2002119 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs2002120 : s 6 - q = (s 2 + 0 * K) := by clear * - hs2002058; omega
    clear A2002117
    have l2002121 := L2 (0) (s 6 - q) (by clear * - hs2002058; omega) (by clear * - m2 hs2002058; omega)
    have l2002122 := L1 (0) (s 6 - q - 1) (by clear * - m1 hs2002058; omega) (by clear * - hs2002058; omega)
    have A2002123 := loc2u (s 8 - q)
    have w2002124 := Wc (s 8 - q) (s 8) (by ring)
    have w2002125 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs2002126 : ((s 2 + 0 * K) < s 8 - q ∧ s 8 - q < (s 3 + 0 * K)) ∨ ((s 6 + 0 * K) < s 8 - q ∧ s 8 - q < (s 7 + 0 * K)) := by have hR := rU_26_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002123 (by clear * - m6 m7 hs2002058; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j8 p3 g3 g8 w2002124 w2002125 hR; omega); (next => clear * - j0 j1 j4 j5 j9 k5 p1 p2 p4 p5 p9 p0 g1 g4 g9 w2002057 l2002116 w2002124 hR; omega); (next => clear * - j0 j1 j5 j9 k5 p1 p2 p5 p9 p0 g1 g9 w2002057 l2002116 w2002124 hR; omega); (next => clear * - j0 j1 j5 j9 k5 p1 p2 p5 p9 p0 g1 g9 w2002057 l2002116 w2002124 hR; omega); (next => clear * - j5 j8 p5 g5 g8 w2002124 w2002125 hR; omega); (next => clear * - j0 j1 j6 j7 j8 j9 k7 p1 p2 p6 p7 p8 p9 p0 g1 g6 g8 g9 w2002057 l2002116 w2002124 hR; omega); (next => clear * - j0 j1 j7 j9 k7 p1 p2 p7 p8 p9 p0 g1 g9 w2002057 l2002116 w2002124 w2002125 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w2002124 hR; omega); (next => clear * - j8 p8 g8 w2002124 hR; omega)
    clear A2002123
    rcases hs2002126 with hs2002126 | hs2002126
    ·
      have l2002127 := L2 (0) (s 8 - q) (by clear * - hs2002126; omega) (by clear * - hs2002126; omega)
      have l2002128 := L2 (0) (s 8 - q - 1) (by clear * - hs2002126; omega) (by clear * - hs2002126; omega)
      have A2002129 := loc2t (s 3 + q)
      have w2002130 := Wc (s 3) (s 3 + q) (by ring)
      have w2002131 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2002132 : s 3 + q = (s 0 + 1 * K) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002129 (by clear * - hs2002126; omega) (by clear * - hq1 m3 m4 m5 hs2002058; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j8 p3 g3 g8 w2002125 l2002128 w2002130 hR; omega); (next => clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 p0 g1 g4 w2002057 l2002116 w2002130 hR; omega); (next => clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 p0 g1 g4 w2002057 l2002116 w2002130 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j9 p3 p9 p0 g0 g9 w2002124 l2002127 w2002131 hR; omega); (next => clear * - j0 j1 j3 j9 k3 p1 p3 p9 p0 g1 g9 w2002124 l2002127 w2002130 hR; omega); (next => clear * - j2 p2 p3 g2 w2002131 hR; omega)
      clear A2002129
      have l2002133 := L0 (1) (s 3 + q) (by clear * - hs2002132; omega) (by clear * - m0 hs2002132; omega)
      have l2002134 := L9 (0) (s 3 + q - 1) (by clear * - m9 hlast hs2002132; omega) (by clear * - hs2002132; omega)
      have A2002135 := loc2t (s 0 + q)
      have w2002136 := Wc (s 0) (s 0 + q) (by ring)
      have w2002137 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      exfalso; (have hR := rT_2_6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002135 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2002132; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j4 j5 j9 k3 k5 p1 p2 p3 p4 p5 p9 p0 g1 g4 g9 w2002057 l2002116 w2002124 l2002127 w2002137 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j9 k3 k5 p1 p2 p3 p4 p5 p9 p0 g1 g4 g9 w2002057 l2002116 w2002124 l2002127 w2002137 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w2002137 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w2002137 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2002124 l2002127 w2002136 hR; omega))
    ·
      have l2002138 := L6 (0) (s 8 - q) (by clear * - hs2002126; omega) (by clear * - hs2002126; omega)
      have l2002139 := L6 (0) (s 8 - q - 1) (by clear * - hs2002126; omega) (by clear * - hs2002126; omega)
      have A2002140 := loc2t (s 1 + q)
      have w2002141 := Wc (s 1) (s 1 + q) (by ring)
      have w2002142 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2002143 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002140 (by clear * - hA m0 m2 m3 m4 m5 m8 m9 hlast hs2002058 hs2002126; omega) (by clear * - m1 hs2002058; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 p2 g2 w2002141 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2002056 l2002115 w2002124 l2002138 w2002142 hR; omega); (next => clear * - j0 j1 j3 j9 k3 p1 p3 p9 p0 g1 g9 w2002056 l2002115 w2002124 l2002138 w2002141 hR; omega); (next => clear * - j1 j4 p4 g1 g4 w2002141 w2002142 hR; omega); (next => clear * - j0 j1 j3 j4 j9 k3 p1 p3 p4 p9 p0 g1 g4 g9 w2002056 l2002115 w2002124 l2002138 w2002141 hR; omega); (next => clear * - j0 j3 j4 j9 k3 p1 p3 p4 p9 p0 g4 g9 w2002056 l2002115 w2002124 l2002138 w2002142 hR; omega); (next => clear * - hR; omega)
      clear A2002140
      have l2002144 := L5 (0) (s 1 + q) (by clear * - hs2002143; omega) (by clear * - hs2002143; omega)
      have l2002145 := L5 (0) (s 1 + q - 1) (by clear * - hs2002143; omega) (by clear * - hs2002143; omega)
      have A2002146 := loc2t (s 3 + q)
      have w2002147 := Wc (s 3) (s 3 + q) (by ring)
      have w2002148 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002146 (by clear * - m2 hs2002058; omega) (by clear * - m3 m4 hs2002126 hs2002143; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j4 j5 j9 k5 p1 p2 p4 p5 p9 p0 g1 g4 g9 w2002057 l2002116 w2002124 l2002138 w2002147 hR; omega); (next => clear * - j0 j1 j4 j5 j9 k5 p1 p2 p4 p5 p8 p9 p0 g1 g4 g9 w2002057 l2002116 w2002124 w2002125 l2002138 l2002139 w2002147 hR; omega); (next => clear * - j0 j1 j4 j5 j9 k5 p1 p2 p4 p5 p8 p9 p0 g1 g4 g9 w2002057 l2002116 w2002124 w2002125 l2002138 l2002139 w2002147 hR; omega))
  ·
    have l2002149 := L6 (0) (s 2 + q) (by clear * - hs2002058; omega) (by clear * - hs2002058; omega)
    have l2002150 := L6 (0) (s 2 + q - 1) (by clear * - hs2002058; omega) (by clear * - hs2002058; omega)
    have A2002151 := loc2t (s 0 + q)
    have w2002152 := Wc (s 0) (s 0 + q) (by ring)
    have w2002153 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_2_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002151 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 hs2002058; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j4 j5 j6 k3 k5 p3 p4 p5 p6 g2 g4 g6 w2002057 l2002150 w2002153 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 k3 k5 p3 p4 p5 p6 g2 g4 g6 w2002057 l2002150 w2002153 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w2002153 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w2002153 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j6 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w2002056 w2002057 l2002149 l2002150 w2002153 hR; omega); (next => clear * - j0 j1 j4 j5 j6 k5 p1 p2 p4 p5 p6 g1 g4 g6 w2002056 w2002057 l2002149 l2002150 w2002152 w2002153 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w2002056 w2002057 l2002149 l2002150 w2002153 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w2002056 w2002057 l2002149 l2002150 w2002153 hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p2 p5 p6 g1 g6 w2002057 l2002150 w2002153 hR; omega); (next => clear * - j1 j6 p1 p2 p6 g1 g6 w2002057 l2002150 w2002152 hR; omega); (next => clear * - j1 j6 p1 p2 p6 g1 g6 w2002057 l2002150 w2002152 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 g0 g1 g6 w2002057 l2002150 w2002153 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w2002057 l2002150 w2002153 hR; omega))
  ·
    have l2002154 := L7 (0) (s 2 + q) (by clear * - hs2002058; omega) (by clear * - hs2002058; omega)
    have l2002155 := L7 (0) (s 2 + q - 1) (by clear * - hs2002058; omega) (by clear * - hs2002058; omega)
    have A2002156 := loc2t (s 8 + q)
    have w2002157 := Wc (s 8) (s 8 + q) (by ring)
    have w2002158 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2002159 : s 8 + q = (s 4 + 1 * K) := by have hR := rT_18_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002156 (by clear * - hq1 hq2; omega) (by clear * - hq1 m2 m3 m4 m5 m6 hs2002058; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2002158 hR; omega); (next => clear * - j0 j1 p1 p2 p8 p0 g0 g1 w2002057 l2002155 w2002157 w2002158 hR; omega); (next => clear * - j0 j1 p1 p2 p8 p0 g0 g1 w2002057 l2002155 w2002158 hR; omega); (next => clear * - j0 j1 p1 p2 p8 p0 g0 g1 w2002057 l2002155 w2002158 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2002157 hR; omega); (next => clear * - j1 j8 p1 g1 g8 w2002157 w2002158 hR; omega); (next => clear * - j2 j8 p2 p8 g2 g8 w2002056 l2002154 w2002157 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2002056 w2002057 l2002154 l2002155 w2002157 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j6 j7 j9 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p9 p0 g1 g4 g6 g9 w2002056 w2002057 l2002154 l2002155 w2002157 hR; omega); (next => clear * - j3 j8 p3 p8 g3 g8 w2002056 l2002154 w2002157 hR; omega); (next => clear * - j3 j8 p3 p8 g3 g8 w2002056 l2002154 w2002157 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j9 p1 p2 p8 p9 p0 g0 g1 g9 w2002057 l2002155 w2002157 w2002158 hR; omega); (next => clear * - j5 j8 p5 g5 g8 w2002157 w2002158 hR; omega); (next => clear * - j0 j1 j6 j7 j9 k7 p1 p2 p6 p7 p9 p0 g1 g6 g9 w2002057 l2002155 w2002157 hR; omega); (next => clear * - j0 j1 j7 j9 k7 p1 p2 p7 p9 p0 g1 g9 w2002057 l2002155 w2002157 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p8 p9 p0 g0 g1 g9 w2002057 l2002155 w2002157 w2002158 hR; omega); (next => clear * - j8 p8 g8 w2002157 hR; omega); (next => clear * - j8 p8 g8 w2002157 hR; omega)
    clear A2002156
    have l2002160 := L4 (1) (s 8 + q) (by clear * - hs2002159; omega) (by clear * - m4 hs2002159; omega)
    have l2002161 := L3 (1) (s 8 + q - 1) (by clear * - m3 hs2002159; omega) (by clear * - hs2002159; omega)
    have A2002162 := loc2t (s 1 + q)
    have w2002163 := Wc (s 1) (s 1 + q) (by ring)
    have w2002164 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2002165 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002162 (by clear * - m0 m8 m9 hlast hs2002159; omega) (by clear * - m1 hs2002058; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j4 p2 p4 p8 g2 g4 w2002056 l2002154 w2002158 l2002161 w2002163 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2002157 l2002160 w2002164 hR; omega); (next => clear * - j0 j1 j5 j9 k5 p1 p5 p9 p0 g1 g9 w2002157 l2002160 w2002163 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2002163 w2002164 hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w2002056 l2002154 w2002163 hR; omega); (next => clear * - j0 j5 j6 j9 k5 p1 p5 p6 p9 p0 g6 g9 w2002157 l2002160 w2002164 hR; omega); (next => clear * - hR; omega)
    clear A2002162
    have l2002166 := L7 (0) (s 1 + q) (by clear * - hs2002165; omega) (by clear * - hs2002165; omega)
    have l2002167 := L7 (0) (s 1 + q - 1) (by clear * - hs2002165; omega) (by clear * - hs2002165; omega)
    have A2002168 := loc2t (s 3 + q)
    have w2002169 := Wc (s 3) (s 3 + q) (by ring)
    have w2002170 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2002171 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 hs2002159 hs2002165; omega
    clear A2002168
    have l2002172 := L7 (0) (s 3 + q) (by clear * - hs2002171; omega) (by clear * - hs2002171; omega)
    have l2002173 := L7 (0) (s 3 + q - 1) (by clear * - hs2002171; omega) (by clear * - hs2002171; omega)
    have A2002174 := loc2t (s 4 + q)
    have w2002175 := Wc (s 4) (s 4 + q) (by ring)
    have w2002176 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002174 (by clear * - m1 m2 m3 hs2002165; omega) (by clear * - hq1 hs2002159; omega); clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2002057 l2002155 w2002157 l2002160 w2002175 hR; omega)
  ·
    have l2002177 := L8 (0) (s 2 + q) (by clear * - hs2002058; omega) (by clear * - m8 hs2002058; omega)
    have l2002178 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs2002058; omega) (by clear * - hs2002058; omega)
    have A2002179 := loc2t (s 5 + q)
    have w2002180 := Wc (s 5) (s 5 + q) (by ring)
    have w2002181 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2002182 : s 5 + q = (s 0 + 1 * K) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002179 (by clear * - m2 m3 m4 hs2002058; omega) (by clear * - hq1 m5 m6 m7 hs2002058; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j6 j7 j9 k7 p1 p2 p6 p7 p9 p0 g1 g6 g9 w2002057 l2002178 w2002180 hR; omega); (next => clear * - j0 j1 j6 j7 k7 p1 p2 p6 p7 p0 g1 g6 w2002057 l2002178 w2002180 hR; omega); (next => clear * - j0 j1 j6 j7 k7 p1 p2 p6 p7 p0 g1 g6 w2002057 l2002178 w2002180 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j9 k3 p3 p4 p5 p9 p0 g4 g9 w2002056 l2002177 w2002181 hR; omega); (next => clear * - j0 j3 j4 j9 k3 p3 p4 p5 p9 p0 g4 g9 w2002056 l2002177 w2002181 hR; omega); (next => clear * - j0 j1 j3 j4 j9 k3 p1 p3 p4 p5 p9 p0 g1 g4 g9 w2002056 l2002177 w2002181 hR; omega)
    clear A2002179
    have l2002183 := L0 (1) (s 5 + q) (by clear * - hs2002182; omega) (by clear * - m0 hs2002182; omega)
    have l2002184 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs2002182; omega) (by clear * - hs2002182; omega)
    have A2002185 := loc2t (s 0 + q)
    have w2002186 := Wc (s 0) (s 0 + q) (by ring)
    have w2002187 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2002188 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_2_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002185 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2002182; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j4 j5 j6 j7 j9 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p9 p0 g1 g4 g6 g9 w2002056 w2002057 l2002177 l2002178 w2002187 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j6 j7 j9 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p9 p0 g1 g4 g6 g9 w2002056 w2002057 l2002177 l2002178 w2002187 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w2002187 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w2002187 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2002056 l2002177 w2002186 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j4 j5 j6 j7 k5 k7 p1 p2 p4 p5 p6 p7 g1 g4 g6 w2002057 l2002178 w2002186 w2002187 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w2002186 w2002187 hR; omega); (next => clear * - j0 j3 j4 j9 k3 p3 p4 p9 p0 g4 g9 w2002056 l2002177 w2002186 hR; omega)
    clear A2002185
    have l2002189 := L3 (0) (s 0 + q) (by clear * - hs2002188; omega) (by clear * - m3 hs2002188; omega)
    have l2002190 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2002188; omega) (by clear * - hs2002188; omega)
    have A2002191 := loc2t (s 3 + q)
    have w2002192 := Wc (s 3) (s 3 + q) (by ring)
    have w2002193 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002191 (by clear * - m2 hs2002058; omega) (by clear * - m3 m4 hs2002182; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j4 j5 j9 k5 p4 p5 p9 p0 g4 g9 w2002180 l2002183 w2002192 hR; omega); (next => clear * - j0 j1 j4 j5 j6 j7 k5 k7 p1 p2 p4 p5 p6 p7 p0 g1 g4 g6 w2002057 l2002178 w2002186 l2002189 w2002192 hR; omega); (next => clear * - j0 j1 j4 j5 j6 j7 k5 k7 p1 p2 p4 p5 p6 p7 p0 g1 g4 g6 w2002057 l2002178 w2002186 l2002189 w2002192 hR; omega))
  ·
    have l2002194 := L0 (1) (s 2 + q) (by clear * - hs2002058; omega) (by clear * - hs2002058; omega)
    have l2002195 := L0 (1) (s 2 + q - 1) (by clear * - hs2002058; omega) (by clear * - hs2002058; omega)
    have A2002196 := loc2t (s 8 + q)
    have w2002197 := Wc (s 8) (s 8 + q) (by ring)
    have w2002198 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2002196 (by clear * - m2 m3 m4 m5 m6 m7 hs2002058; omega) (by clear * - hq1 m8 m9 hlast hs2002058; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j9 p9 p0 g0 g9 w2002197 hR; omega); (next => clear * - j1 j8 p1 g1 g8 w2002197 w2002198 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g6 g8 g9 w2002197 hR; omega))
theorem sub3002800 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3002790 : s 0 + q = (s 3 + 0 * K))
    (hs3002797 : s 3 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3002788 := Wc (s 0) (s 0 + q) (by ring)
  have w3002789 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3002791 := L3 (0) (s 0 + q) (by clear * - hs3002790; omega) (by clear * - m3 hs3002790; omega)
  have l3002792 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3002790; omega) (by clear * - hs3002790; omega)
  have w3002795 := Wc (s 3 - q) (s 3) (by ring)
  have w3002796 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l3002798 := L0 (0) (s 3 - q) (by clear * - hs3002790; omega) (by clear * - m0 hs3002790; omega)
  have l3002799 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs3002790; omega) (by clear * - hs3002790; omega)
  have A3002801 := loc2t (s 9 + q)
  have w3002802 := Wc (s 9) (s 9 + q) (by ring)
  have w3002803 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs3002804 : s 9 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by have hR := rT_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002801 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs3002790; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j9 g9 w3002803 hR; omega); (next => clear * - j9 g9 w3002803 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k7 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g8 g9 w3002789 l3002792 w3002802 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3002802 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3002802 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3002801
  rcases hs3002804 with hs3002804 | hs3002804
  ·
    have l3002805 := L2 (1) (s 9 + q) (by clear * - hs3002804; omega) (by clear * - m2 hs3002804; omega)
    have l3002806 := L1 (1) (s 9 + q - 1) (by clear * - m1 hs3002804; omega) (by clear * - hs3002804; omega)
    have A3002807 := loc2t (s 8 + q)
    have w3002808 := Wc (s 8) (s 8 + q) (by ring)
    have w3002809 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs3002810 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002807 (by clear * - hq1 hq2; omega) (by clear * - m8 hs3002804; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w3002809 hR; omega); (next => clear * - j0 j1 p1 p9 p0 g0 g1 w3002803 l3002806 w3002808 hR; omega); (next => clear * - j0 j1 p1 p9 p0 g0 g1 w3002803 l3002806 w3002808 hR; omega); (next => clear * - j2 j8 p2 p9 p0 g2 g8 w3002789 l3002792 w3002803 l3002806 w3002809 hR; omega); (next => clear * - j1 j8 p1 p9 g1 g8 w3002803 l3002806 w3002809 hR; omega); (next => clear * - j1 j8 p1 p9 g1 g8 w3002803 l3002806 w3002809 hR; omega); (next => clear * - hR; omega)
    clear A3002807
    have l3002811 := L1 (1) (s 8 + q) (by clear * - hs3002810; omega) (by clear * - hs3002810; omega)
    have l3002812 := L1 (1) (s 8 + q - 1) (by clear * - hs3002810; omega) (by clear * - hs3002810; omega)
    have A3002813 := loc2u (s 0 - q)
    have w3002814 := Wc (s 0 - q) (s 0) (by ring)
    have w3002815 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3002816 : s 0 - q = (s 5 - 1 * K) := by have hR := rU_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002813 (by clear * - hq1 hs3002790; omega) (by clear * - m0 hs3002810; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j4 j5 j6 j7 k5 k7 p1 p4 p5 p6 p7 p8 g1 g4 g6 w3002788 l3002791 w3002809 l3002812 w3002815 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w3002814 w3002815 hR; omega); (next => clear * - j0 j1 j5 j6 j7 j8 k5 k7 p1 p5 p6 p7 p8 p9 g1 g6 g8 w3002803 l3002806 w3002814 w3002815 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j6 j7 k7 p1 p6 p7 p8 g1 g6 w3002809 l3002812 w3002815 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3002814 w3002815 hR; omega); (next => clear * - j0 j1 j7 j8 k7 p1 p7 p8 p9 g1 g8 w3002803 l3002806 w3002815 hR; omega); (next => clear * - j1 j8 p1 p8 p9 g1 g8 w3002803 l3002806 w3002814 hR; omega); (next => clear * - j0 j1 p1 p8 g0 g1 w3002809 l3002812 w3002815 hR; omega)
    clear A3002813
    have l3002817 := L5 (-1) (s 0 - q) (by clear * - hs3002816; omega) (by clear * - m5 hs3002816; omega)
    have l3002818 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs3002816; omega) (by clear * - hs3002816; omega)
    have A3002819 := loc2t (s 5 + q)
    have w3002820 := Wc (s 5) (s 5 + q) (by ring)
    have w3002821 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3002822 : s 5 + q = (s 0 + 1 * K) := by clear * - hs3002816; omega
    clear A3002819
    have l3002823 := L0 (1) (s 5 + q) (by clear * - hs3002822; omega) (by clear * - m0 hs3002816; omega)
    have l3002824 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs3002816; omega) (by clear * - hs3002816; omega)
    have A3002825 := loc2t (s 6 + q)
    have w3002826 := Wc (s 6) (s 6 + q) (by ring)
    have w3002827 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3002828 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002825 (by clear * - m5 hs3002816; omega) (by clear * - m6 m7 m8 hs3002804; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w3002814 l3002817 w3002826 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w3002814 l3002817 w3002826 hR; omega)
    clear A3002825
    have l3002829 := L0 (1) (s 6 + q) (by clear * - hs3002828; omega) (by clear * - hs3002828; omega)
    have l3002830 := L0 (1) (s 6 + q - 1) (by clear * - hs3002828; omega) (by clear * - hs3002828; omega)
    have A3002831 := loc2t (s 7 + q)
    have w3002832 := Wc (s 7) (s 7 + q) (by ring)
    have w3002833 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3002834 : s 7 + q = (s 1 + 1 * K) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002831 (by clear * - m5 m6 hs3002816; omega) (by clear * - m7 hs3002810; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j8 p1 p8 p9 g1 g8 w3002803 l3002806 w3002832 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w3002814 l3002817 w3002833 hR; omega)
    clear A3002831
    have l3002835 := L1 (1) (s 7 + q) (by clear * - hs3002834; omega) (by clear * - m7 m8 hs3002804; omega)
    have l3002836 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs3002828; omega) (by clear * - hs3002834; omega)
    have A3002837 := loc2u (s 1 - q)
    have w3002838 := Wc (s 1 - q) (s 1) (by ring)
    have w3002839 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3002840 : s 1 - q = (s 7 - 1 * K) := by clear * - hs3002834; omega
    clear A3002837
    have l3002841 := L7 (-1) (s 1 - q) (by clear * - hs3002834; omega) (by clear * - hs3002810; omega)
    have l3002842 := L6 (-1) (s 1 - q - 1) (by clear * - hs3002828; omega) (by clear * - hs3002834; omega)
    have A3002843 := loc2u (s 2 - q)
    have w3002844 := Wc (s 2 - q) (s 2) (by ring)
    have w3002845 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs3002846 : s 2 - q = (s 9 - 1 * K) := by clear * - hs3002804; omega
    clear A3002843
    have l3002847 := L9 (-1) (s 2 - q) (by clear * - hs3002804; omega) (by clear * - m9 hlast hs3002804; omega)
    have l3002848 := L8 (-1) (s 2 - q - 1) (by clear * - hs3002810; omega) (by clear * - hs3002804; omega)
    have A3002849 := loc2u (s 5 - q)
    have w3002850 := Wc (s 5 - q) (s 5) (by ring)
    have w3002851 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002849 (by clear * - hq1 hs3002816; omega) (by clear * - hA m2 m5 m6 m7 hs3002790 hs3002810 hs3002816; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j6 j7 j8 k7 p1 p5 p6 p7 p8 p9 g1 g6 g8 w3002803 l3002806 w3002814 w3002815 l3002817 l3002818 w3002851 hR; omega); (next => clear * - j0 j1 j6 j7 j8 k7 p1 p5 p6 p7 p8 p9 g1 g6 g8 w3002803 l3002806 w3002814 w3002815 l3002817 l3002818 w3002851 hR; omega); (next => clear * - j0 j1 p1 p5 g0 g1 w3002815 l3002818 w3002851 hR; omega); (next => clear * - j0 j1 p1 p5 g0 g1 w3002815 l3002818 w3002851 hR; omega); (next => clear * - j0 j1 j6 j7 j8 k7 p1 p6 p7 p8 p9 g1 g6 g8 w3002789 l3002792 w3002803 l3002806 w3002850 hR; omega))
  ·
    have l3002852 := L2 (1) (s 9 + q) (by clear * - hs3002804; omega) (by clear * - hs3002804; omega)
    have l3002853 := L2 (1) (s 9 + q - 1) (by clear * - hs3002804; omega) (by clear * - hs3002804; omega)
    have A3002854 := loc2t (s 8 + q)
    have w3002855 := Wc (s 8) (s 8 + q) (by ring)
    have w3002856 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs3002857 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 2 + 1 * K) := by have hR := rT_18_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002854 (by clear * - hq1 hq2; omega) (by clear * - m8 hs3002804; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w3002856 hR; omega); (next => clear * - j8 g8 w3002856 hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3002856 hR; omega); (next => clear * - j0 j8 p0 g0 g8 w3002855 w3002856 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 g1 g8 w3002855 w3002856 hR; omega); (next => clear * - j0 j1 j4 j5 j6 j7 j8 k5 k7 p1 p4 p5 p6 p7 p8 p9 g1 g4 g6 g8 w3002788 w3002789 l3002791 l3002792 w3002803 l3002853 w3002855 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3002789 l3002792 w3002856 hR; omega)
    clear A3002854
    rcases hs3002857 with hs3002857 | hs3002857
    ·
      have l3002858 := L0 (1) (s 8 + q) (by clear * - hs3002857; omega) (by clear * - hs3002857; omega)
      have l3002859 := L0 (1) (s 8 + q - 1) (by clear * - hs3002857; omega) (by clear * - hs3002857; omega)
      have A3002860 := loc2u (s 1 - q)
      have w3002861 := Wc (s 1 - q) (s 1) (by ring)
      have w3002862 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      exfalso; (have hR := rU_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002860 (by clear * - hs3002857; omega) (by clear * - m1 hs3002804; omega); clear * - j1 j8 p1 g1 g8 w3002856 l3002859 w3002861 hR; omega)
    ·
      have l3002863 := L2 (1) (s 8 + q) (by clear * - hs3002857; omega) (by clear * - m8 hs3002804; omega)
      have l3002864 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs3002857; omega) (by clear * - hs3002857; omega)
      have A3002865 := loc2u (s 2 - q)
      have w3002866 := Wc (s 2 - q) (s 2) (by ring)
      have w3002867 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs3002868 : s 2 - q = (s 8 - 1 * K) := by clear * - hs3002857; omega
      clear A3002865
      have l3002869 := L8 (-1) (s 2 - q) (by clear * - hs3002857; omega) (by clear * - hs3002804; omega)
      have l3002870 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hs3002857; omega) (by clear * - hs3002868; omega)
      have A3002871 := loc2t (s 2 + q)
      have w3002872 := Wc (s 2) (s 2 + q) (by ring)
      have w3002873 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3002874 : s 2 + q = (s 4 + 0 * K) ∨ s 2 + q = (s 6 + 0 * K) := by have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002871 (by clear * - m0 m1 hs3002790; omega) (by clear * - hq1 hs3002857; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j4 j5 j6 j7 j8 j9 k5 k7 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g8 g9 w3002789 l3002792 w3002872 w3002873 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w3002788 l3002791 w3002873 hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w3002788 l3002791 w3002873 hR; omega); (next => clear * - j0 j1 j6 j7 j8 j9 k7 p1 p2 p6 p7 p8 p9 p0 g1 g6 g8 g9 w3002789 l3002792 w3002872 w3002873 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j4 j5 j6 k5 p1 p2 p4 p5 p6 g1 g4 g6 w3002788 w3002789 l3002791 l3002792 w3002872 w3002873 hR; omega); (next => clear * - j0 j1 j4 j5 j6 k5 p1 p2 p4 p5 p6 p8 g1 g4 g6 w3002788 w3002789 l3002791 l3002792 w3002856 l3002864 w3002872 w3002873 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3002789 l3002792 w3002872 hR; omega)
      clear A3002871
      rcases hs3002874 with hs3002874 | hs3002874
      ·
        have l3002875 := L4 (0) (s 2 + q) (by clear * - hs3002874; omega) (by clear * - m4 hs3002874; omega)
        have l3002876 := L3 (0) (s 2 + q - 1) (by clear * - m0 m1 hs3002790; omega) (by clear * - hs3002874; omega)
        have A3002877 := loc2t (s 1 + q)
        have w3002878 := Wc (s 1) (s 1 + q) (by ring)
        have w3002879 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs3002880 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 hs3002790 hs3002874; omega
        clear A3002877
        have l3002881 := L3 (0) (s 1 + q) (by clear * - hs3002880; omega) (by clear * - hs3002880; omega)
        have l3002882 := L3 (0) (s 1 + q - 1) (by clear * - hs3002880; omega) (by clear * - hs3002880; omega)
        have A3002883 := loc2t (s 4 + q)
        have w3002884 := Wc (s 4) (s 4 + q) (by ring)
        have w3002885 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
        have hs3002886 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002883 (by clear * - hA m0 m8 m9 hlast hs3002857 hs3002874 hs3002880; omega) (by clear * - m4 m5 m6 m7 hs3002857; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j4 j5 j6 j7 j8 k5 k7 p1 p2 p4 p5 p6 p7 p8 p9 g1 g4 g6 g8 w3002789 l3002792 w3002803 l3002853 w3002873 l3002876 w3002885 hR; omega); (next => clear * - j0 j1 j5 j6 j7 j8 k5 k7 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g6 g8 w3002789 l3002792 w3002803 l3002853 w3002873 l3002876 w3002884 w3002885 hR; omega); (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w3002873 l3002876 w3002885 hR; omega); (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w3002873 l3002876 w3002885 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w3002788 l3002791 w3002884 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w3002788 l3002791 w3002884 hR; omega)
        clear A3002883
        have l3002887 := L0 (1) (s 4 + q) (by clear * - hs3002886; omega) (by clear * - hs3002886; omega)
        have l3002888 := L0 (1) (s 4 + q - 1) (by clear * - hs3002886; omega) (by clear * - hs3002886; omega)
        have A3002889 := loc2u (s 0 - q)
        have w3002890 := Wc (s 0 - q) (s 0) (by ring)
        have w3002891 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
        exfalso; (have hR := rU_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002889 (by clear * - hs3002790 hs3002880 hs3002886; omega) (by clear * - hs3002886; omega); clear * - j0 j1 p1 p2 g0 g1 w3002873 l3002876 w3002891 hR; omega)
      ·
        have l3002892 := L6 (0) (s 2 + q) (by clear * - hs3002874; omega) (by clear * - m6 hs3002874; omega)
        have l3002893 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs3002874; omega) (by clear * - hs3002874; omega)
        have A3002894 := loc2t (s 6 + q)
        have w3002895 := Wc (s 6) (s 6 + q) (by ring)
        have w3002896 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        have hs3002897 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002894 (by clear * - hA m3 m4 m5 hs3002804 hs3002857 hs3002874; omega) (by clear * - m6 m7 hs3002857; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j6 j7 j8 k7 p1 p2 p6 p7 p8 p9 g1 g6 g8 w3002789 l3002792 w3002803 l3002853 w3002873 l3002893 w3002896 hR; omega); (next => clear * - j0 j1 j7 j8 k7 p1 p2 p6 p7 p8 p0 g1 g8 w3002873 l3002893 w3002895 w3002896 hR; omega); (next => clear * - j0 j1 p1 p2 p6 p0 g0 g1 w3002873 l3002893 w3002896 hR; omega); (next => clear * - j0 j1 p1 p2 p6 p0 g0 g1 w3002873 l3002893 w3002896 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 g1 g6 w3002895 w3002896 hR; omega); (next => clear * - j0 j1 j4 j5 j6 k5 p1 p4 p5 p6 g1 g4 g6 w3002788 w3002789 l3002791 l3002792 w3002872 l3002892 w3002895 hR; omega)
        clear A3002894
        have l3002898 := L0 (1) (s 6 + q) (by clear * - hs3002897; omega) (by clear * - hs3002897; omega)
        have l3002899 := L0 (1) (s 6 + q - 1) (by clear * - hs3002897; omega) (by clear * - hs3002897; omega)
        have A3002900 := loc2u (s 0 - q)
        have w3002901 := Wc (s 0 - q) (s 0) (by ring)
        have w3002902 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
        have hs3002903 : s 0 - q = (s 5 - 1 * K) := by have hR := rU_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002900 (by clear * - hq1 hs3002790; omega) (by clear * - hs3002897; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 g1 g4 w3002873 l3002893 w3002902 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w3002901 w3002902 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k7 p7 p8 p9 p0 g6 g8 g9 w3002896 l3002899 w3002901 w3002902 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w3002873 l3002893 w3002902 hR; omega)
        clear A3002900
        have l3002904 := L5 (-1) (s 0 - q) (by clear * - hs3002903; omega) (by clear * - hs3002897; omega)
        have l3002905 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs3002903; omega) (by clear * - hs3002903; omega)
        have A3002906 := loc2t (s 5 + q)
        have w3002907 := Wc (s 5) (s 5 + q) (by ring)
        have w3002908 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        have hs3002909 : s 5 + q = (s 0 + 1 * K) := by clear * - hs3002903; omega
        clear A3002906
        have l3002910 := L0 (1) (s 5 + q) (by clear * - hs3002903; omega) (by clear * - m5 hs3002897; omega)
        have l3002911 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs3002903; omega) (by clear * - hs3002903; omega)
        have A3002912 := loc2u (s 4 - q)
        have w3002913 := Wc (s 4 - q) (s 4) (by ring)
        have w3002914 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
        exfalso; (have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002912 (by clear * - m3 hs3002790; omega) (by clear * - m4 m5 hs3002874; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j6 j7 j8 j9 k7 p7 p8 p9 p0 g6 g8 g9 w3002896 l3002899 w3002902 l3002905 w3002913 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3002902 l3002905 w3002913 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3002902 l3002905 w3002913 hR; omega))

theorem sub3002793 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3002790 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3002788 := Wc (s 0) (s 0 + q) (by ring)
  have w3002789 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3002791 := L3 (0) (s 0 + q) (by clear * - hs3002790; omega) (by clear * - m3 hs3002790; omega)
  have l3002792 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3002790; omega) (by clear * - hs3002790; omega)
  have A3002794 := loc2u (s 3 - q)
  have w3002795 := Wc (s 3 - q) (s 3) (by ring)
  have w3002796 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs3002797 : s 3 - q = (s 0 + 0 * K) := by clear * - hs3002790; omega
  clear A3002794
  have l3002798 := L0 (0) (s 3 - q) (by clear * - hs3002790; omega) (by clear * - m0 hs3002790; omega)
  have l3002799 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs3002790; omega) (by clear * - hs3002790; omega)
  exact sub3002800 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3002790 hs3002797

theorem sub3002786 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3002787 := loc2t (s 0 + q)
  have w3002788 := Wc (s 0) (s 0 + q) (by ring)
  have w3002789 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3002790 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002787 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g6 g8 g9 w3002789 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k7 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g6 g8 g9 w3002788 w3002789 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3002789 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3002789 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k7 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g8 g9 w3002788 w3002789 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k5 k7 p4 p5 p6 p7 p8 p9 p0 g4 g6 g8 g9 w3002788 w3002789 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w3002788 w3002789 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k5 k7 p5 p6 p7 p8 p9 p0 g6 g8 g9 w3002788 w3002789 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 j9 k7 p6 p7 p8 p9 p0 g6 g8 g9 w3002788 w3002789 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3002788 w3002789 hR; omega); (next => clear * - j0 j7 j8 j9 k7 p7 p8 p9 p0 g8 g9 w3002788 w3002789 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3002789 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3002788 w3002789 hR; omega); (next => clear * - j9 p9 p0 g9 w3002789 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g6 g8 g9 w3002788 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g6 g8 g9 w3002788 hR; omega)
  clear A3002787
  rcases hs3002790 with hs3002790 | hs3002790 | hs3002790
  ·
    have l3002791 := L3 (0) (s 0 + q) (by clear * - hs3002790; omega) (by clear * - m3 hs3002790; omega)
    have l3002792 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3002790; omega) (by clear * - hs3002790; omega)
    exact sub3002793 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3002790
  ·
    have l3002915 := L5 (0) (s 0 + q) (by clear * - hs3002790; omega) (by clear * - m5 hs3002790; omega)
    have l3002916 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3002790; omega) (by clear * - hs3002790; omega)
    have A3002917 := loc2u (s 0 - q)
    have w3002918 := Wc (s 0 - q) (s 0) (by ring)
    have w3002919 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3002920 : s 0 - q = (s 7 - 1 * K) := by have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002917 (by clear * - hq1 hs3002790; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j6 j7 j8 j9 k7 p6 p7 p8 p9 p0 g6 g8 g9 w3002788 l3002915 w3002919 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3002918 w3002919 hR; omega); (next => clear * - j0 j7 j8 j9 k7 p7 p8 p9 p0 g8 g9 w3002918 w3002919 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3002919 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3002918 w3002919 hR; omega); (next => clear * - j9 p9 p0 g9 w3002919 hR; omega); (next => clear * - j9 p9 p0 g9 w3002919 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k7 p6 p7 p8 p9 p0 g6 g8 g9 w3002788 l3002915 w3002918 hR; omega)
    clear A3002917
    have l3002921 := L7 (-1) (s 0 - q) (by clear * - hs3002920; omega) (by clear * - m7 hs3002920; omega)
    have l3002922 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3002920; omega) (by clear * - hs3002920; omega)
    have A3002923 := loc2t (s 5 + q)
    have w3002924 := Wc (s 5) (s 5 + q) (by ring)
    have w3002925 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3002926 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002923 (by clear * - hA m0 m1 m2 m3 m4 hs3002790 hs3002920; omega) (by clear * - hq1 hs3002790; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p5 p8 p9 p0 g8 g9 w3002789 l3002916 w3002925 hR; omega); (next => clear * - j5 j8 p8 g5 g8 w3002924 w3002925 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j9 p9 g5 g9 w3002924 w3002925 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3002788 l3002915 w3002918 l3002921 w3002924 hR; omega)
    clear A3002923
    have l3002927 := L8 (0) (s 5 + q) (by clear * - hs3002926; omega) (by clear * - hs3002926; omega)
    have l3002928 := L8 (0) (s 5 + q - 1) (by clear * - hs3002926; omega) (by clear * - hs3002926; omega)
    have A3002929 := loc2t (s 1 + q)
    have w3002930 := Wc (s 1) (s 1 + q) (by ring)
    have w3002931 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3002932 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002929 (by clear * - m0 hs3002790; omega) (by clear * - m1 m2 m3 m4 hs3002926; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j8 p1 p8 g1 g8 w3002918 l3002921 w3002924 l3002927 w3002930 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3002919 l3002922 w3002930 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3002919 l3002922 w3002930 hR; omega); (next => clear * - j6 j8 p1 p6 p8 g6 g8 w3002918 l3002921 w3002924 l3002927 w3002931 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w3002918 l3002921 w3002930 hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w3002918 l3002921 w3002930 hR; omega)
    clear A3002929
    have l3002933 := L7 (0) (s 1 + q) (by clear * - hs3002932; omega) (by clear * - hs3002932; omega)
    have l3002934 := L7 (0) (s 1 + q - 1) (by clear * - hs3002932; omega) (by clear * - hs3002932; omega)
    have A3002935 := loc2t (s 7 + q)
    have w3002936 := Wc (s 7) (s 7 + q) (by ring)
    have w3002937 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3002938 : s 7 + q = (s 0 + 1 * K) := by clear * - hs3002920; omega
    clear A3002935
    have l3002939 := L0 (1) (s 7 + q) (by clear * - hs3002938; omega) (by clear * - hq1 hs3002932; omega)
    have l3002940 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs3002920; omega) (by clear * - hs3002920; omega)
    have A3002941 := loc2u (s 1 - q)
    have w3002942 := Wc (s 1 - q) (s 1) (by ring)
    have w3002943 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3002944 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by have hR := rU_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002941 (by clear * - hq1 hs3002932; omega) (by clear * - m1 m2 m3 m4 hs3002790; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w3002918 l3002921 w3002942 hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w3002918 l3002921 w3002942 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3002942 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3002942 hR; omega)
    clear A3002941
    have l3002945 := L7 (-1) (s 1 - q) (by clear * - hs3002944; omega) (by clear * - hs3002944; omega)
    have l3002946 := L7 (-1) (s 1 - q - 1) (by clear * - hs3002944; omega) (by clear * - hs3002944; omega)
    have A3002947 := loc2u (s 5 - q)
    have w3002948 := Wc (s 5 - q) (s 5) (by ring)
    have w3002949 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs3002950 : s 5 - q = (s 0 + 0 * K) := by clear * - hs3002790; omega
    clear A3002947
    have l3002951 := L0 (0) (s 5 - q) (by clear * - hs3002790; omega) (by clear * - m5 m6 hs3002932; omega)
    have l3002952 := L9 (-1) (s 5 - q - 1) (by clear * - m9 hlast hs3002790; omega) (by clear * - hs3002790; omega)
    have A3002953 := loc2u (s 6 - q)
    have w3002954 := Wc (s 6 - q) (s 6) (by ring)
    have w3002955 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002953 (by clear * - m5 hs3002790; omega) (by clear * - m6 hs3002932; omega); clear * - j6 j8 p6 p8 g6 g8 w3002918 l3002921 w3002924 l3002927 w3002954 hR; omega)
  ·
    have l3002956 := L7 (0) (s 0 + q) (by clear * - hs3002790; omega) (by clear * - m7 hs3002790; omega)
    have l3002957 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3002790; omega) (by clear * - hs3002790; omega)
    have A3002958 := loc2t (s 1 + q)
    have w3002959 := Wc (s 1) (s 1 + q) (by ring)
    have w3002960 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3002961 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002958 (by clear * - m0 hs3002790; omega) (by clear * - hq1 m1 m2 m3 m4 m5 m6 hs3002790; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w3002788 l3002956 w3002959 hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w3002788 l3002956 w3002959 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3002959 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3002959 hR; omega)
    clear A3002958
    have l3002962 := L7 (0) (s 1 + q) (by clear * - hs3002961; omega) (by clear * - hs3002961; omega)
    have l3002963 := L7 (0) (s 1 + q - 1) (by clear * - hs3002961; omega) (by clear * - hs3002961; omega)
    have A3002964 := loc2t (s 7 + q)
    have w3002965 := Wc (s 7) (s 7 + q) (by ring)
    have w3002966 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002964 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3002790; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p7 p8 p9 p0 g8 g9 w3002789 l3002957 w3002966 hR; omega); (next => clear * - j8 p8 g8 w3002965 hR; omega); (next => clear * - j8 p8 g8 w3002965 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3002959 l3002962 w3002965 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3002959 l3002962 w3002965 hR; omega))
theorem sub960 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A961 := loc2t (s 7 + q)
  have w962 := Wc (s 7) (s 7 + q) (by ring)
  have w963 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs964 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) ∨ s 7 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) ∨ s 7 + q = (s 4 + 1 * K) ∨ ((s 4 + 1 * K) < s 7 + q ∧ s 7 + q < (s 5 + 1 * K)) := by have hR := rT_16_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A961 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w963 hR; omega); (next => clear * - j7 g7 w963 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w962 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w962 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w962 w963 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g6 g7 g8 g9 w962 hR; omega); (next => clear * - j1 j7 p1 g1 g7 w962 w963 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g6 g7 g8 g9 w962 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 p3 g3 g7 w962 w963 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w962 hR; omega); (next => clear * - j6 p6 p7 g6 w963 hR; omega); (next => clear * - j6 p6 p7 g6 w963 hR; omega); (next => clear * - j7 p7 g7 w962 hR; omega)
  clear A961
  rcases hs964 with hs964 | hs964 | hs964 | hs964 | hs964 | hs964
  ·
    have l965 := L8 (0) (s 7 + q) (by clear * - hs964; omega) (by clear * - hs964; omega)
    have l966 := L8 (0) (s 7 + q - 1) (by clear * - hs964; omega) (by clear * - hs964; omega)
    have A967 := loc2t (s 5 + q)
    have w968 := Wc (s 5) (s 5 + q) (by ring)
    have w969 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs970 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A967 (by clear * - hq1 hq2; omega) (by clear * - m5 m6 hs964; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 p6 g6 w968 hR; omega); (next => clear * - j6 p6 g6 w968 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w968 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w968 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w962 l965 w968 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w962 l965 w968 hR; omega)
    clear A967
    have l971 := L5 (0) (s 5 + q) (by clear * - hs970; omega) (by clear * - hs970; omega)
    have l972 := L5 (0) (s 5 + q - 1) (by clear * - hs970; omega) (by clear * - hs970; omega)
    have A973 := loc2t (s 0 + q)
    have w974 := Wc (s 0) (s 0 + q) (by ring)
    have w975 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs976 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m6 m9 hlast hs964 hs970; omega
    clear A973
    have l977 := L5 (0) (s 0 + q) (by clear * - hs976; omega) (by clear * - hs976; omega)
    have l978 := L5 (0) (s 0 + q - 1) (by clear * - hs976; omega) (by clear * - hs976; omega)
    have A979 := loc2t (s 1 + q)
    have w980 := Wc (s 1) (s 1 + q) (by ring)
    have w981 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A979 (by clear * - hA m0 m6 m9 hlast hs964 hs970; omega) (by clear * - m1 m2 m3 m4 hs970; omega); clear * - j0 j1 p1 g0 g1 w975 l978 w980 hR; omega)
  ·
    have l982 := L2 (1) (s 7 + q) (by clear * - hs964; omega) (by clear * - m2 hs964; omega)
    have l983 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs964; omega) (by clear * - hs964; omega)
    have A984 := loc2t (s 0 + q)
    have w985 := Wc (s 0) (s 0 + q) (by ring)
    have w986 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A984 (by clear * - m7 m8 m9 hlast hs964; omega) (by clear * - hq1 m0 m1 hs964; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j4 j5 j6 k3 k5 p1 p3 p4 p5 p6 p7 g1 g4 g6 w963 l983 w985 w986 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p3 p8 p9 p0 g8 g9 w962 l982 w985 hR; omega); (next => clear * - j0 j1 j4 j5 j6 k5 p1 p4 p5 p6 p7 g1 g4 g6 w963 l983 w986 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w985 w986 hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p5 p6 p7 g1 g6 w963 l983 w986 hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w963 l983 w985 hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w963 l983 w985 hR; omega); (next => clear * - j0 j1 j6 p1 p6 p7 g0 g1 g6 w963 l983 w986 hR; omega); (next => clear * - j0 j1 p1 p7 g0 g1 w963 l983 w986 hR; omega))
  ·
    have l987 := L2 (1) (s 7 + q) (by clear * - hs964; omega) (by clear * - hs964; omega)
    have l988 := L2 (1) (s 7 + q - 1) (by clear * - hs964; omega) (by clear * - hs964; omega)
    have A989 := loc2t (s 0 + q)
    have w990 := Wc (s 0) (s 0 + q) (by ring)
    have w991 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs992 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A989 (by clear * - m7 m8 m9 hlast hs964; omega) (by clear * - hq1 m0 m1 hs964; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 k3 k5 p3 p4 p5 p6 p7 g4 g6 g7 w962 l987 w990 w991 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p3 p8 p9 p0 g8 g9 w962 l987 w990 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 k5 p3 p4 p5 p6 p7 g4 g6 g7 w962 l987 w990 w991 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w990 w991 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 k5 p3 p4 p5 p6 p7 g4 g6 g7 w962 l987 w990 w991 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 k5 p3 p4 p5 p6 p7 g4 g6 g7 w962 l987 w990 w991 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w990 w991 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k3 k5 p3 p4 p5 p6 p7 g4 g6 g7 w962 l987 w990 w991 hR; omega)
    clear A989
    have l993 := L5 (0) (s 0 + q) (by clear * - hs992; omega) (by clear * - m5 hs992; omega)
    have l994 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs992; omega) (by clear * - hs992; omega)
    have A995 := loc2t (s 1 + q)
    have w996 := Wc (s 1) (s 1 + q) (by ring)
    have w997 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs998 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A995 (by clear * - m0 hs992; omega) (by clear * - hq1 m1 hs964; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w990 l993 w996 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w990 l993 w996 hR; omega)
    clear A995
    have l999 := L5 (0) (s 1 + q) (by clear * - hs998; omega) (by clear * - hs998; omega)
    have l1000 := L5 (0) (s 1 + q - 1) (by clear * - hs998; omega) (by clear * - hs998; omega)
    have A1001 := loc2t (s 2 + q)
    have w1002 := Wc (s 2) (s 2 + q) (by ring)
    have w1003 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1004 : s 2 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1001 (by clear * - m1 hs998; omega) (by clear * - hq1 hs964; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 p6 p7 g6 g7 w962 l987 w1002 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p2 p6 g1 g6 w990 l993 w1003 hR; omega)
    clear A1001
    have l1005 := L6 (0) (s 2 + q) (by clear * - hs1004; omega) (by clear * - hq1 hs964; omega)
    have l1006 := L5 (0) (s 2 + q - 1) (by clear * - m1 hs998; omega) (by clear * - hs1004; omega)
    have A1007 := loc2t (s 3 + q)
    have w1008 := Wc (s 3) (s 3 + q) (by ring)
    have w1009 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1007 (by clear * - hs964 hs1004; omega) (by clear * - hq1 m3 m4 hs992; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j4 j5 j8 j9 k5 p1 p4 p5 p7 p8 p9 p0 g1 g4 g8 g9 w962 w963 l987 l988 w996 l999 w1008 hR; omega); (next => clear * - j3 j7 p3 g3 g7 w963 l988 w1008 hR; omega); (next => clear * - j3 j7 p3 g3 g7 w963 l988 w1008 hR; omega); (next => clear * - j0 j1 j4 j5 j9 k5 p1 p4 p5 p9 p0 g1 g4 g9 w996 l999 w1008 hR; omega); (next => clear * - j0 j1 j4 j5 j9 k5 p1 p4 p5 p9 p0 g1 g4 g9 w996 l999 w1008 hR; omega); (next => clear * - j0 j1 j4 j5 k5 p1 p4 p5 p0 g1 g4 w996 l999 w1008 hR; omega); (next => clear * - j0 j1 j4 j5 k5 p1 p4 p5 p0 g1 g4 w996 l999 w1008 hR; omega))
  ·
    have l1010 := L3 (1) (s 7 + q) (by clear * - hs964; omega) (by clear * - hs964; omega)
    have l1011 := L3 (1) (s 7 + q - 1) (by clear * - hs964; omega) (by clear * - hs964; omega)
    have A1012 := loc2t (s 0 + q)
    have w1013 := Wc (s 0) (s 0 + q) (by ring)
    have w1014 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1012 (by clear * - m7 m8 m9 hlast hs964; omega) (by clear * - hq1 m0 m1 m2 hs964; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 j6 k5 p4 p5 p6 p7 g4 g6 w963 l1011 w1013 w1014 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w1013 w1014 hR; omega); (next => clear * - j0 j4 j5 j6 k5 p4 p5 p6 p7 g4 g6 w963 l1011 w1013 w1014 hR; omega); (next => clear * - j4 j8 j9 p4 p8 p9 p0 g4 g8 g9 w962 l1010 w1014 hR; omega); (next => clear * - j0 j4 j5 j6 k5 p4 p5 p6 p7 g4 g6 w963 l1011 w1013 w1014 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1013 w1014 hR; omega); (next => clear * - j0 j4 j5 j6 k5 p4 p5 p6 p7 g4 g6 w963 l1011 w1013 w1014 hR; omega))
  ·
    have l1015 := L4 (1) (s 7 + q) (by clear * - hs964; omega) (by clear * - m4 hs964; omega)
    have l1016 := L3 (1) (s 7 + q - 1) (by clear * - m3 hs964; omega) (by clear * - hs964; omega)
    have A1017 := loc2t (s 0 + q)
    have w1018 := Wc (s 0) (s 0 + q) (by ring)
    have w1019 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1017 (by clear * - m7 m8 m9 hlast hs964; omega) (by clear * - hq1 m0 m1 m2 m3 hs964; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 j6 k5 p4 p5 p6 p7 g4 g6 w963 l1016 w1018 w1019 hR; omega); (next => clear * - j0 j5 j8 j9 k5 p5 p8 p9 p0 g8 g9 w962 l1015 w1018 hR; omega); (next => clear * - j0 j4 j5 j6 k5 p4 p5 p6 p7 g4 g6 w963 l1016 w1018 w1019 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1018 w1019 hR; omega); (next => clear * - j0 j4 j5 j6 k5 p4 p5 p6 p7 g4 g6 w963 l1016 w1018 w1019 hR; omega))
  ·
    have l1020 := L4 (1) (s 7 + q) (by clear * - hs964; omega) (by clear * - hs964; omega)
    have l1021 := L4 (1) (s 7 + q - 1) (by clear * - hs964; omega) (by clear * - hs964; omega)
    have A1022 := loc2t (s 0 + q)
    have w1023 := Wc (s 0) (s 0 + q) (by ring)
    have w1024 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1022 (by clear * - m7 m8 m9 hlast hs964; omega) (by clear * - hq1 m0 m1 m2 m3 hs964; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 k5 p5 p6 p7 g6 g7 w962 l1020 w1023 w1024 hR; omega); (next => clear * - j0 j5 j8 j9 k5 p5 p8 p9 p0 g8 g9 w962 l1020 w1023 hR; omega); (next => clear * - j0 j5 j6 j7 k5 p5 p6 p7 g6 g7 w962 l1020 w1023 w1024 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1023 w1024 hR; omega); (next => clear * - j0 j5 j6 j7 k5 p5 p6 p7 g6 g7 w962 l1020 w1023 w1024 hR; omega))
theorem sub1004995 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1004944 : s 0 + q = (s 3 + 0 * K))
    (hs1004951 : s 3 - q = (s 0 + 0 * K))
    (hs1004958 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1004942 := Wc (s 0) (s 0 + q) (by ring)
  have w1004943 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1004945 := L3 (0) (s 0 + q) (by clear * - hs1004944; omega) (by clear * - m3 hs1004944; omega)
  have l1004946 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1004944; omega) (by clear * - hs1004944; omega)
  have w1004949 := Wc (s 3 - q) (s 3) (by ring)
  have w1004950 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1004952 := L0 (0) (s 3 - q) (by clear * - hs1004944; omega) (by clear * - m0 hs1004944; omega)
  have l1004953 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1004944; omega) (by clear * - hs1004944; omega)
  have w1004956 := Wc (s 9) (s 9 + q) (by ring)
  have w1004957 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1004993 := L2 (1) (s 9 + q) (by clear * - hs1004958; omega) (by clear * - hs1004958; omega)
  have l1004994 := L2 (1) (s 9 + q - 1) (by clear * - hs1004958; omega) (by clear * - hs1004958; omega)
  have A1004996 := loc2u (s 0 - q)
  have w1004997 := Wc (s 0 - q) (s 0) (by ring)
  have w1004998 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs1004999 : s 0 - q = (s 5 - 1 * K) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004996 (by clear * - hq1 hs1004944; omega) (by clear * - m0 m1 hs1004958; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j9 p3 p0 g3 g9 w1004957 l1004994 w1004998 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w1004997 w1004998 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k5 k8 p5 p6 p7 p8 p9 p0 g6 g7 g9 w1004997 w1004998 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 j9 k8 p6 p7 p8 p9 p0 g6 g7 g9 w1004997 w1004998 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1004997 w1004998 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1004997 w1004998 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k5 p4 p5 p6 p7 g4 g6 g7 w1004942 l1004945 w1004997 w1004998 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k5 p4 p5 p6 p7 g4 g6 g7 w1004942 l1004945 w1004997 w1004998 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1004998 hR; omega)
  clear A1004996
  rcases hs1004999 with hs1004999 | hs1004999
  ·
    have l1005000 := L5 (-1) (s 0 - q) (by clear * - hs1004999; omega) (by clear * - m5 hs1004999; omega)
    have l1005001 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs1004999; omega) (by clear * - hs1004999; omega)
    have A1005002 := loc2t (s 5 + q)
    have w1005003 := Wc (s 5) (s 5 + q) (by ring)
    have w1005004 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1005005 : s 5 + q = (s 0 + 1 * K) := by clear * - hs1004999; omega
    clear A1005002
    have l1005006 := L0 (1) (s 5 + q) (by clear * - hs1005005; omega) (by clear * - m0 hs1004999; omega)
    have l1005007 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs1004999; omega) (by clear * - hs1004999; omega)
    have A1005008 := loc2t (s 7 + q)
    have w1005009 := Wc (s 7) (s 7 + q) (by ring)
    have w1005010 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1005011 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005008 (by clear * - m5 m6 hs1004999; omega) (by clear * - m7 m8 hs1004958; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j6 j7 p6 p7 g6 g7 w1004997 l1005000 w1005009 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 g1 g6 g7 w1004997 l1005000 w1005009 hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w1004997 l1005000 w1005010 hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w1004997 l1005000 w1005010 hR; omega); (next => clear * - hR; omega)
    clear A1005008
    have l1005012 := L2 (1) (s 7 + q) (by clear * - hs1005011; omega) (by clear * - hs1005011; omega)
    have l1005013 := L2 (1) (s 7 + q - 1) (by clear * - hs1005011; omega) (by clear * - hs1005011; omega)
    have A1005014 := loc2t (s 8 + q)
    have w1005015 := Wc (s 8) (s 8 + q) (by ring)
    have w1005016 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1005017 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 hs1004958 hs1005011; omega
    clear A1005014
    have l1005018 := L2 (1) (s 8 + q) (by clear * - hs1005017; omega) (by clear * - hs1005017; omega)
    have l1005019 := L2 (1) (s 8 + q - 1) (by clear * - hs1005017; omega) (by clear * - hs1005017; omega)
    have A1005020 := loc2u (s 1 - q)
    have w1005021 := Wc (s 1 - q) (s 1) (by ring)
    have w1005022 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1005023 : ((s 5 - 1 * K) < s 1 - q ∧ s 1 - q < (s 6 - 1 * K)) := by have hR := rU_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005020 (by clear * - m0 hs1004999; omega) (by clear * - m1 hs1005011; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w1004997 l1005000 w1005021 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w1004997 l1005000 w1005021 hR; omega)
    clear A1005020
    have l1005024 := L5 (-1) (s 1 - q) (by clear * - hs1005023; omega) (by clear * - hs1005023; omega)
    have l1005025 := L5 (-1) (s 1 - q - 1) (by clear * - hs1005023; omega) (by clear * - hs1005023; omega)
    have A1005026 := loc2t (s 6 + q)
    have w1005027 := Wc (s 6) (s 6 + q) (by ring)
    have w1005028 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1005029 : s 6 + q = (s 2 + 1 * K) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005026 (by clear * - hs1005023; omega) (by clear * - m6 m7 m8 hs1004958; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j6 p1 p6 g1 g6 w1004997 l1005000 w1005027 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p7 g6 g7 w1005009 l1005012 w1005028 hR; omega)
    clear A1005026
    have l1005030 := L2 (1) (s 6 + q) (by clear * - hs1005029; omega) (by clear * - m6 m7 m8 hs1004958; omega)
    have l1005031 := L1 (1) (s 6 + q - 1) (by clear * - hs1005023; omega) (by clear * - hs1005029; omega)
    have A1005032 := loc2t (s 2 + q)
    have w1005033 := Wc (s 2) (s 2 + q) (by ring)
    have w1005034 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1005035 : s 2 + q = (s 4 + 0 * K) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005032 (by clear * - m0 m1 hs1004944; omega) (by clear * - hq1 hs1005029; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j6 j7 p1 p2 p6 p7 g1 g6 g7 w1004997 l1005000 w1005009 l1005012 w1005033 w1005034 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1004998 l1005001 w1005034 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1004998 l1005001 w1005034 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w1005009 l1005012 w1005033 hR; omega)
    clear A1005032
    have l1005036 := L4 (0) (s 2 + q) (by clear * - hs1005035; omega) (by clear * - m4 hs1005035; omega)
    have l1005037 := L3 (0) (s 2 + q - 1) (by clear * - m0 m1 hs1004944; omega) (by clear * - hs1005035; omega)
    have A1005038 := loc2t (s 1 + q)
    have w1005039 := Wc (s 1) (s 1 + q) (by ring)
    have w1005040 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1005041 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 hs1004944 hs1005035; omega
    clear A1005038
    have l1005042 := L3 (0) (s 1 + q) (by clear * - hs1005041; omega) (by clear * - hs1005041; omega)
    have l1005043 := L3 (0) (s 1 + q - 1) (by clear * - hs1005041; omega) (by clear * - hs1005041; omega)
    have A1005044 := loc2t (s 3 + q)
    have w1005045 := Wc (s 3) (s 3 + q) (by ring)
    have w1005046 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_13_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005044 (by clear * - hA m4 hs1004944 hs1004999 hs1005029 hs1005035; omega) (by clear * - m3 m4 hs1004999; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j6 p1 p2 p6 g1 g6 w1004997 l1005000 w1005034 l1005037 w1005045 hR; omega); (next => clear * - j1 j6 p1 p2 p6 g1 g6 w1004997 l1005000 w1005034 l1005037 w1005045 hR; omega); (next => clear * - j0 j1 j7 p1 p2 g0 g1 g7 w1004943 l1004946 w1005010 l1005013 w1005034 l1005037 w1005045 hR; omega); (next => clear * - j0 j1 j7 p1 p2 g0 g1 g7 w1004943 l1004946 w1005010 l1005013 w1005034 l1005037 w1005045 hR; omega); (next => clear * - j1 j6 j7 p1 p2 p6 p7 p9 g1 g6 g7 w1004957 l1004994 w1004997 l1005000 w1005009 l1005012 w1005034 l1005037 w1005045 hR; omega); (next => clear * - j1 j6 j7 p1 p2 p6 p7 p9 g1 g6 g7 w1004957 l1004994 w1004997 l1005000 w1005009 l1005012 w1005034 l1005037 w1005045 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1005034 l1005037 w1005045 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1005034 l1005037 w1005045 hR; omega))
  ·
    have l1005047 := L8 (-1) (s 0 - q) (by clear * - hs1004999; omega) (by clear * - m0 m1 hs1004958; omega)
    have l1005048 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1004999; omega) (by clear * - hs1004999; omega)
    have A1005049 := loc2t (s 3 + q)
    have w1005050 := Wc (s 3) (s 3 + q) (by ring)
    have w1005051 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1005052 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005049 (by clear * - hA m0 m1 hs1004944 hs1004958 hs1004999; omega) (by clear * - m3 m4 m5 m6 m7 hs1004999; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 k5 p4 p5 p6 p7 p0 g4 g6 g7 w1004942 l1004945 w1004998 l1005048 w1005050 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k5 p4 p5 p6 p7 p0 g4 g6 g7 w1004942 l1004945 w1004998 l1005048 w1005050 hR; omega)
    clear A1005049
    have l1005053 := L8 (0) (s 3 + q) (by clear * - hs1005052; omega) (by clear * - hs1005052; omega)
    have l1005054 := L8 (0) (s 3 + q - 1) (by clear * - hs1005052; omega) (by clear * - hs1005052; omega)
    have A1005055 := loc2t (s 1 + q)
    have w1005056 := Wc (s 1) (s 1 + q) (by ring)
    have w1005057 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1005058 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005055 (by clear * - m0 hs1004944; omega) (by clear * - hq1 m1 hs1004958; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j4 j5 j6 j7 j8 k5 k8 p1 p4 p5 p6 p7 p8 p9 g1 g4 g6 g7 w1004943 l1004946 w1004957 l1004994 w1005050 l1005053 w1005056 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1004942 l1004945 w1005056 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1004942 l1004945 w1005056 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k5 k8 p1 p4 p5 p6 p7 p8 p9 g4 g6 g7 w1004943 l1004946 w1004957 l1004994 w1005050 l1005053 w1005057 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p6 g1 g6 w1005056 w1005057 hR; omega); (next => clear * - j0 j1 j4 j5 j6 k5 p1 p4 p5 p6 p9 g1 g4 g6 w1004943 l1004946 w1004957 l1004994 w1005050 l1005053 w1005056 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1004998 l1005048 w1005056 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1004998 l1005048 w1005056 hR; omega); (next => clear * - j0 j1 j4 j5 j6 j7 k5 p1 p4 p5 p6 p7 p9 g1 g4 g6 g7 w1004942 w1004943 l1004945 l1004946 w1004957 l1004994 w1005056 w1005057 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j6 j7 j8 k3 k5 k8 p1 p3 p4 p5 p6 p7 p8 p9 g1 g4 g6 g7 w1004943 l1004946 w1004957 l1004994 w1005056 hR; omega)
    clear A1005055
    have l1005059 := L5 (0) (s 1 + q) (by clear * - hs1005058; omega) (by clear * - hs1005058; omega)
    have l1005060 := L5 (0) (s 1 + q - 1) (by clear * - hs1005058; omega) (by clear * - hs1005058; omega)
    have A1005061 := loc2t (s 2 + q)
    have w1005062 := Wc (s 2) (s 2 + q) (by ring)
    have w1005063 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1005064 : s 2 + q = (s 6 + 0 * K) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005061 (by clear * - m1 hs1005058; omega) (by clear * - m0 m6 m7 hs1004958 hs1004999 hs1005058; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j6 j7 j8 k8 p1 p3 p6 p7 p8 g1 g3 g6 g7 w1004943 l1004946 w1005050 l1005053 w1005056 l1005059 w1005062 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p2 p6 g1 g6 w1005057 l1005060 w1005063 hR; omega); (next => clear * - j0 j1 j4 j5 j6 k5 p1 p2 p4 p5 p6 p9 g1 g4 g6 w1004943 l1004946 w1004957 l1004994 w1005050 l1005053 w1005063 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1004998 l1005048 w1005063 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1004998 l1005048 w1005063 hR; omega); (next => clear * - j0 j1 j6 j7 j8 k8 p1 p2 p6 p7 p8 p9 g1 g6 g7 w1004943 l1004946 w1004957 l1004994 w1005057 l1005060 w1005063 hR; omega)
    clear A1005061
    have l1005065 := L6 (0) (s 2 + q) (by clear * - hs1005064; omega) (by clear * - m6 hs1005064; omega)
    have l1005066 := L5 (0) (s 2 + q - 1) (by clear * - m1 hs1005058; omega) (by clear * - hs1005064; omega)
    have A1005067 := loc2t (s 5 + q)
    have w1005068 := Wc (s 5) (s 5 + q) (by ring)
    have w1005069 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005067 (by clear * - m3 m4 hs1005052; omega) (by clear * - m6 m7 hs1004999 hs1005058; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j6 j7 j8 k8 p1 p6 p7 p8 p9 g1 g6 g7 w1004943 l1004946 w1004957 l1004994 w1005056 l1005059 w1005068 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1005056 l1005059 w1005068 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1005056 l1005059 w1005068 hR; omega))

theorem sub1004954 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1004944 : s 0 + q = (s 3 + 0 * K))
    (hs1004951 : s 3 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1004942 := Wc (s 0) (s 0 + q) (by ring)
  have w1004943 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1004945 := L3 (0) (s 0 + q) (by clear * - hs1004944; omega) (by clear * - m3 hs1004944; omega)
  have l1004946 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1004944; omega) (by clear * - hs1004944; omega)
  have w1004949 := Wc (s 3 - q) (s 3) (by ring)
  have w1004950 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1004952 := L0 (0) (s 3 - q) (by clear * - hs1004944; omega) (by clear * - m0 hs1004944; omega)
  have l1004953 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1004944; omega) (by clear * - hs1004944; omega)
  have A1004955 := loc2t (s 9 + q)
  have w1004956 := Wc (s 9) (s 9 + q) (by ring)
  have w1004957 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1004958 : s 9 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by have hR := rT_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004955 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs1004944; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1004957 hR; omega); (next => clear * - j9 g9 w1004957 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g7 g9 w1004943 l1004946 w1004956 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004956 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1004956 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1004955
  rcases hs1004958 with hs1004958 | hs1004958
  ·
    have l1004959 := L2 (1) (s 9 + q) (by clear * - hs1004958; omega) (by clear * - m2 hs1004958; omega)
    have l1004960 := L1 (1) (s 9 + q - 1) (by clear * - m1 hs1004958; omega) (by clear * - hs1004958; omega)
    have A1004961 := loc2u (s 2 - q)
    have w1004962 := Wc (s 2 - q) (s 2) (by ring)
    have w1004963 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1004964 : s 2 - q = (s 9 - 1 * K) := by clear * - hs1004958; omega
    clear A1004961
    have l1004965 := L9 (-1) (s 2 - q) (by clear * - hs1004964; omega) (by clear * - m9 hlast hs1004964; omega)
    have l1004966 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hs1004958; omega) (by clear * - hs1004958; omega)
    have A1004967 := loc2u (s 0 - q)
    have w1004968 := Wc (s 0 - q) (s 0) (by ring)
    have w1004969 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1004970 : s 0 - q = (s 5 - 1 * K) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004967 (by clear * - hq1 hs1004944; omega) (by clear * - m0 m1 hs1004958; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j4 j5 j6 j7 j8 k5 k8 p1 p4 p5 p6 p7 p8 p9 g1 g4 g6 g7 w1004942 l1004945 w1004957 l1004960 w1004969 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w1004968 w1004969 hR; omega); (next => clear * - j0 j1 j5 j6 j7 j8 k5 k8 p1 p5 p6 p7 p8 p9 g1 g6 g7 w1004957 l1004960 w1004968 w1004969 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j6 j7 j8 k8 p1 p6 p7 p8 p9 g1 g6 g7 w1004957 l1004960 w1004969 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1004968 w1004969 hR; omega); (next => clear * - j0 j1 j7 j8 k8 p1 p7 p8 p9 g1 g7 w1004957 l1004960 w1004969 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k5 p4 p5 p6 p7 g4 g6 g7 w1004942 l1004945 w1004968 w1004969 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k5 p4 p5 p6 p7 g4 g6 g7 w1004942 l1004945 w1004968 w1004969 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p9 g0 g1 w1004957 l1004960 w1004969 hR; omega)
    clear A1004967
    rcases hs1004970 with hs1004970 | hs1004970
    ·
      have l1004971 := L5 (-1) (s 0 - q) (by clear * - hs1004970; omega) (by clear * - m5 hs1004970; omega)
      have l1004972 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs1004970; omega) (by clear * - hs1004970; omega)
      have A1004973 := loc2t (s 5 + q)
      have w1004974 := Wc (s 5) (s 5 + q) (by ring)
      have w1004975 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1004976 : s 5 + q = (s 0 + 1 * K) := by clear * - hs1004970; omega
      clear A1004973
      have l1004977 := L0 (1) (s 5 + q) (by clear * - hs1004970; omega) (by clear * - m0 hs1004970; omega)
      have l1004978 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs1004970; omega) (by clear * - hs1004970; omega)
      have A1004979 := loc2t (s 6 + q)
      have w1004980 := Wc (s 6) (s 6 + q) (by ring)
      have w1004981 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1004982 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004979 (by clear * - m5 hs1004976; omega) (by clear * - m6 m7 m8 hs1004958; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w1004968 l1004971 w1004980 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w1004968 l1004971 w1004980 hR; omega)
      clear A1004979
      have l1004983 := L0 (1) (s 6 + q) (by clear * - hs1004982; omega) (by clear * - hs1004982; omega)
      have l1004984 := L0 (1) (s 6 + q - 1) (by clear * - hs1004982; omega) (by clear * - hs1004982; omega)
      have A1004985 := loc2t (s 7 + q)
      have w1004986 := Wc (s 7) (s 7 + q) (by ring)
      have w1004987 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004985 (by clear * - m5 m6 hs1004970; omega) (by clear * - m7 m8 hs1004958; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 p6 p7 g6 g7 w1004968 l1004971 w1004986 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 g1 g6 g7 w1004968 l1004971 w1004986 hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w1004968 l1004971 w1004987 hR; omega))
    ·
      have l1004988 := L8 (-1) (s 0 - q) (by clear * - hs1004970; omega) (by clear * - m0 m1 hs1004958; omega)
      have l1004989 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1004970; omega) (by clear * - hs1004970; omega)
      have A1004990 := loc2t (s 3 + q)
      have w1004991 := Wc (s 3) (s 3 + q) (by ring)
      have w1004992 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004990 (by clear * - hA m3 m4 m5 m6 m7 hs1004944 hs1004970; omega) (by clear * - hq1 hs1004944; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j3 j4 j5 j6 j7 j8 k3 k5 k8 p1 p3 p4 p5 p6 p7 p8 p9 g1 g4 g6 g7 w1004943 l1004946 w1004957 l1004960 w1004992 hR; omega); (next => clear * - j0 j1 j3 p1 p9 p0 g0 g1 g3 w1004957 l1004960 w1004991 w1004992 hR; omega); (next => clear * - j0 j4 j5 j6 j7 k5 p4 p5 p6 p7 p0 g4 g6 g7 w1004942 l1004945 w1004969 l1004989 w1004991 hR; omega))
  ·
    have l1004993 := L2 (1) (s 9 + q) (by clear * - hs1004958; omega) (by clear * - hs1004958; omega)
    have l1004994 := L2 (1) (s 9 + q - 1) (by clear * - hs1004958; omega) (by clear * - hs1004958; omega)
    exact sub1004995 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1004944 hs1004951 hs1004958

theorem sub1004947 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1004944 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1004942 := Wc (s 0) (s 0 + q) (by ring)
  have w1004943 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1004945 := L3 (0) (s 0 + q) (by clear * - hs1004944; omega) (by clear * - m3 hs1004944; omega)
  have l1004946 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1004944; omega) (by clear * - hs1004944; omega)
  have A1004948 := loc2u (s 3 - q)
  have w1004949 := Wc (s 3 - q) (s 3) (by ring)
  have w1004950 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs1004951 : s 3 - q = (s 0 + 0 * K) := by clear * - hs1004944; omega
  clear A1004948
  have l1004952 := L0 (0) (s 3 - q) (by clear * - hs1004944; omega) (by clear * - m0 hs1004944; omega)
  have l1004953 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1004944; omega) (by clear * - hs1004944; omega)
  exact sub1004954 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1004944 hs1004951

theorem sub1004940 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1004941 := loc2t (s 0 + q)
  have w1004942 := Wc (s 0) (s 0 + q) (by ring)
  have w1004943 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1004944 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1004941 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g6 g7 g9 w1004943 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k8 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g6 g7 g9 w1004942 w1004943 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1004943 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1004943 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g7 g9 w1004942 w1004943 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k5 k8 p4 p5 p6 p7 p8 p9 p0 g4 g6 g7 g9 w1004942 w1004943 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w1004942 w1004943 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k5 k8 p5 p6 p7 p8 p9 p0 g6 g7 g9 w1004942 w1004943 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 j9 k8 p6 p7 p8 p9 p0 g6 g7 g9 w1004942 w1004943 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1004942 w1004943 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1004942 w1004943 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 p1 p2 p3 p4 p5 p6 p7 g2 g4 g6 g7 w1004942 w1004943 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k3 k5 p1 p2 p3 p4 p5 p6 p7 g2 g4 g6 g7 w1004942 w1004943 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1004943 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g6 g7 g9 w1004942 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g4 g6 g7 g9 w1004942 hR; omega)
  clear A1004941
  rcases hs1004944 with hs1004944 | hs1004944 | hs1004944
  ·
    have l1004945 := L3 (0) (s 0 + q) (by clear * - hs1004944; omega) (by clear * - m3 hs1004944; omega)
    have l1004946 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1004944; omega) (by clear * - hs1004944; omega)
    exact sub1004947 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1004944
  ·
    have l1005070 := L5 (0) (s 0 + q) (by clear * - hs1004944; omega) (by clear * - m5 hs1004944; omega)
    have l1005071 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1004944; omega) (by clear * - hs1004944; omega)
    have A1005072 := loc2u (s 0 - q)
    have w1005073 := Wc (s 0 - q) (s 0) (by ring)
    have w1005074 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1005075 : s 0 - q = (s 8 - 1 * K) := by have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005072 (by clear * - hq1 hs1004944; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j6 j7 j8 j9 k8 p6 p7 p8 p9 p0 g6 g7 g9 w1004942 l1005070 w1005074 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1005073 w1005074 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1005073 w1005074 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w1004942 l1005070 w1005073 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w1004942 l1005070 w1005073 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1005074 hR; omega); (next => clear * - j9 p9 p0 g9 w1005074 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k8 p6 p7 p8 p9 p0 g6 g7 g9 w1004942 l1005070 w1005073 hR; omega)
    clear A1005072
    have l1005076 := L8 (-1) (s 0 - q) (by clear * - hs1005075; omega) (by clear * - m8 hs1005075; omega)
    have l1005077 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1005075; omega) (by clear * - hs1005075; omega)
    have A1005078 := loc2t (s 5 + q)
    have w1005079 := Wc (s 5) (s 5 + q) (by ring)
    have w1005080 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1005081 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005078 (by clear * - hA m0 m1 m2 m3 m4 hs1004944 hs1005075; omega) (by clear * - m5 m6 m7 hs1005075; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 p0 g6 g7 w1005074 l1005077 w1005079 hR; omega); (next => clear * - j6 j7 p6 p7 p0 g6 g7 w1005074 l1005077 w1005079 hR; omega)
    clear A1005078
    have l1005082 := L8 (0) (s 5 + q) (by clear * - hs1005081; omega) (by clear * - hs1005081; omega)
    have l1005083 := L8 (0) (s 5 + q - 1) (by clear * - hs1005081; omega) (by clear * - hs1005081; omega)
    have A1005084 := loc2t (s 1 + q)
    have w1005085 := Wc (s 1) (s 1 + q) (by ring)
    have w1005086 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005084 (by clear * - m0 hs1004944; omega) (by clear * - m1 m2 m3 m4 hs1005081; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j6 j7 j8 k8 p1 p5 p6 p7 p8 g1 g6 g7 w1004943 l1005071 w1005079 w1005080 l1005082 l1005083 w1005085 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w1004942 l1005070 w1005085 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w1004942 l1005070 w1005085 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1005074 l1005077 w1005085 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1005074 l1005077 w1005085 hR; omega); (next => clear * - j6 j7 p1 p6 p7 g6 g7 w1004942 l1005070 w1005086 hR; omega); (next => clear * - j0 j1 j6 j7 j8 k8 p1 p5 p6 p7 p8 g1 g6 g7 w1004942 w1004943 l1005070 l1005071 w1005080 l1005083 w1005085 hR; omega))
  ·
    have l1005087 := L8 (0) (s 0 + q) (by clear * - hs1004944; omega) (by clear * - m8 hs1004944; omega)
    have l1005088 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1004944; omega) (by clear * - hs1004944; omega)
    have A1005089 := loc2t (s 1 + q)
    have w1005090 := Wc (s 1) (s 1 + q) (by ring)
    have w1005091 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1005092 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005089 (by clear * - m0 hs1004944; omega) (by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 hs1004944; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1005090 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1005090 hR; omega)
    clear A1005089
    have l1005093 := L8 (0) (s 1 + q) (by clear * - hs1005092; omega) (by clear * - hs1005092; omega)
    have l1005094 := L8 (0) (s 1 + q - 1) (by clear * - hs1005092; omega) (by clear * - hs1005092; omega)
    have A1005095 := loc2t (s 5 + q)
    have w1005096 := Wc (s 5) (s 5 + q) (by ring)
    have w1005097 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1005098 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005095 (by clear * - m1 m2 m3 m4 hs1005092; omega) (by clear * - hq1 m5 m6 m7 hs1004944; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j5 p1 p0 g0 g1 g5 w1005090 l1005093 w1005096 w1005097 hR; omega); (next => clear * - j6 j7 p6 p7 p0 g6 g7 w1004943 l1005088 w1005096 hR; omega)
    clear A1005095
    have l1005099 := L8 (0) (s 5 + q) (by clear * - hs1005098; omega) (by clear * - hs1005098; omega)
    have l1005100 := L8 (0) (s 5 + q - 1) (by clear * - hs1005098; omega) (by clear * - hs1005098; omega)
    have A1005101 := loc2t (s 2 + q)
    have w1005102 := Wc (s 2) (s 2 + q) (by ring)
    have w1005103 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1005104 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 hs1005092 hs1005098; omega
    clear A1005101
    have l1005105 := L8 (0) (s 2 + q) (by clear * - hs1005104; omega) (by clear * - hs1005104; omega)
    have l1005106 := L8 (0) (s 2 + q - 1) (by clear * - hs1005104; omega) (by clear * - hs1005104; omega)
    have A1005107 := loc2t (s 3 + q)
    have w1005108 := Wc (s 3) (s 3 + q) (by ring)
    have w1005109 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1005110 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 hs1005092 hs1005098; omega
    clear A1005107
    have l1005111 := L8 (0) (s 3 + q) (by clear * - hs1005110; omega) (by clear * - hs1005110; omega)
    have l1005112 := L8 (0) (s 3 + q - 1) (by clear * - hs1005110; omega) (by clear * - hs1005110; omega)
    have A1005113 := loc2t (s 4 + q)
    have w1005114 := Wc (s 4) (s 4 + q) (by ring)
    have w1005115 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1005116 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 hs1005092 hs1005098; omega
    clear A1005113
    have l1005117 := L8 (0) (s 4 + q) (by clear * - hs1005116; omega) (by clear * - hs1005116; omega)
    have l1005118 := L8 (0) (s 4 + q - 1) (by clear * - hs1005116; omega) (by clear * - hs1005116; omega)
    have A1005119 := loc2t (s 6 + q)
    have w1005120 := Wc (s 6) (s 6 + q) (by ring)
    have w1005121 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1005122 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005119 (by clear * - m1 m2 m3 m4 m5 hs1005092; omega) (by clear * - hq1 m6 m7 hs1004944; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j7 j8 k8 p1 p7 p8 p0 g1 g7 w1005090 l1005093 w1005120 hR; omega); (next => clear * - j0 j1 j5 p1 p6 p0 g0 g1 g5 w1005090 l1005093 w1005097 l1005100 w1005121 hR; omega)
    clear A1005119
    have l1005123 := L8 (0) (s 6 + q) (by clear * - hs1005122; omega) (by clear * - hs1005122; omega)
    have l1005124 := L8 (0) (s 6 + q - 1) (by clear * - hs1005122; omega) (by clear * - hs1005122; omega)
    have A1005125 := loc2t (s 7 + q)
    have w1005126 := Wc (s 7) (s 7 + q) (by ring)
    have w1005127 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1005128 : s 7 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005125 (by clear * - m1 m2 m3 m4 m5 m6 hs1005092; omega) (by clear * - hq1 m7 hs1004944; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 p6 p7 g6 g7 w1005096 l1005099 w1005126 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j7 j8 k8 p1 p8 p0 g1 g7 w1005090 l1005093 w1005127 hR; omega)
    clear A1005125
    have l1005129 := L9 (0) (s 7 + q) (by clear * - hs1005128; omega) (by clear * - hq1 m7 hs1004944; omega)
    have l1005130 := L8 (0) (s 7 + q - 1) (by clear * - m1 m2 m3 m4 m5 m6 hs1005092; omega) (by clear * - hs1005128; omega)
    have A1005131 := loc2t (s 8 + q)
    have w1005132 := Wc (s 8) (s 8 + q) (by ring)
    have w1005133 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1005131 (by clear * - m7 hs1005128; omega) (by clear * - hq1 hs1004944; omega); clear * - j0 j1 p1 p0 g0 g1 w1005090 l1005093 w1005132 hR; omega)

end J10CycleWords
