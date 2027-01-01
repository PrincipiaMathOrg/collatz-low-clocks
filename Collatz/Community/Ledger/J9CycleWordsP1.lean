import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 1

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
---------, --------+, -------+-, -------++, ------+--, ------+-+, ------++-, ------+++, -----+---, -----+--+, -----+-+-, -----+-++, -----++--, -----++-+, -----+++-, -----++++, ----+----, ----+---+, ----+--+-, ----+--++ of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub1 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  exfalso; (clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g1 g2 g3 g4 g5 g6 g7 g8; omega)
theorem sub2 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3 := loc2t (s 8 + q)
  have w4 := Wc (s 8) (s 8 + q) (by ring)
  have w5 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g1 g2 g3 g4 g5 g6 g7 w4 w5 A3; rcases A3 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub6 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A7 := loc2t (s 7 + q)
  have w8 := Wc (s 7) (s 7 + q) (by ring)
  have w9 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g1 g2 g3 g4 g5 g6 g8 w8 w9 A7; rcases A7 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub10 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11 := loc2t (s 7 + q)
  have w12 := Wc (s 7) (s 7 + q) (by ring)
  have w13 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs14 : ((s 5 + 1 * K) < s 7 + q ∧ s 7 + q < (s 6 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 g7 w12 w13 A11; rcases A11 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11
  have l15 := L5 (1) (s 7 + q) (by clear * - hs14; omega) (by clear * - hs14; omega)
  have l16 := L5 (1) (s 7 + q - 1) (by clear * - hs14; omega) (by clear * - hs14; omega)
  have A17 := loc2t (s 0 + q)
  have w18 := Wc (s 0) (s 0 + q) (by ring)
  have w19 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m7 m8 hlast j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 g6 hs14 w18 A17; rcases A17 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub20 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A21 := loc2t (s 6 + q)
  have w22 := Wc (s 6) (s 6 + q) (by ring)
  have w23 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g1 g2 g3 g4 g5 g7 g8 w22 w23 A21; rcases A21 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub24 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A25 := loc2t (s 6 + q)
  have w26 := Wc (s 6) (s 6 + q) (by ring)
  have w27 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs28 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 k7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 w26 w27 A25; rcases A25 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A25
  rcases hs28 with hs28 | hs28
  ·
    have l29 := L7 (0) (s 6 + q) (by clear * - hs28; omega) (by clear * - hs28; omega)
    have l30 := L7 (0) (s 6 + q - 1) (by clear * - hs28; omega) (by clear * - hs28; omega)
    have A31 := loc2t (s 8 + q)
    have w32 := Wc (s 8) (s 8 + q) (by ring)
    have w33 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 j2 j3 j4 j5 j7 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g1 g2 g3 g4 g5 w27 hs28 l30 w32 w33 A31; rcases A31 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l34 := L4 (1) (s 6 + q) (by clear * - hs28; omega) (by clear * - hs28; omega)
    have l35 := L4 (1) (s 6 + q - 1) (by clear * - hs28; omega) (by clear * - hs28; omega)
    have A36 := loc2t (s 0 + q)
    have w37 := Wc (s 0) (s 0 + q) (by ring)
    have w38 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m6 m7 m8 hlast j1 j2 j3 j4 j5 p1 p2 p3 p4 p5 g1 g2 g3 g4 g5 hs28 w37 A36; rcases A36 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub39 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A40 := loc2t (s 6 + q)
  have w41 := Wc (s 6) (s 6 + q) (by ring)
  have w42 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs43 : ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 g7 w41 w42 A40; rcases A40 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A40
  have l44 := L4 (1) (s 6 + q) (by clear * - hs43; omega) (by clear * - hs43; omega)
  have l45 := L4 (1) (s 6 + q - 1) (by clear * - hs43; omega) (by clear * - hs43; omega)
  have A46 := loc2t (s 0 + q)
  have w47 := Wc (s 0) (s 0 + q) (by ring)
  have w48 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m3 m6 m7 m8 hlast j1 j2 j3 j4 p1 p2 p3 p4 p6 g1 g2 g3 g4 w42 hs43 l45 w47 A46; rcases A46 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub49 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A50 := loc2t (s 6 + q)
  have w51 := Wc (s 6) (s 6 + q) (by ring)
  have w52 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs53 : ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 g7 w51 w52 A50; rcases A50 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A50
  have l54 := L4 (1) (s 6 + q) (by clear * - hs53; omega) (by clear * - hs53; omega)
  have l55 := L4 (1) (s 6 + q - 1) (by clear * - hs53; omega) (by clear * - hs53; omega)
  have A56 := loc2t (s 0 + q)
  have w57 := Wc (s 0) (s 0 + q) (by ring)
  have w58 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m3 m6 m7 m8 hlast j1 j2 j3 j4 j5 p1 p2 p3 p4 p5 g1 g2 g3 g4 g5 hs53 w57 A56; rcases A56 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub59 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A60 := loc2t (s 5 + q)
  have w61 := Wc (s 5) (s 5 + q) (by ring)
  have w62 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g1 g2 g3 g4 g6 g7 g8 w61 w62 A60; rcases A60 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub63 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A64 := loc2t (s 5 + q)
  have w65 := Wc (s 5) (s 5 + q) (by ring)
  have w66 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs67 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 8 + 0 * K) ∨ ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 g7 w65 w66 A64; rcases A64 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A64
  rcases hs67 with hs67 | hs67 | hs67
  ·
    have l68 := L6 (0) (s 5 + q) (by clear * - hs67; omega) (by clear * - hs67; omega)
    have l69 := L6 (0) (s 5 + q - 1) (by clear * - hs67; omega) (by clear * - hs67; omega)
    have A70 := loc2t (s 8 + q)
    have w71 := Wc (s 8) (s 8 + q) (by ring)
    have w72 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m4 m7 m8 hlast j0 j1 j2 j3 j4 j7 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g3 g4 g7 w65 w66 hs67 l68 l69 w71 w72 A70; rcases A70 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l73 := L8 (0) (s 5 + q) (by clear * - hs67; omega) (by clear * - m8 hlast hs67; omega)
    have l74 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs67; omega) (by clear * - hs67; omega)
    have A75 := loc2t (s 0 + q)
    have w76 := Wc (s 0) (s 0 + q) (by ring)
    have w77 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs78 : s 0 + q = (s 6 + 0 * K) := by clear * - hA m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 j2 j3 j4 j6 j7 k6 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g4 w65 w66 hs67 l73 l74 w76 w77 A75; rcases A75 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A75
    have l79 := L6 (0) (s 0 + q) (by clear * - hs78; omega) (by clear * - m6 hs78; omega)
    have l80 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs78; omega) (by clear * - hs78; omega)
    have A81 := loc2t (s 1 + q)
    have w82 := Wc (s 1) (s 1 + q) (by ring)
    have w83 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs84 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m8 hlast j2 j3 j4 p2 p3 p4 p5 g2 g3 g4 w66 hs67 l74 hs78 w82 A81; rcases A81 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A81
    have l85 := L6 (0) (s 1 + q) (by clear * - hs84; omega) (by clear * - hs84; omega)
    have l86 := L6 (0) (s 1 + q - 1) (by clear * - hs84; omega) (by clear * - hs84; omega)
    have A87 := loc2t (s 2 + q)
    have w88 := Wc (s 2) (s 2 + q) (by ring)
    have w89 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m8 hlast j0 j1 j2 j3 j4 j6 k6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g3 g4 w65 w66 hs67 l73 l74 hs78 hs84 w88 A87; rcases A87 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l90 := L3 (1) (s 5 + q) (by clear * - hs67; omega) (by clear * - hs67; omega)
    have l91 := L3 (1) (s 5 + q - 1) (by clear * - hs67; omega) (by clear * - hs67; omega)
    have A92 := loc2t (s 0 + q)
    have w93 := Wc (s 0) (s 0 + q) (by ring)
    have w94 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m5 m6 m7 m8 hlast j1 j2 j3 j4 p1 p2 p3 p4 g1 g2 g3 g4 hs67 w93 A92; rcases A92 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub95 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A96 := loc2t (s 5 + q)
  have w97 := Wc (s 5) (s 5 + q) (by ring)
  have w98 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs99 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j8 k6 p1 p2 p3 p4 p5 p6 p8 p0 g0 g1 g2 g3 g4 g5 g8 w97 w98 A96; rcases A96 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A96
  rcases hs99 with hs99 | hs99
  ·
    have l100 := L6 (0) (s 5 + q) (by clear * - hs99; omega) (by clear * - hs99; omega)
    have l101 := L6 (0) (s 5 + q - 1) (by clear * - hs99; omega) (by clear * - hs99; omega)
    have A102 := loc2t (s 7 + q)
    have w103 := Wc (s 7) (s 7 + q) (by ring)
    have w104 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m4 m7 m8 hlast j0 j1 j2 j3 j4 j6 j8 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g1 g2 g3 g4 g8 w98 hs99 l101 w103 w104 A102; rcases A102 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l105 := L3 (1) (s 5 + q) (by clear * - hs99; omega) (by clear * - hs99; omega)
    have l106 := L3 (1) (s 5 + q - 1) (by clear * - hs99; omega) (by clear * - hs99; omega)
    have A107 := loc2t (s 0 + q)
    have w108 := Wc (s 0) (s 0 + q) (by ring)
    have w109 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m5 m6 m7 m8 hlast j1 j2 j3 p1 p2 p3 p5 g1 g2 g3 w98 hs99 l106 w108 A107; rcases A107 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub110 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A111 := loc2t (s 8 + q)
  have w112 := Wc (s 8) (s 8 + q) (by ring)
  have w113 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs114 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ ((s 5 + 1 * K) < s 8 + q ∧ s 8 + q < (s 6 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 j8 k6 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g2 g3 g4 g7 g8 w112 w113 A111; rcases A111 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A111
  rcases hs114 with hs114 | hs114
  ·
    have l115 := L0 (1) (s 8 + q) (by clear * - hs114; omega) (by clear * - hs114; omega)
    have l116 := L0 (1) (s 8 + q - 1) (by clear * - hs114; omega) (by clear * - hs114; omega)
    have A117 := loc2t (s 5 + q)
    have w118 := Wc (s 5) (s 5 + q) (by ring)
    have w119 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs120 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 k6 p1 p2 p3 p4 p5 p6 p8 p0 g1 g2 g3 g4 g5 w112 w113 hs114 l115 l116 w118 w119 A117; rcases A117 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A117
    have l121 := L6 (0) (s 5 + q) (by clear * - hs120; omega) (by clear * - hs120; omega)
    have l122 := L6 (0) (s 5 + q - 1) (by clear * - hs120; omega) (by clear * - hs120; omega)
    have A123 := loc2t (s 1 + q)
    have w124 := Wc (s 1) (s 1 + q) (by ring)
    have w125 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m4 m7 m8 hlast j1 j2 j3 j4 p2 p3 p4 p5 g1 g2 g3 g4 hs114 w118 w119 hs120 l121 l122 w125 A123; rcases A123 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l126 := L5 (1) (s 8 + q) (by clear * - hs114; omega) (by clear * - hs114; omega)
    have l127 := L5 (1) (s 8 + q - 1) (by clear * - hs114; omega) (by clear * - hs114; omega)
    have A128 := loc2t (s 0 + q)
    have w129 := Wc (s 0) (s 0 + q) (by ring)
    have w130 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs131 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m8 hlast j0 j6 j7 j8 k6 p6 p7 p8 p0 g7 g8 hs114 w129 w130 A128; rcases A128 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A128
    have l132 := L6 (0) (s 0 + q) (by clear * - hs131; omega) (by clear * - m6 hs131; omega)
    have l133 := L5 (0) (s 0 + q - 1) (by clear * - m8 hlast hs114; omega) (by clear * - hs131; omega)
    have A134 := loc2t (s 1 + q)
    have w135 := Wc (s 1) (s 1 + q) (by ring)
    have w136 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs137 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m6 j1 j7 p1 p7 g1 g7 hs114 w129 hs131 l132 w135 A134; rcases A134 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A134
    have l138 := L6 (0) (s 1 + q) (by clear * - hs137; omega) (by clear * - hs137; omega)
    have l139 := L6 (0) (s 1 + q - 1) (by clear * - hs137; omega) (by clear * - hs137; omega)
    have A140 := loc2t (s 2 + q)
    have w141 := Wc (s 2) (s 2 + q) (by ring)
    have w142 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m8 hlast j1 j2 j7 p1 p2 p7 g1 g2 g7 hs114 w129 l132 hs137 w141 A140; rcases A140 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub143 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A144 := loc2t (s 5 + q)
  have w145 := Wc (s 5) (s 5 + q) (by ring)
  have w146 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs147 : ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g3 g4 g5 g7 g8 w145 w146 A144; rcases A144 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A144
  have l148 := L3 (1) (s 5 + q) (by clear * - hs147; omega) (by clear * - hs147; omega)
  have l149 := L3 (1) (s 5 + q - 1) (by clear * - hs147; omega) (by clear * - hs147; omega)
  have A150 := loc2t (s 0 + q)
  have w151 := Wc (s 0) (s 0 + q) (by ring)
  have w152 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m5 m6 m7 m8 hlast j1 j2 j3 p1 p2 p3 p5 g1 g2 g3 w146 hs147 l149 w151 A150; rcases A150 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub153 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A154 := loc2t (s 5 + q)
  have w155 := Wc (s 5) (s 5 + q) (by ring)
  have w156 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs157 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) ∨ ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 k7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 w155 w156 A154; rcases A154 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A154
  rcases hs157 with hs157 | hs157
  ·
    have l158 := L7 (0) (s 5 + q) (by clear * - hs157; omega) (by clear * - hs157; omega)
    have l159 := L7 (0) (s 5 + q - 1) (by clear * - hs157; omega) (by clear * - hs157; omega)
    have A160 := loc2t (s 0 + q)
    have w161 := Wc (s 0) (s 0 + q) (by ring)
    have w162 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m4 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 k7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g3 g4 g5 g6 w156 hs157 l159 w162 A160; rcases A160 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l163 := L3 (1) (s 5 + q) (by clear * - hs157; omega) (by clear * - hs157; omega)
    have l164 := L3 (1) (s 5 + q - 1) (by clear * - hs157; omega) (by clear * - hs157; omega)
    have A165 := loc2t (s 0 + q)
    have w166 := Wc (s 0) (s 0 + q) (by ring)
    have w167 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m5 m6 m7 m8 hlast j1 j2 j3 j4 p1 p2 p3 p4 g1 g2 g3 g4 hs157 w166 A165; rcases A165 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub168 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A169 := loc2t (s 5 + q)
  have w170 := Wc (s 5) (s 5 + q) (by ring)
  have w171 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs172 : ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 g7 w170 w171 A169; rcases A169 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A169
  have l173 := L3 (1) (s 5 + q) (by clear * - hs172; omega) (by clear * - hs172; omega)
  have l174 := L3 (1) (s 5 + q - 1) (by clear * - hs172; omega) (by clear * - hs172; omega)
  have A175 := loc2t (s 0 + q)
  have w176 := Wc (s 0) (s 0 + q) (by ring)
  have w177 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m5 m6 m7 m8 hlast j1 j2 j3 p1 p2 p3 p5 g1 g2 g3 w171 hs172 l174 w176 A175; rcases A175 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub178 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A179 := loc2t (s 5 + q)
  have w180 := Wc (s 5) (s 5 + q) (by ring)
  have w181 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs182 : ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 g7 w180 w181 A179; rcases A179 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A179
  have l183 := L3 (1) (s 5 + q) (by clear * - hs182; omega) (by clear * - hs182; omega)
  have l184 := L3 (1) (s 5 + q - 1) (by clear * - hs182; omega) (by clear * - hs182; omega)
  have A185 := loc2t (s 0 + q)
  have w186 := Wc (s 0) (s 0 + q) (by ring)
  have w187 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m5 m6 m7 m8 hlast j1 j2 j3 j4 p1 p2 p3 p4 g1 g2 g3 g4 hs182 w186 A185; rcases A185 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub188 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A189 := loc2t (s 4 + q)
  have w190 := Wc (s 4) (s 4 + q) (by ring)
  have w191 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g1 g2 g3 g5 g6 g7 g8 w190 w191 A189; rcases A189 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub192 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A193 := loc2t (s 4 + q)
  have w194 := Wc (s 4) (s 4 + q) (by ring)
  have w195 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs196 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 g7 w194 w195 A193; rcases A193 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A193
  rcases hs196 with hs196 | hs196 | hs196
  ·
    have l197 := L5 (0) (s 4 + q) (by clear * - hs196; omega) (by clear * - hs196; omega)
    have l198 := L5 (0) (s 4 + q - 1) (by clear * - hs196; omega) (by clear * - hs196; omega)
    have A199 := loc2t (s 7 + q)
    have w200 := Wc (s 7) (s 7 + q) (by ring)
    have w201 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs202 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 p1 p2 p3 p4 p6 p7 p0 g0 g1 g2 g3 g4 g6 g7 w195 hs196 l198 w200 A199; rcases A199 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A199
    have l203 := L7 (0) (s 7 + q) (by clear * - hs202; omega) (by clear * - hs202; omega)
    have l204 := L7 (0) (s 7 + q - 1) (by clear * - hs202; omega) (by clear * - hs202; omega)
    have A205 := loc2t (s 0 + q)
    have w206 := Wc (s 0) (s 0 + q) (by ring)
    have w207 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m6 m8 hlast j1 j2 j3 p1 p2 p3 p4 g1 g2 g3 w194 w195 hs196 l197 l198 hs202 w206 A205; rcases A205 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l208 := L8 (0) (s 4 + q) (by clear * - hs196; omega) (by clear * - m8 hlast hs196; omega)
    have l209 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs196; omega) (by clear * - hs196; omega)
    have A210 := loc2t (s 8 + q)
    have w211 := Wc (s 8) (s 8 + q) (by ring)
    have w212 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 p1 p2 p3 p4 p8 p0 g0 g1 g2 g3 w195 hs196 l209 w211 w212 A210; rcases A210 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l213 := L2 (1) (s 4 + q) (by clear * - hs196; omega) (by clear * - hs196; omega)
    have l214 := L2 (1) (s 4 + q - 1) (by clear * - hs196; omega) (by clear * - hs196; omega)
    have A215 := loc2t (s 0 + q)
    have w216 := Wc (s 0) (s 0 + q) (by ring)
    have w217 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p4 g1 g2 w195 hs196 l214 w216 A215; rcases A215 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub218 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A219 := loc2t (s 4 + q)
  have w220 := Wc (s 4) (s 4 + q) (by ring)
  have w221 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs222 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 7 + 0 * K) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j8 p1 p2 p3 p4 p5 p6 p8 p0 g0 g1 g2 g3 g4 g5 g6 g8 w220 w221 A219; rcases A219 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A219
  rcases hs222 with hs222 | hs222 | hs222
  ·
    have l223 := L5 (0) (s 4 + q) (by clear * - hs222; omega) (by clear * - hs222; omega)
    have l224 := L5 (0) (s 4 + q - 1) (by clear * - hs222; omega) (by clear * - hs222; omega)
    have A225 := loc2t (s 7 + q)
    have w226 := Wc (s 7) (s 7 + q) (by ring)
    have w227 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m6 m7 m8 hlast j0 j1 j2 j3 j6 j8 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g2 g3 g6 g8 w220 w221 hs222 l223 l224 w226 w227 A225; rcases A225 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l228 := L7 (0) (s 4 + q) (by clear * - hs222; omega) (by clear * - m7 hs222; omega)
    have l229 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs222; omega) (by clear * - hs222; omega)
    have A230 := loc2t (s 0 + q)
    have w231 := Wc (s 0) (s 0 + q) (by ring)
    have w232 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs233 : s 0 + q = (s 5 + 0 * K) := by clear * - hA m0 m1 m2 m3 m4 m7 m8 hlast j0 j1 j2 j3 j5 j6 j8 k5 k6 p1 p2 p3 p4 p5 p6 p8 p0 g1 g2 g3 g8 w220 w221 hs222 l228 l229 w231 w232 A230; rcases A230 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A230
    have l234 := L5 (0) (s 0 + q) (by clear * - hs233; omega) (by clear * - m5 hs233; omega)
    have l235 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs233; omega) (by clear * - hs233; omega)
    have A236 := loc2t (s 1 + q)
    have w237 := Wc (s 1) (s 1 + q) (by ring)
    have w238 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m7 m8 hlast j0 j1 j2 j3 j5 j8 k5 p1 p2 p3 p4 p5 p8 p0 g1 g2 g3 g8 w220 w221 hs222 l228 l229 hs233 w237 A236; rcases A236 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l239 := L2 (1) (s 4 + q) (by clear * - hs222; omega) (by clear * - hs222; omega)
    have l240 := L2 (1) (s 4 + q - 1) (by clear * - hs222; omega) (by clear * - hs222; omega)
    have A241 := loc2t (s 0 + q)
    have w242 := Wc (s 0) (s 0 + q) (by ring)
    have w243 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 m8 hlast j1 j2 j3 p1 p2 p3 g1 g2 g3 hs222 w242 A241; rcases A241 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub244 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A245 := loc2t (s 8 + q)
  have w246 := Wc (s 8) (s 8 + q) (by ring)
  have w247 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs248 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 4 + 1 * K) ∨ ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) ∨ ((s 5 + 1 * K) < s 8 + q ∧ s 8 + q < (s 6 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j7 j8 p1 p2 p3 p5 p7 p8 p0 g0 g1 g2 g3 g5 g7 g8 w246 w247 A245; rcases A245 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A245
  rcases hs248 with hs248 | hs248 | hs248 | hs248
  ·
    have l249 := L0 (1) (s 8 + q) (by clear * - hs248; omega) (by clear * - hs248; omega)
    have l250 := L0 (1) (s 8 + q - 1) (by clear * - hs248; omega) (by clear * - hs248; omega)
    have A251 := loc2t (s 6 + q)
    have w252 := Wc (s 6) (s 6 + q) (by ring)
    have w253 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs254 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j7 j8 p7 p8 g7 g8 w246 hs248 l249 w252 A251; rcases A251 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A251
    have l255 := L6 (0) (s 6 + q) (by clear * - hs254; omega) (by clear * - hs254; omega)
    have l256 := L6 (0) (s 6 + q - 1) (by clear * - hs254; omega) (by clear * - hs254; omega)
    have A257 := loc2t (s 1 + q)
    have w258 := Wc (s 1) (s 1 + q) (by ring)
    have w259 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m4 m5 m7 m8 hlast j7 j8 p1 p7 p8 g7 g8 w246 hs248 l249 hs254 w259 A257; rcases A257 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l260 := L4 (1) (s 8 + q) (by clear * - hs248; omega) (by clear * - m4 hs248; omega)
    have l261 := L3 (1) (s 8 + q - 1) (by clear * - m3 hs248; omega) (by clear * - hs248; omega)
    have A262 := loc2t (s 0 + q)
    have w263 := Wc (s 0) (s 0 + q) (by ring)
    have w264 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs265 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m8 hlast j0 j1 j2 j3 j5 j6 j7 k5 k6 p1 p2 p3 p5 p6 p7 p8 g1 g2 g3 g7 w247 hs248 l261 w263 w264 A262; rcases A262 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A262
    have l266 := L5 (0) (s 0 + q) (by clear * - hs265; omega) (by clear * - m5 hs265; omega)
    have l267 := L4 (0) (s 0 + q - 1) (by clear * - m8 hlast hs248; omega) (by clear * - hs265; omega)
    have A268 := loc2t (s 1 + q)
    have w269 := Wc (s 1) (s 1 + q) (by ring)
    have w270 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs271 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m8 hlast j0 j1 j2 j3 j6 j7 k6 p1 p2 p3 p6 p7 p8 p0 g1 g2 g3 g7 w246 w247 hs248 l260 l261 w263 l266 w269 w270 A268; rcases A268 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A268
    have l272 := L5 (0) (s 1 + q) (by clear * - hs271; omega) (by clear * - hs271; omega)
    have l273 := L5 (0) (s 1 + q - 1) (by clear * - hs271; omega) (by clear * - hs271; omega)
    have A274 := loc2t (s 2 + q)
    have w275 := Wc (s 2) (s 2 + q) (by ring)
    have w276 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m8 hlast j1 j2 j3 j7 p1 p2 p3 p7 p8 g1 g2 g3 g7 w247 hs248 l261 w263 l266 hs271 w275 w276 A274; rcases A274 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l277 := L4 (1) (s 8 + q) (by clear * - hs248; omega) (by clear * - hs248; omega)
    have l278 := L4 (1) (s 8 + q - 1) (by clear * - hs248; omega) (by clear * - hs248; omega)
    have A279 := loc2t (s 3 + q)
    have w280 := Wc (s 3) (s 3 + q) (by ring)
    have w281 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs282 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m5 m8 hlast j0 j1 j2 j3 j5 k5 p1 p2 p3 p5 p8 p0 g0 g1 g2 g3 w246 w247 hs248 l277 l278 w280 w281 A279; rcases A279 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A279
    have l283 := L6 (0) (s 3 + q) (by clear * - hs282; omega) (by clear * - hs282; omega)
    have l284 := L6 (0) (s 3 + q - 1) (by clear * - hs282; omega) (by clear * - hs282; omega)
    have A285 := loc2t (s 0 + q)
    have w286 := Wc (s 0) (s 0 + q) (by ring)
    have w287 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs288 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m8 hlast j0 j1 j2 j3 j5 j6 k5 k6 p1 p2 p3 p5 p6 g1 g2 g3 hs248 w280 hs282 l283 w286 w287 A285; rcases A285 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A285
    have l289 := L5 (0) (s 0 + q) (by clear * - hs288; omega) (by clear * - m5 hs288; omega)
    have l290 := L4 (0) (s 0 + q - 1) (by clear * - m8 hlast hs248; omega) (by clear * - hs288; omega)
    have A291 := loc2t (s 1 + q)
    have w292 := Wc (s 1) (s 1 + q) (by ring)
    have w293 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs294 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 j2 j3 p2 p3 g2 g3 hs248 w280 hs282 l283 hs288 w292 A291; rcases A291 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A291
    have l295 := L5 (0) (s 1 + q) (by clear * - hs294; omega) (by clear * - hs294; omega)
    have l296 := L5 (0) (s 1 + q - 1) (by clear * - hs294; omega) (by clear * - hs294; omega)
    have A297 := loc2t (s 2 + q)
    have w298 := Wc (s 2) (s 2 + q) (by ring)
    have w299 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs300 : s 2 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m8 hlast j1 j2 j3 p1 p2 p3 g1 g2 g3 hs248 w280 hs282 l283 w286 l289 hs294 w298 w299 A297; rcases A297 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A297
    have l301 := L6 (0) (s 2 + q) (by clear * - hs300; omega) (by clear * - m2 hs282; omega)
    have l302 := L5 (0) (s 2 + q - 1) (by clear * - m1 hs294; omega) (by clear * - hs300; omega)
    have A303 := loc2t (s 4 + q)
    have w304 := Wc (s 4) (s 4 + q) (by ring)
    have w305 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs306 : s 4 + q = (s 7 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m8 hlast j0 j1 j2 j3 j6 k6 p1 p2 p3 p4 p6 p0 g1 g2 g3 w246 hs248 l277 w280 hs282 l283 w286 l289 w304 w305 A303; rcases A303 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A303
    have l307 := L7 (0) (s 4 + q) (by clear * - hs306; omega) (by clear * - hq1 hs248; omega)
    have l308 := L6 (0) (s 4 + q - 1) (by clear * - m3 hs282; omega) (by clear * - hs306; omega)
    have A309 := loc2t (s 5 + q)
    have w310 := Wc (s 5) (s 5 + q) (by ring)
    have w311 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 j0 j1 j2 j3 j6 k6 p1 p2 p3 p5 p6 p0 g1 g2 g3 hs248 w280 l283 w287 hs288 l290 hs306 w310 w311 A309; rcases A309 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l312 := L5 (1) (s 8 + q) (by clear * - hs248; omega) (by clear * - hs248; omega)
    have l313 := L5 (1) (s 8 + q - 1) (by clear * - hs248; omega) (by clear * - hs248; omega)
    have A314 := loc2t (s 0 + q)
    have w315 := Wc (s 0) (s 0 + q) (by ring)
    have w316 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs317 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m8 hlast j0 j6 j7 j8 k6 p6 p7 p8 p0 g7 g8 hs248 w315 w316 A314; rcases A314 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A314
    have l318 := L6 (0) (s 0 + q) (by clear * - hs317; omega) (by clear * - m6 hs317; omega)
    have l319 := L5 (0) (s 0 + q - 1) (by clear * - m8 hlast hs248; omega) (by clear * - hs317; omega)
    have A320 := loc2t (s 1 + q)
    have w321 := Wc (s 1) (s 1 + q) (by ring)
    have w322 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs323 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m6 m8 hlast j1 j7 j8 p1 p7 p8 p0 g1 g7 g8 hs248 w315 w316 l318 l319 w321 w322 A320; rcases A320 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A320
    have l324 := L6 (0) (s 1 + q) (by clear * - hs323; omega) (by clear * - hs323; omega)
    have l325 := L6 (0) (s 1 + q - 1) (by clear * - hs323; omega) (by clear * - hs323; omega)
    have A326 := loc2t (s 2 + q)
    have w327 := Wc (s 2) (s 2 + q) (by ring)
    have w328 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m8 hlast j1 j2 j7 p1 p2 p7 g1 g2 g7 hs248 w315 l318 hs323 w327 A326; rcases A326 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
