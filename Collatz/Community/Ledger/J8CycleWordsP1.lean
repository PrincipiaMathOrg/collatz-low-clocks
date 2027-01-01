import Collatz.Community.Ledger.J8CycleWordsBase

/-!
# `J = 8` cycle words: generated case analysis, part 1

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
--------, -------+, ------+-, ------++, -----+--, -----+-+, -----++-, -----+++, ----+---, ----+--+, ----+-+-, ----+-++, ----++--, ----++-+, ----+++-, ----++++, ---+----, ---+---+ of the labels `(v 0, …, v 7)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J8CycleWords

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
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  exfalso; (clear * - j0 j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 g7; omega)
theorem sub2 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A3 := loc2t (s 7 + q)
  have w4 := Wc (s 7) (s 7 + q) (by ring)
  have w5 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 w4 w5 A3; rcases A3 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub6 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A7 := loc2t (s 6 + q)
  have w8 := Wc (s 6) (s 6 + q) (by ring)
  have w9 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g7 w8 w9 A7; rcases A7 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub10 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A11 := loc2t (s 6 + q)
  have w12 := Wc (s 6) (s 6 + q) (by ring)
  have w13 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs14 : ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p0 g0 g1 g2 g3 g4 g5 g6 w12 w13 A11; rcases A11 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11
  have l15 := L4 (1) (s 6 + q) (by clear * - hs14; omega) (by clear * - hs14; omega)
  have l16 := L4 (1) (s 6 + q - 1) (by clear * - hs14; omega) (by clear * - hs14; omega)
  have A17 := loc2t (s 0 + q)
  have w18 := Wc (s 0) (s 0 + q) (by ring)
  have w19 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m3 m6 m7 hlast j0 j1 j2 j3 j4 j5 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 g5 hs14 w19 A17; rcases A17 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub20 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A21 := loc2t (s 5 + q)
  have w22 := Wc (s 5) (s 5 + q) (by ring)
  have w23 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g6 g7 w22 w23 A21; rcases A21 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub24 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A25 := loc2t (s 5 + q)
  have w26 := Wc (s 5) (s 5 + q) (by ring)
  have w27 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs28 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j6 k6 p1 p2 p3 p4 p5 p6 p0 g0 g1 g2 g3 g4 g5 w26 w27 A25; rcases A25 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A25
  rcases hs28 with hs28 | hs28
  ·
    have l29 := L6 (0) (s 5 + q) (by clear * - hs28; omega) (by clear * - hs28; omega)
    have l30 := L6 (0) (s 5 + q - 1) (by clear * - hs28; omega) (by clear * - hs28; omega)
    have A31 := loc2t (s 7 + q)
    have w32 := Wc (s 7) (s 7 + q) (by ring)
    have w33 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m4 m7 hlast j0 j1 j2 j3 j4 p1 p2 p3 p4 p5 p7 p0 g0 g1 g2 g3 g4 w26 w27 hs28 l29 l30 w32 w33 A31; rcases A31 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l34 := L3 (1) (s 5 + q) (by clear * - hs28; omega) (by clear * - hs28; omega)
    have l35 := L3 (1) (s 5 + q - 1) (by clear * - hs28; omega) (by clear * - hs28; omega)
    have A36 := loc2t (s 0 + q)
    have w37 := Wc (s 0) (s 0 + q) (by ring)
    have w38 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m5 m6 m7 hlast j1 j2 j3 p1 p2 p3 p5 g1 g2 g3 w27 hs28 l35 w37 A36; rcases A36 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub39 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A40 := loc2t (s 5 + q)
  have w41 := Wc (s 5) (s 5 + q) (by ring)
  have w42 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs43 : ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p0 g0 g1 g2 g3 g4 g5 g6 w41 w42 A40; rcases A40 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A40
  have l44 := L3 (1) (s 5 + q) (by clear * - hs43; omega) (by clear * - hs43; omega)
  have l45 := L3 (1) (s 5 + q - 1) (by clear * - hs43; omega) (by clear * - hs43; omega)
  have A46 := loc2t (s 0 + q)
  have w47 := Wc (s 0) (s 0 + q) (by ring)
  have w48 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m5 m6 m7 hlast j1 j2 j3 p1 p2 p3 p5 g1 g2 g3 w42 hs43 l45 w47 A46; rcases A46 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub49 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A50 := loc2t (s 5 + q)
  have w51 := Wc (s 5) (s 5 + q) (by ring)
  have w52 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs53 : ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p0 g0 g1 g2 g3 g4 g5 g6 w51 w52 A50; rcases A50 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A50
  have l54 := L3 (1) (s 5 + q) (by clear * - hs53; omega) (by clear * - hs53; omega)
  have l55 := L3 (1) (s 5 + q - 1) (by clear * - hs53; omega) (by clear * - hs53; omega)
  have A56 := loc2t (s 0 + q)
  have w57 := Wc (s 0) (s 0 + q) (by ring)
  have w58 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m5 m6 m7 hlast j1 j2 j3 p1 p2 p3 p5 g1 g2 g3 w52 hs53 l55 w57 A56; rcases A56 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub59 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A60 := loc2t (s 4 + q)
  have w61 := Wc (s 4) (s 4 + q) (by ring)
  have w62 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g5 g6 g7 w61 w62 A60; rcases A60 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub63 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A64 := loc2t (s 4 + q)
  have w65 := Wc (s 4) (s 4 + q) (by ring)
  have w66 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs67 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 7 + 0 * K) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p0 g0 g1 g2 g3 g4 g5 g6 w65 w66 A64; rcases A64 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A64
  rcases hs67 with hs67 | hs67 | hs67
  ·
    have l68 := L5 (0) (s 4 + q) (by clear * - hs67; omega) (by clear * - hs67; omega)
    have l69 := L5 (0) (s 4 + q - 1) (by clear * - hs67; omega) (by clear * - hs67; omega)
    have A70 := loc2t (s 7 + q)
    have w71 := Wc (s 7) (s 7 + q) (by ring)
    have w72 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m6 m7 hlast j0 j1 j2 j3 j6 p1 p2 p3 p4 p6 p7 p0 g0 g1 g2 g3 g6 w65 w66 hs67 l68 l69 w71 w72 A70; rcases A70 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l73 := L7 (0) (s 4 + q) (by clear * - hs67; omega) (by clear * - m7 hlast hs67; omega)
    have l74 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs67; omega) (by clear * - hs67; omega)
    have A75 := loc2t (s 0 + q)
    have w76 := Wc (s 0) (s 0 + q) (by ring)
    have w77 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs78 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 j0 j1 j2 j3 j5 j6 k5 k6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g3 w65 w66 l73 l74 w76 w77 A75; rcases A75 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A75
    have l79 := L5 (0) (s 0 + q) (by clear * - hs78; omega) (by clear * - m5 hs78; omega)
    have l80 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs78; omega) (by clear * - hs78; omega)
    have A81 := loc2t (s 1 + q)
    have w82 := Wc (s 1) (s 1 + q) (by ring)
    have w83 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs84 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j2 j3 p2 p3 p4 g2 g3 w66 hs67 l74 hs78 w82 A81; rcases A81 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A81
    have l85 := L5 (0) (s 1 + q) (by clear * - hs84; omega) (by clear * - hs84; omega)
    have l86 := L5 (0) (s 1 + q - 1) (by clear * - hs84; omega) (by clear * - hs84; omega)
    have A87 := loc2t (s 2 + q)
    have w88 := Wc (s 2) (s 2 + q) (by ring)
    have w89 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs90 : s 2 + q = (s 6 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 j0 j1 j2 j3 j5 k5 p1 p2 p3 p4 p5 p0 g1 g2 g3 w65 w66 hs67 l73 l74 hs78 hs84 w88 w89 A87; rcases A87 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A87
    have l91 := L6 (0) (s 2 + q) (by clear * - hs90; omega) (by clear * - m2 m3 hs67; omega)
    have l92 := L5 (0) (s 2 + q - 1) (by clear * - m1 hs84; omega) (by clear * - hs90; omega)
    have A93 := loc2t (s 3 + q)
    have w94 := Wc (s 3) (s 3 + q) (by ring)
    have w95 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs96 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m2 m3 hs67 hs90; omega
    clear A93
    have l97 := L6 (0) (s 3 + q) (by clear * - hs96; omega) (by clear * - hs96; omega)
    have l98 := L6 (0) (s 3 + q - 1) (by clear * - hs96; omega) (by clear * - hs96; omega)
    have A99 := loc2t (s 5 + q)
    have w100 := Wc (s 5) (s 5 + q) (by ring)
    have w101 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 j0 j1 j2 j3 j6 k6 p1 p2 p3 p4 p6 p0 g1 g2 g3 w66 l74 w76 hs78 l79 hs84 hs96 w100 A99; rcases A99 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l102 := L2 (1) (s 4 + q) (by clear * - hs67; omega) (by clear * - hs67; omega)
    have l103 := L2 (1) (s 4 + q - 1) (by clear * - hs67; omega) (by clear * - hs67; omega)
    have A104 := loc2t (s 0 + q)
    have w105 := Wc (s 0) (s 0 + q) (by ring)
    have w106 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 hlast j1 j2 p1 p2 p4 g1 g2 w66 hs67 l103 w105 A104; rcases A104 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub107 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A108 := loc2t (s 4 + q)
  have w109 := Wc (s 4) (s 4 + q) (by ring)
  have w110 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs111 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j7 k5 p1 p2 p3 p4 p5 p7 p0 g0 g1 g2 g3 g4 g7 w109 w110 A108; rcases A108 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A108
  rcases hs111 with hs111 | hs111
  ·
    have l112 := L5 (0) (s 4 + q) (by clear * - hs111; omega) (by clear * - hs111; omega)
    have l113 := L5 (0) (s 4 + q - 1) (by clear * - hs111; omega) (by clear * - hs111; omega)
    have A114 := loc2t (s 6 + q)
    have w115 := Wc (s 6) (s 6 + q) (by ring)
    have w116 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m6 m7 hlast j0 j1 j2 j3 j5 j7 k5 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g7 w110 hs111 l113 w115 w116 A114; rcases A114 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l117 := L2 (1) (s 4 + q) (by clear * - hs111; omega) (by clear * - hs111; omega)
    have l118 := L2 (1) (s 4 + q - 1) (by clear * - hs111; omega) (by clear * - hs111; omega)
    have A119 := loc2t (s 0 + q)
    have w120 := Wc (s 0) (s 0 + q) (by ring)
    have w121 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 hlast j1 j2 j3 p1 p2 p3 g1 g2 g3 hs111 w120 A119; rcases A119 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub122 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A123 := loc2t (s 7 + q)
  have w124 := Wc (s 7) (s 7 + q) (by ring)
  have w125 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs126 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ ((s 4 + 1 * K) < s 7 + q ∧ s 7 + q < (s 5 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j5 j6 j7 k5 p1 p2 p3 p5 p6 p7 p0 g0 g1 g2 g3 g6 g7 w124 w125 A123; rcases A123 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A123
  rcases hs126 with hs126 | hs126
  ·
    have l127 := L0 (1) (s 7 + q) (by clear * - hs126; omega) (by clear * - hs126; omega)
    have l128 := L0 (1) (s 7 + q - 1) (by clear * - hs126; omega) (by clear * - hs126; omega)
    have A129 := loc2t (s 4 + q)
    have w130 := Wc (s 4) (s 4 + q) (by ring)
    have w131 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs132 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 p7 p0 g1 g2 g3 g4 w124 w125 hs126 l127 l128 w130 w131 A129; rcases A129 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A129
    have l133 := L5 (0) (s 4 + q) (by clear * - hs132; omega) (by clear * - hs132; omega)
    have l134 := L5 (0) (s 4 + q - 1) (by clear * - hs132; omega) (by clear * - hs132; omega)
    have A135 := loc2t (s 1 + q)
    have w136 := Wc (s 1) (s 1 + q) (by ring)
    have w137 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m6 m7 hlast j1 j2 j3 p2 p3 p4 g1 g2 g3 hs126 w130 w131 hs132 l133 l134 w137 A135; rcases A135 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l138 := L4 (1) (s 7 + q) (by clear * - hs126; omega) (by clear * - hs126; omega)
    have l139 := L4 (1) (s 7 + q - 1) (by clear * - hs126; omega) (by clear * - hs126; omega)
    have A140 := loc2t (s 0 + q)
    have w141 := Wc (s 0) (s 0 + q) (by ring)
    have w142 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs143 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m7 hlast j0 j5 j6 j7 k5 p5 p6 p7 p0 g6 g7 hs126 w141 w142 A140; rcases A140 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A140
    have l144 := L5 (0) (s 0 + q) (by clear * - hs143; omega) (by clear * - m5 hs143; omega)
    have l145 := L4 (0) (s 0 + q - 1) (by clear * - m7 hlast hs126; omega) (by clear * - hs143; omega)
    have A146 := loc2t (s 1 + q)
    have w147 := Wc (s 1) (s 1 + q) (by ring)
    have w148 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs149 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m5 j1 j6 p1 p6 g1 g6 hs126 w141 hs143 l144 w147 A146; rcases A146 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A146
    have l150 := L5 (0) (s 1 + q) (by clear * - hs149; omega) (by clear * - hs149; omega)
    have l151 := L5 (0) (s 1 + q - 1) (by clear * - hs149; omega) (by clear * - hs149; omega)
    have A152 := loc2t (s 2 + q)
    have w153 := Wc (s 2) (s 2 + q) (by ring)
    have w154 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m7 hlast j1 j2 j6 j7 p1 p2 p6 p7 g1 g2 g6 g7 w124 hs126 l138 w141 l144 w153 A152; rcases A152 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub155 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A156 := loc2t (s 4 + q)
  have w157 := Wc (s 4) (s 4 + q) (by ring)
  have w158 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs159 : ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j6 j7 p1 p2 p3 p4 p6 p7 p0 g0 g1 g2 g3 g4 g6 g7 w157 w158 A156; rcases A156 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A156
  have l160 := L2 (1) (s 4 + q) (by clear * - hs159; omega) (by clear * - hs159; omega)
  have l161 := L2 (1) (s 4 + q - 1) (by clear * - hs159; omega) (by clear * - hs159; omega)
  have A162 := loc2t (s 0 + q)
  have w163 := Wc (s 0) (s 0 + q) (by ring)
  have w164 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 hlast j0 j1 j2 j3 p1 p2 p3 g0 g1 g2 g3 hs159 w164 A162; rcases A162 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub165 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A166 := loc2t (s 4 + q)
  have w167 := Wc (s 4) (s 4 + q) (by ring)
  have w168 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs169 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j6 j7 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g4 g5 g7 w167 w168 A166; rcases A166 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A166
  rcases hs169 with hs169 | hs169
  ·
    have l170 := L6 (0) (s 4 + q) (by clear * - hs169; omega) (by clear * - hs169; omega)
    have l171 := L6 (0) (s 4 + q - 1) (by clear * - hs169; omega) (by clear * - hs169; omega)
    have A172 := loc2t (s 0 + q)
    have w173 := Wc (s 0) (s 0 + q) (by ring)
    have w174 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m7 hlast j0 j1 j2 j3 j4 j5 j6 k6 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 w168 hs169 l171 w174 A172; rcases A172 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l175 := L2 (1) (s 4 + q) (by clear * - hs169; omega) (by clear * - hs169; omega)
    have l176 := L2 (1) (s 4 + q - 1) (by clear * - hs169; omega) (by clear * - hs169; omega)
    have A177 := loc2t (s 0 + q)
    have w178 := Wc (s 0) (s 0 + q) (by ring)
    have w179 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 hlast j1 j2 j3 p1 p2 p3 g1 g2 g3 hs169 w178 A177; rcases A177 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub180 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A181 := loc2t (s 4 + q)
  have w182 := Wc (s 4) (s 4 + q) (by ring)
  have w183 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs184 : ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 p0 g0 g1 g2 g3 g4 g5 g7 w182 w183 A181; rcases A181 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A181
  have l185 := L2 (1) (s 4 + q) (by clear * - hs184; omega) (by clear * - hs184; omega)
  have l186 := L2 (1) (s 4 + q - 1) (by clear * - hs184; omega) (by clear * - hs184; omega)
  have A187 := loc2t (s 0 + q)
  have w188 := Wc (s 0) (s 0 + q) (by ring)
  have w189 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 hlast j1 j2 p1 p2 p4 g1 g2 w183 hs184 l186 w188 A187; rcases A187 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub190 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A191 := loc2t (s 0 + q)
  have w192 := Wc (s 0) (s 0 + q) (by ring)
  have w193 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 j0 j1 j2 j3 j4 j5 j6 j7 k1 k2 k3 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g5 g6 g7 w192 w193 A191; rcases A191 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub194 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A195 := loc2t (s 3 + q)
  have w196 := Wc (s 3) (s 3 + q) (by ring)
  have w197 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g4 g5 g6 g7 w196 w197 A195; rcases A195 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub198 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A199 := loc2t (s 3 + q)
  have w200 := Wc (s 3) (s 3 + q) (by ring)
  have w201 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs202 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p0 g0 g1 g2 g3 g4 g5 g6 w200 w201 A199; rcases A199 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A199
  rcases hs202 with hs202 | hs202 | hs202
  ·
    have l203 := L4 (0) (s 3 + q) (by clear * - hs202; omega) (by clear * - hs202; omega)
    have l204 := L4 (0) (s 3 + q - 1) (by clear * - hs202; omega) (by clear * - hs202; omega)
    have A205 := loc2t (s 6 + q)
    have w206 := Wc (s 6) (s 6 + q) (by ring)
    have w207 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs208 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m5 m6 m7 hlast j0 j1 j2 j3 j5 j6 p1 p2 p3 p5 p6 p0 g0 g1 g2 g3 g5 g6 w201 hs202 l204 w206 A205; rcases A205 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A205
    have l209 := L6 (0) (s 6 + q) (by clear * - hs208; omega) (by clear * - hs208; omega)
    have l210 := L6 (0) (s 6 + q - 1) (by clear * - hs208; omega) (by clear * - hs208; omega)
    have A211 := loc2t (s 0 + q)
    have w212 := Wc (s 0) (s 0 + q) (by ring)
    have w213 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m7 hlast j0 j1 j2 p1 p2 p3 g0 g1 g2 w200 w201 hs202 l203 l204 hs208 w213 A211; rcases A211 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l214 := L7 (0) (s 3 + q) (by clear * - hs202; omega) (by clear * - m7 hlast hs202; omega)
    have l215 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs202; omega) (by clear * - hs202; omega)
    have A216 := loc2t (s 7 + q)
    have w217 := Wc (s 7) (s 7 + q) (by ring)
    have w218 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 hq2 m0 m1 m2 m7 hlast j1 j2 j4 j5 j6 p1 p2 p4 p5 p6 p7 g1 g2 g4 g5 g6 w200 hs202 l214 w217 w218 A216; rcases A216 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l219 := L1 (1) (s 3 + q) (by clear * - hs202; omega) (by clear * - hs202; omega)
    have l220 := L1 (1) (s 3 + q - 1) (by clear * - hs202; omega) (by clear * - hs202; omega)
    have A221 := loc2t (s 0 + q)
    have w222 := Wc (s 0) (s 0 + q) (by ring)
    have w223 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs202 w223 A221; rcases A221 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J8CycleWords
