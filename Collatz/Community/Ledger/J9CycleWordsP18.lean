import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 18

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-++++++, -++------, -++-----+, -++----+-, -++----++, -++---+--, -++---+-+, -++---++-, -++---+++, -++--+--- of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub11353 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11354 := loc2t (s 0 + q)
  have w11355 := Wc (s 0) (s 0 + q) (by ring)
  have w11356 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs11357 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 hA m0 m1 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g6 g7 g8 w11355 w11356 A11354; rcases A11354 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11354
  have l11358 := L2 (0) (s 0 + q) (by clear * - hs11357; omega) (by clear * - m2 hs11357; omega)
  have l11359 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs11357; omega) (by clear * - hs11357; omega)
  have A11360 := loc2t (s 1 + q)
  have w11361 := Wc (s 1) (s 1 + q) (by ring)
  have w11362 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 j5 j6 j7 j8 p1 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g6 g7 g8 w11355 w11356 hs11357 l11358 l11359 w11361 w11362 A11360; rcases A11360 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11363 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11364 := loc2t (s 1 + q)
  have w11365 := Wc (s 1) (s 1 + q) (by ring)
  have w11366 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs11367 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 j6 j7 j8 p1 p3 p4 p5 p6 p7 p8 p0 g0 g1 g3 g4 g5 g6 g7 g8 w11365 w11366 A11364; rcases A11364 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11364
  have l11368 := L8 (0) (s 1 + q) (by clear * - hs11367; omega) (by clear * - hs11367; omega)
  have l11369 := L8 (0) (s 1 + q - 1) (by clear * - hs11367; omega) (by clear * - hs11367; omega)
  have A11370 := loc2t (s 2 + q)
  have w11371 := Wc (s 2) (s 2 + q) (by ring)
  have w11372 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 j3 j4 j5 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g3 g4 g5 g6 g7 g8 hs11367 w11371 A11370; rcases A11370 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11373 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11374 := loc2t (s 2 + q)
  have w11375 := Wc (s 2) (s 2 + q) (by ring)
  have w11376 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs11377 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g3 g4 g5 g6 g7 w11375 w11376 A11374; rcases A11374 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11374
  rcases hs11377 with hs11377 | hs11377 | hs11377
  ·
    have l11378 := L3 (0) (s 2 + q) (by clear * - hs11377; omega) (by clear * - hs11377; omega)
    have l11379 := L3 (0) (s 2 + q - 1) (by clear * - hs11377; omega) (by clear * - hs11377; omega)
    have A11380 := loc2t (s 0 + q)
    have w11381 := Wc (s 0) (s 0 + q) (by ring)
    have w11382 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11383 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) := by clear * - m0 m1 m2 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 g1 g2 w11375 hs11377 l11378 w11381 A11380; rcases A11380 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11380
    have l11384 := L0 (0) (s 0 + q) (by clear * - hs11383; omega) (by clear * - hs11383; omega)
    have l11385 := L0 (0) (s 0 + q - 1) (by clear * - hs11383; omega) (by clear * - hs11383; omega)
    have A11386 := loc2t (s 1 + q)
    have w11387 := Wc (s 1) (s 1 + q) (by ring)
    have w11388 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m4 m5 m6 m7 m8 hlast j1 j2 p2 g1 g2 w11375 hs11377 l11378 hs11383 w11388 A11386; rcases A11386 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11389 := L8 (0) (s 2 + q) (by clear * - hs11377; omega) (by clear * - m8 hlast hs11377; omega)
    have l11390 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs11377; omega) (by clear * - hs11377; omega)
    have A11391 := loc2t (s 0 + q)
    have w11392 := Wc (s 0) (s 0 + q) (by ring)
    have w11393 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m8 hlast j1 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g6 g7 w11375 w11376 hs11377 l11389 l11390 w11392 w11393 A11391; rcases A11391 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11394 := L8 (0) (s 2 + q) (by clear * - hs11377; omega) (by clear * - hs11377; omega)
    have l11395 := L8 (0) (s 2 + q - 1) (by clear * - hs11377; omega) (by clear * - hs11377; omega)
    have A11396 := loc2t (s 5 + q)
    have w11397 := Wc (s 5) (s 5 + q) (by ring)
    have w11398 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11399 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w11375 w11376 hs11377 l11394 l11395 w11397 w11398 A11396; rcases A11396 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11396
    have l11400 := L0 (1) (s 5 + q) (by clear * - hs11399; omega) (by clear * - hs11399; omega)
    have l11401 := L0 (1) (s 5 + q - 1) (by clear * - hs11399; omega) (by clear * - hs11399; omega)
    have A11402 := loc2t (s 0 + q)
    have w11403 := Wc (s 0) (s 0 + q) (by ring)
    have w11404 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11405 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m2 m3 m5 m6 m7 j1 j2 j4 j5 p1 p2 p4 p5 p0 g1 g2 g4 g5 w11375 hs11377 l11394 w11397 hs11399 l11400 w11403 w11404 A11402; rcases A11402 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11402
    have l11406 := L4 (0) (s 0 + q) (by clear * - hs11405; omega) (by clear * - hq1 hs11399; omega)
    have l11407 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs11405; omega) (by clear * - hs11405; omega)
    have A11408 := loc2t (s 1 + q)
    have w11409 := Wc (s 1) (s 1 + q) (by ring)
    have w11410 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11411 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m1 m2 m5 m6 m7 j1 j2 j5 j6 j7 p1 p2 p6 p7 g1 g2 g5 g6 g7 w11375 hs11377 l11394 w11398 hs11399 l11401 hs11405 w11409 w11410 A11408; rcases A11408 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11408
    have l11412 := L4 (0) (s 1 + q) (by clear * - hs11411; omega) (by clear * - hs11411; omega)
    have l11413 := L4 (0) (s 1 + q - 1) (by clear * - hs11411; omega) (by clear * - hs11411; omega)
    have A11414 := loc2t (s 3 + q)
    have w11415 := Wc (s 3) (s 3 + q) (by ring)
    have w11416 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11417 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - m2 m3 hs11377 hs11399 hs11405 hs11411; omega
    clear A11414
    have l11418 := L8 (0) (s 3 + q) (by clear * - hs11417; omega) (by clear * - hs11417; omega)
    have l11419 := L8 (0) (s 3 + q - 1) (by clear * - hs11417; omega) (by clear * - hs11417; omega)
    have A11420 := loc2t (s 4 + q)
    have w11421 := Wc (s 4) (s 4 + q) (by ring)
    have w11422 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - m2 m3 m5 m6 m7 j1 j2 p1 p2 p5 g1 g2 w11375 hs11377 l11394 w11398 hs11399 l11401 hs11405 hs11411 w11421 A11420; rcases A11420 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11423 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11424 := loc2t (s 2 + q)
  have w11425 := Wc (s 2) (s 2 + q) (by ring)
  have w11426 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs11427 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j3 j4 j5 j6 j8 p1 p2 p3 p4 p5 p6 p8 g1 g2 g3 g4 g5 g6 g8 w11425 w11426 A11424; rcases A11424 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11424
  rcases hs11427 with hs11427 | hs11427 | hs11427 | hs11427
  ·
    have l11428 := L3 (0) (s 2 + q) (by clear * - hs11427; omega) (by clear * - hs11427; omega)
    have l11429 := L3 (0) (s 2 + q - 1) (by clear * - hs11427; omega) (by clear * - hs11427; omega)
    have A11430 := loc2t (s 0 + q)
    have w11431 := Wc (s 0) (s 0 + q) (by ring)
    have w11432 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11433 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) := by clear * - m0 m1 m2 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 g1 g2 w11425 hs11427 l11428 w11431 A11430; rcases A11430 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11430
    have l11434 := L0 (0) (s 0 + q) (by clear * - hs11433; omega) (by clear * - hs11433; omega)
    have l11435 := L0 (0) (s 0 + q - 1) (by clear * - hs11433; omega) (by clear * - hs11433; omega)
    have A11436 := loc2t (s 1 + q)
    have w11437 := Wc (s 1) (s 1 + q) (by ring)
    have w11438 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m4 m5 m6 m7 m8 hlast j1 j2 p2 g1 g2 w11425 hs11427 l11428 hs11433 w11438 A11436; rcases A11436 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11439 := L7 (0) (s 2 + q) (by clear * - hs11427; omega) (by clear * - m7 hs11427; omega)
    have l11440 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs11427; omega) (by clear * - hs11427; omega)
    have A11441 := loc2t (s 0 + q)
    have w11442 := Wc (s 0) (s 0 + q) (by ring)
    have w11443 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11444 : s 0 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 j6 j8 k8 p1 p2 p3 p4 p5 p6 p8 p0 g1 g3 g4 g5 g6 w11425 w11426 hs11427 l11439 l11440 w11442 w11443 A11441; rcases A11441 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11441
    have l11445 := L6 (0) (s 0 + q) (by clear * - hs11444; omega) (by clear * - m0 m1 hs11427; omega)
    have l11446 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs11444; omega) (by clear * - hs11444; omega)
    have A11447 := loc2t (s 1 + q)
    have w11448 := Wc (s 1) (s 1 + q) (by ring)
    have w11449 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11450 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 hs11427 hs11444; omega
    clear A11447
    have l11451 := L6 (0) (s 1 + q) (by clear * - hs11450; omega) (by clear * - hs11450; omega)
    have l11452 := L6 (0) (s 1 + q - 1) (by clear * - hs11450; omega) (by clear * - hs11450; omega)
    have A11453 := loc2t (s 3 + q)
    have w11454 := Wc (s 3) (s 3 + q) (by ring)
    have w11455 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11456 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 j3 j4 j5 j6 p4 p5 p6 p0 g3 g4 g5 g6 w11443 hs11444 l11446 hs11450 w11454 w11455 A11453; rcases A11453 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11453
    have l11457 := L7 (0) (s 3 + q) (by clear * - hs11456; omega) (by clear * - hs11456; omega)
    have l11458 := L7 (0) (s 3 + q - 1) (by clear * - hs11456; omega) (by clear * - hs11456; omega)
    have A11459 := loc2t (s 4 + q)
    have w11460 := Wc (s 4) (s 4 + q) (by ring)
    have w11461 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs11462 : s 4 + q = (s 8 + 0 * K) := by clear * - hq1 m2 m3 m4 m5 j3 j4 j5 p3 p4 p5 p0 g3 g4 g5 w11425 l11439 w11443 hs11444 l11446 hs11450 hs11456 w11460 w11461 A11459; rcases A11459 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11459
    have l11463 := L8 (0) (s 4 + q) (by clear * - hs11462; omega) (by clear * - hq1 m4 m5 hs11444; omega)
    have l11464 := L7 (0) (s 4 + q - 1) (by clear * - m3 hs11456; omega) (by clear * - hs11462; omega)
    have A11465 := loc2t (s 5 + q)
    have w11466 := Wc (s 5) (s 5 + q) (by ring)
    have w11467 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11468 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m4 m5 hs11444 hs11462; omega
    clear A11465
    have l11469 := L8 (0) (s 5 + q) (by clear * - hs11468; omega) (by clear * - hs11468; omega)
    have l11470 := L8 (0) (s 5 + q - 1) (by clear * - hs11468; omega) (by clear * - hs11468; omega)
    have A11471 := loc2t (s 6 + q)
    have w11472 := Wc (s 6) (s 6 + q) (by ring)
    have w11473 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m4 m5 j3 j4 j5 j6 p3 p4 p5 p6 g3 g4 g5 g6 w11425 hs11427 l11439 hs11444 hs11450 hs11456 w11460 l11463 w11472 A11471; rcases A11471 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11474 := L7 (0) (s 2 + q) (by clear * - hs11427; omega) (by clear * - hs11427; omega)
    have l11475 := L7 (0) (s 2 + q - 1) (by clear * - hs11427; omega) (by clear * - hs11427; omega)
    have A11476 := loc2t (s 7 + q)
    have w11477 := Wc (s 7) (s 7 + q) (by ring)
    have w11478 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs11479 : s 7 + q = (s 1 + 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j3 j4 j5 j6 p3 p4 p5 p6 p7 p0 g0 g3 g4 g5 g6 w11425 hs11427 l11474 w11477 w11478 A11476; rcases A11476 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11476
    have l11480 := L1 (1) (s 7 + q) (by clear * - hs11479; omega) (by clear * - hq1 hs11427; omega)
    have l11481 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs11479; omega) (by clear * - hs11479; omega)
    have A11482 := loc2t (s 1 + q)
    have w11483 := Wc (s 1) (s 1 + q) (by ring)
    have w11484 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m8 hlast j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p7 g3 g4 g5 g6 w11425 w11426 hs11427 l11474 l11475 w11478 hs11479 l11481 w11483 w11484 A11482; rcases A11482 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11485 := L8 (0) (s 2 + q) (by clear * - hs11427; omega) (by clear * - hs11427; omega)
    have l11486 := L8 (0) (s 2 + q - 1) (by clear * - hs11427; omega) (by clear * - hs11427; omega)
    have A11487 := loc2t (s 5 + q)
    have w11488 := Wc (s 5) (s 5 + q) (by ring)
    have w11489 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11490 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w11425 w11426 hs11427 l11485 l11486 w11488 w11489 A11487; rcases A11487 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11487
    have l11491 := L0 (1) (s 5 + q) (by clear * - hs11490; omega) (by clear * - hs11490; omega)
    have l11492 := L0 (1) (s 5 + q - 1) (by clear * - hs11490; omega) (by clear * - hs11490; omega)
    have A11493 := loc2t (s 0 + q)
    have w11494 := Wc (s 0) (s 0 + q) (by ring)
    have w11495 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11496 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m2 m3 m5 m6 m7 j1 j2 j4 j5 p1 p2 p4 p5 p0 g1 g2 g4 g5 w11425 hs11427 l11485 w11488 hs11490 l11491 w11494 w11495 A11493; rcases A11493 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11493
    have l11497 := L4 (0) (s 0 + q) (by clear * - hs11496; omega) (by clear * - hq1 hs11490; omega)
    have l11498 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs11496; omega) (by clear * - hs11496; omega)
    have A11499 := loc2t (s 1 + q)
    have w11500 := Wc (s 1) (s 1 + q) (by ring)
    have w11501 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11502 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m1 m2 m5 m6 m7 j1 j2 j5 j6 j8 p1 p2 p6 p8 g1 g2 g5 g6 g8 w11425 hs11427 l11485 w11489 hs11490 l11492 hs11496 w11500 w11501 A11499; rcases A11499 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11499
    have l11503 := L4 (0) (s 1 + q) (by clear * - hs11502; omega) (by clear * - hs11502; omega)
    have l11504 := L4 (0) (s 1 + q - 1) (by clear * - hs11502; omega) (by clear * - hs11502; omega)
    have A11505 := loc2t (s 3 + q)
    have w11506 := Wc (s 3) (s 3 + q) (by ring)
    have w11507 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11508 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - m2 m3 hs11427 hs11490 hs11496 hs11502; omega
    clear A11505
    have l11509 := L8 (0) (s 3 + q) (by clear * - hs11508; omega) (by clear * - hs11508; omega)
    have l11510 := L8 (0) (s 3 + q - 1) (by clear * - hs11508; omega) (by clear * - hs11508; omega)
    have A11511 := loc2t (s 4 + q)
    have w11512 := Wc (s 4) (s 4 + q) (by ring)
    have w11513 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - m2 m3 m5 m6 m7 j1 j2 p1 p2 p5 g1 g2 w11425 hs11427 l11485 w11489 hs11490 l11492 hs11496 hs11502 w11512 A11511; rcases A11511 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11514 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11515 := loc2t (s 2 + q)
  have w11516 := Wc (s 2) (s 2 + q) (by ring)
  have w11517 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs11518 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 g6 w11516 w11517 A11515; rcases A11515 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11515
  rcases hs11518 with hs11518 | hs11518 | hs11518 | hs11518 | hs11518
  ·
    have l11519 := L3 (0) (s 2 + q) (by clear * - hs11518; omega) (by clear * - hs11518; omega)
    have l11520 := L3 (0) (s 2 + q - 1) (by clear * - hs11518; omega) (by clear * - hs11518; omega)
    have A11521 := loc2t (s 0 + q)
    have w11522 := Wc (s 0) (s 0 + q) (by ring)
    have w11523 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11524 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) := by clear * - m0 m1 m2 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 g1 g2 w11516 hs11518 l11519 w11522 A11521; rcases A11521 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11521
    have l11525 := L0 (0) (s 0 + q) (by clear * - hs11524; omega) (by clear * - hs11524; omega)
    have l11526 := L0 (0) (s 0 + q - 1) (by clear * - hs11524; omega) (by clear * - hs11524; omega)
    have A11527 := loc2t (s 1 + q)
    have w11528 := Wc (s 1) (s 1 + q) (by ring)
    have w11529 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m4 m5 m6 m7 m8 hlast j1 j2 p2 g1 g2 w11516 hs11518 l11519 hs11524 w11529 A11527; rcases A11527 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11530 := L7 (0) (s 2 + q) (by clear * - hs11518; omega) (by clear * - m7 hs11518; omega)
    have l11531 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs11518; omega) (by clear * - hs11518; omega)
    have A11532 := loc2t (s 0 + q)
    have w11533 := Wc (s 0) (s 0 + q) (by ring)
    have w11534 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA j1 j3 j4 j5 j6 j8 p1 p2 p3 p4 p5 p6 p8 p0 g1 g3 g4 g5 g6 g8 w11516 w11517 l11530 l11531 w11533 w11534 A11532; rcases A11532 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11535 := L7 (0) (s 2 + q) (by clear * - hs11518; omega) (by clear * - hs11518; omega)
    have l11536 := L7 (0) (s 2 + q - 1) (by clear * - hs11518; omega) (by clear * - hs11518; omega)
    have A11537 := loc2t (s 0 + q)
    have w11538 := Wc (s 0) (s 0 + q) (by ring)
    have w11539 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11540 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m2 m3 m4 m5 m6 j1 j2 j3 j4 j5 j6 j8 p1 p2 p3 p4 p5 p6 p8 p0 g1 g2 g3 g4 g5 g6 g8 w11516 hs11518 l11535 w11538 w11539 A11537; rcases A11537 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11537
    have l11541 := L3 (0) (s 0 + q) (by clear * - hs11540; omega) (by clear * - m3 hs11540; omega)
    have l11542 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs11540; omega) (by clear * - hs11540; omega)
    have A11543 := loc2t (s 1 + q)
    have w11544 := Wc (s 1) (s 1 + q) (by ring)
    have w11545 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11546 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j1 j2 j4 j5 j6 p1 p2 p4 p5 p6 g1 g2 g4 g5 g6 w11516 hs11518 l11535 w11538 l11541 w11544 w11545 A11543; rcases A11543 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11543
    have l11547 := L3 (0) (s 1 + q) (by clear * - hs11546; omega) (by clear * - hs11546; omega)
    have l11548 := L3 (0) (s 1 + q - 1) (by clear * - hs11546; omega) (by clear * - hs11546; omega)
    have A11549 := loc2t (s 3 + q)
    have w11550 := Wc (s 3) (s 3 + q) (by ring)
    have w11551 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m4 m5 m6 j1 j2 j8 p1 p2 p3 p8 g1 g2 g8 hs11518 w11538 hs11540 l11541 hs11546 w11550 w11551 A11549; rcases A11549 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11552 := L8 (0) (s 2 + q) (by clear * - hs11518; omega) (by clear * - m8 hlast hs11518; omega)
    have l11553 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs11518; omega) (by clear * - hs11518; omega)
    have A11554 := loc2u (s 2 - q)
    have w11555 := Wc (s 2 - q) (s 2) (by ring)
    have w11556 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs11557 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 g1 g2 hs11518 w11555 A11554; rcases A11554 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11554
    have l11558 := L8 (-1) (s 2 - q) (by clear * - hs11557; omega) (by clear * - hs11557; omega)
    have l11559 := L8 (-1) (s 2 - q - 1) (by clear * - hs11557; omega) (by clear * - hs11557; omega)
    have A11560 := loc2t (s 5 + q)
    have w11561 := Wc (s 5) (s 5 + q) (by ring)
    have w11562 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11563 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w11516 hs11518 l11552 w11556 hs11557 l11559 w11561 w11562 A11560; rcases A11560 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11560
    have l11564 := L0 (1) (s 5 + q) (by clear * - hs11563; omega) (by clear * - hs11563; omega)
    have l11565 := L0 (1) (s 5 + q - 1) (by clear * - hs11563; omega) (by clear * - hs11563; omega)
    have A11566 := loc2t (s 0 + q)
    have w11567 := Wc (s 0) (s 0 + q) (by ring)
    have w11568 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11569 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m2 m3 m5 m6 m7 j1 j2 j4 j5 p1 p2 p4 p5 p0 g1 g2 g4 g5 w11516 l11552 hs11557 w11561 hs11563 l11564 w11567 w11568 A11566; rcases A11566 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11566
    have l11570 := L4 (0) (s 0 + q) (by clear * - hs11569; omega) (by clear * - hq1 hs11563; omega)
    have l11571 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs11569; omega) (by clear * - hs11569; omega)
    have A11572 := loc2t (s 3 + q)
    have w11573 := Wc (s 3) (s 3 + q) (by ring)
    have w11574 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11575 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 hs11518 hs11569; omega
    clear A11572
    have l11576 := L8 (0) (s 3 + q) (by clear * - hs11575; omega) (by clear * - hs11575; omega)
    have l11577 := L8 (0) (s 3 + q - 1) (by clear * - hs11575; omega) (by clear * - hs11575; omega)
    have A11578 := loc2t (s 4 + q)
    have w11579 := Wc (s 4) (s 4 + q) (by ring)
    have w11580 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m5 m6 m7 j1 j2 p1 p2 p5 p0 g1 g2 w11516 hs11518 l11552 hs11557 w11562 hs11563 l11565 w11568 hs11569 l11571 w11579 A11578; rcases A11578 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11581 := L8 (0) (s 2 + q) (by clear * - hs11518; omega) (by clear * - hs11518; omega)
    have l11582 := L8 (0) (s 2 + q - 1) (by clear * - hs11518; omega) (by clear * - hs11518; omega)
    have A11583 := loc2t (s 5 + q)
    have w11584 := Wc (s 5) (s 5 + q) (by ring)
    have w11585 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11586 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w11516 w11517 hs11518 l11581 l11582 w11584 w11585 A11583; rcases A11583 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11583
    have l11587 := L0 (1) (s 5 + q) (by clear * - hs11586; omega) (by clear * - hs11586; omega)
    have l11588 := L0 (1) (s 5 + q - 1) (by clear * - hs11586; omega) (by clear * - hs11586; omega)
    have A11589 := loc2t (s 0 + q)
    have w11590 := Wc (s 0) (s 0 + q) (by ring)
    have w11591 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11592 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m2 m3 m5 m6 m7 j1 j2 j4 j5 p1 p2 p4 p5 p0 g1 g2 g4 g5 w11516 hs11518 l11581 w11584 hs11586 l11587 w11590 w11591 A11589; rcases A11589 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11589
    have l11593 := L4 (0) (s 0 + q) (by clear * - hs11592; omega) (by clear * - hq1 hs11586; omega)
    have l11594 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs11592; omega) (by clear * - hs11592; omega)
    have A11595 := loc2t (s 3 + q)
    have w11596 := Wc (s 3) (s 3 + q) (by ring)
    have w11597 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11598 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 hs11518 hs11592; omega
    clear A11595
    have l11599 := L8 (0) (s 3 + q) (by clear * - hs11598; omega) (by clear * - hs11598; omega)
    have l11600 := L8 (0) (s 3 + q - 1) (by clear * - hs11598; omega) (by clear * - hs11598; omega)
    have A11601 := loc2t (s 4 + q)
    have w11602 := Wc (s 4) (s 4 + q) (by ring)
    have w11603 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m5 m6 m7 j1 j2 p1 p2 p5 g1 g2 w11516 hs11518 l11581 w11585 hs11586 l11588 hs11592 w11602 A11601; rcases A11601 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11604 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11605 := loc2t (s 1 + q)
  have w11606 := Wc (s 1) (s 1 + q) (by ring)
  have w11607 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs11608 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j7 j8 p1 p2 p4 p5 p7 p8 p0 g0 g1 g2 g4 g5 g7 g8 w11606 w11607 A11605; rcases A11605 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11605
  rcases hs11608 with hs11608 | hs11608 | hs11608 | hs11608 | hs11608
  ·
    have l11609 := L3 (0) (s 1 + q) (by clear * - hs11608; omega) (by clear * - hs11608; omega)
    have l11610 := L3 (0) (s 1 + q - 1) (by clear * - hs11608; omega) (by clear * - hs11608; omega)
    have A11611 := loc2t (s 0 + q)
    have w11612 := Wc (s 0) (s 0 + q) (by ring)
    have w11613 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11614 : s 0 + q = (s 3 + 0 * K) := by clear * - m0 m1 m2 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 k3 p2 p3 g1 g2 w11607 hs11608 l11610 w11612 w11613 A11611; rcases A11611 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11611
    have l11615 := L3 (0) (s 0 + q) (by clear * - hs11614; omega) (by clear * - m0 hs11608; omega)
    have l11616 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs11614; omega) (by clear * - hs11614; omega)
    have A11617 := loc2t (s 2 + q)
    have w11618 := Wc (s 2) (s 2 + q) (by ring)
    have w11619 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11620 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m4 m5 m6 j1 j2 j4 j5 j7 j8 p2 p4 p5 p7 p8 p0 g1 g2 g4 g5 g7 g8 w11607 hs11608 l11610 w11613 hs11614 l11616 w11618 w11619 A11617; rcases A11617 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11617
    have l11621 := L8 (0) (s 2 + q) (by clear * - hs11620; omega) (by clear * - hs11620; omega)
    have l11622 := L8 (0) (s 2 + q - 1) (by clear * - hs11620; omega) (by clear * - hs11620; omega)
    have A11623 := loc2t (s 3 + q)
    have w11624 := Wc (s 3) (s 3 + q) (by ring)
    have w11625 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m4 m5 m6 m7 j1 j2 p2 p0 g1 g2 w11607 hs11608 l11610 w11613 hs11614 l11616 hs11620 w11624 A11623; rcases A11623 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11626 := L4 (0) (s 1 + q) (by clear * - hs11608; omega) (by clear * - hs11608; omega)
    have l11627 := L4 (0) (s 1 + q - 1) (by clear * - hs11608; omega) (by clear * - hs11608; omega)
    have A11628 := loc2t (s 6 + q)
    have w11629 := Wc (s 6) (s 6 + q) (by ring)
    have w11630 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j0 j1 j2 j5 j7 j8 p1 p2 p5 p6 p7 p8 p0 g0 g1 g2 g5 g7 g8 w11606 w11607 hs11608 l11626 l11627 w11629 w11630 A11628; rcases A11628 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11631 := L5 (0) (s 1 + q) (by clear * - hs11608; omega) (by clear * - hs11608; omega)
    have l11632 := L5 (0) (s 1 + q - 1) (by clear * - hs11608; omega) (by clear * - hs11608; omega)
    have A11633 := loc2t (s 2 + q)
    have w11634 := Wc (s 2) (s 2 + q) (by ring)
    have w11635 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11636 : s 2 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j3 j4 j5 j7 j8 p1 p2 p3 p4 p5 p7 p8 g1 g3 g4 g5 g7 g8 w11606 hs11608 l11631 w11634 w11635 A11633; rcases A11633 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11633
    have l11637 := L6 (0) (s 2 + q) (by clear * - hs11636; omega) (by clear * - m6 hs11636; omega)
    have l11638 := L5 (0) (s 2 + q - 1) (by clear * - m1 hs11608; omega) (by clear * - hs11636; omega)
    have A11639 := loc2t (s 6 + q)
    have w11640 := Wc (s 6) (s 6 + q) (by ring)
    have w11641 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m2 m3 m4 m6 m7 m8 hlast j3 j4 j5 j8 p1 p3 p4 p5 p6 p8 g3 g4 g5 g8 w11606 w11607 hs11608 l11631 l11632 w11634 hs11636 l11637 w11640 w11641 A11639; rcases A11639 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11642 := L6 (0) (s 1 + q) (by clear * - hs11608; omega) (by clear * - m6 hs11608; omega)
    have l11643 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs11608; omega) (by clear * - hs11608; omega)
    have A11644 := loc2t (s 2 + q)
    have w11645 := Wc (s 2) (s 2 + q) (by ring)
    have w11646 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11647 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j7 j8 p2 p7 p8 p0 g0 g2 g7 g8 w11606 hs11608 l11642 w11645 A11644; rcases A11644 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11644
    have l11648 := L6 (0) (s 2 + q) (by clear * - hs11647; omega) (by clear * - hs11647; omega)
    have l11649 := L6 (0) (s 2 + q - 1) (by clear * - hs11647; omega) (by clear * - hs11647; omega)
    have A11650 := loc2t (s 6 + q)
    have w11651 := Wc (s 6) (s 6 + q) (by ring)
    have w11652 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m2 m3 m4 m5 m7 m8 hlast j0 j7 j8 p1 p6 p7 p8 p0 g0 g7 g8 w11607 hs11608 l11643 hs11647 w11651 w11652 A11650; rcases A11650 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11653 := L8 (0) (s 1 + q) (by clear * - hs11608; omega) (by clear * - hs11608; omega)
    have l11654 := L8 (0) (s 1 + q - 1) (by clear * - hs11608; omega) (by clear * - hs11608; omega)
    have A11655 := loc2t (s 2 + q)
    have w11656 := Wc (s 2) (s 2 + q) (by ring)
    have w11657 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 g1 g2 w11607 hs11608 l11654 w11656 A11655; rcases A11655 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11741 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs11662 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w11660 := Wc (s 2) (s 2 + q) (by ring)
  have w11661 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l11739 := L6 (0) (s 2 + q) (by clear * - hs11662; omega) (by clear * - hs11662; omega)
  have l11740 := L6 (0) (s 2 + q - 1) (by clear * - hs11662; omega) (by clear * - hs11662; omega)
  have A11742 := loc2t (s 6 + q)
  have w11743 := Wc (s 6) (s 6 + q) (by ring)
  have w11744 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs11745 : s 6 + q = (s 8 + 0 * K) ∨ s 6 + q = (s 1 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j1 j2 j3 j4 j5 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 w11660 w11661 hs11662 l11739 l11740 w11743 w11744 A11742; rcases A11742 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11742
  rcases hs11745 with hs11745 | hs11745
  ·
    have l11746 := L8 (0) (s 6 + q) (by clear * - hs11745; omega) (by clear * - m8 hlast hs11745; omega)
    have l11747 := L7 (0) (s 6 + q - 1) (by clear * - m7 hs11745; omega) (by clear * - hs11745; omega)
    have A11748 := loc2t (s 3 + q)
    have w11749 := Wc (s 3) (s 3 + q) (by ring)
    have w11750 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11751 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m8 hlast j4 j5 p4 p5 p6 g4 g5 hs11662 w11744 hs11745 l11747 w11749 A11748; rcases A11748 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11748
    have l11752 := L6 (0) (s 3 + q) (by clear * - hs11751; omega) (by clear * - hs11751; omega)
    have l11753 := L6 (0) (s 3 + q - 1) (by clear * - hs11751; omega) (by clear * - hs11751; omega)
    have A11754 := loc2t (s 4 + q)
    have w11755 := Wc (s 4) (s 4 + q) (by ring)
    have w11756 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs11757 : s 4 + q = (s 7 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m8 hlast j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w11660 hs11662 l11739 w11744 hs11745 l11747 w11755 w11756 A11754; rcases A11754 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11754
    have l11758 := L7 (0) (s 4 + q) (by clear * - hs11757; omega) (by clear * - m4 m5 hs11745; omega)
    have l11759 := L6 (0) (s 4 + q - 1) (by clear * - m2 m3 hs11662; omega) (by clear * - hs11757; omega)
    have A11760 := loc2t (s 5 + q)
    have w11761 := Wc (s 5) (s 5 + q) (by ring)
    have w11762 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11763 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - m4 m5 hs11745 hs11757; omega
    clear A11760
    have l11764 := L7 (0) (s 5 + q) (by clear * - hs11763; omega) (by clear * - hs11763; omega)
    have l11765 := L7 (0) (s 5 + q - 1) (by clear * - hs11763; omega) (by clear * - hs11763; omega)
    have A11766 := loc2t (s 7 + q)
    have w11767 := Wc (s 7) (s 7 + q) (by ring)
    have w11768 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs11769 : s 7 + q = (s 0 + 1 * K) := by clear * - hq1 m0 m1 m4 m5 m8 hlast j3 j4 j5 p2 p3 p4 p5 p6 p7 g3 g4 g5 w11660 w11661 hs11662 l11739 l11740 w11744 hs11745 l11747 hs11757 w11767 w11768 A11766; rcases A11766 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11766
    have l11770 := L0 (1) (s 7 + q) (by clear * - hs11769; omega) (by clear * - m0 hs11769; omega)
    have l11771 := L8 (0) (s 7 + q - 1) (by clear * - m8 hlast hs11769; omega) (by clear * - hs11769; omega)
    have A11772 := loc2t (s 0 + q)
    have w11773 := Wc (s 0) (s 0 + q) (by ring)
    have w11774 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11775 : s 0 + q = (s 5 + 0 * K) := by clear * - hA m0 m1 m2 j0 j3 j4 j5 j7 k7 p3 p4 p5 p6 p7 g3 g4 g5 w11660 l11739 w11744 l11747 hs11751 hs11757 hs11763 hs11769 w11773 w11774 A11772; rcases A11772 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11772
    have l11776 := L5 (0) (s 0 + q) (by clear * - hs11775; omega) (by clear * - m5 hs11775; omega)
    have l11777 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs11775; omega) (by clear * - hs11775; omega)
    have A11778 := loc2t (s 1 + q)
    have w11779 := Wc (s 1) (s 1 + q) (by ring)
    have w11780 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11781 : s 1 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m5 j0 j3 j4 j5 j7 k7 p1 p2 p3 p4 p5 p6 p7 g3 g4 g5 w11660 w11661 l11739 l11740 w11744 l11747 hs11751 hs11763 hs11769 w11774 l11777 w11779 w11780 A11778; rcases A11778 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11778
    have l11782 := L6 (0) (s 1 + q) (by clear * - hs11781; omega) (by clear * - m1 m2 hs11751; omega)
    have l11783 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs11775; omega) (by clear * - hs11781; omega)
    have A11784 := loc2t (s 8 + q)
    have w11785 := Wc (s 8) (s 8 + q) (by ring)
    have w11786 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs11787 : ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) := by clear * - hA m1 m5 j4 j8 p4 g4 g8 hs11662 hs11745 hs11751 hs11757 hs11769 hs11775 w11785 w11786 A11784; rcases A11784 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11784
    have l11788 := L4 (1) (s 8 + q) (by clear * - hs11787; omega) (by clear * - hs11787; omega)
    have l11789 := L4 (1) (s 8 + q - 1) (by clear * - hs11787; omega) (by clear * - hs11787; omega)
    have A11790 := loc2u (s 0 - q)
    have w11791 := Wc (s 0 - q) (s 0) (by ring)
    have w11792 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs11793 : s 0 - q = (s 7 - 1 * K) := by clear * - hs11769; omega
    clear A11790
    have l11794 := L7 (-1) (s 0 - q) (by clear * - hs11769; omega) (by clear * - m0 m1 m2 m3 hs11787; omega)
    have l11795 := L6 (-1) (s 0 - q - 1) (by clear * - hs11662 hs11793; omega) (by clear * - hs11769; omega)
    have A11796 := loc2u (s 1 - q)
    have w11797 := Wc (s 1 - q) (s 1) (by ring)
    have w11798 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 j3 j4 j5 p2 p3 p4 p5 p6 g3 g4 g5 w11660 w11661 hs11662 l11739 l11740 w11744 hs11745 l11747 hs11769 hs11775 hs11787 w11797 A11796; rcases A11796 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11799 := L1 (1) (s 6 + q) (by clear * - hs11745; omega) (by clear * - hq1 hs11662; omega)
    have l11800 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs11745; omega) (by clear * - hs11745; omega)
    have A11801 := loc2t (s 1 + q)
    have w11802 := Wc (s 1) (s 1 + q) (by ring)
    have w11803 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11804 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m2 m7 m8 hlast j3 j4 j5 p1 p2 p3 p4 p5 p6 g3 g4 g5 w11660 w11661 hs11662 l11739 l11740 w11744 hs11745 l11800 w11802 w11803 A11801; rcases A11801 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11801
    have l11805 := L4 (0) (s 1 + q) (by clear * - hs11804; omega) (by clear * - hs11804; omega)
    have l11806 := L4 (0) (s 1 + q - 1) (by clear * - hs11804; omega) (by clear * - hs11804; omega)
    have A11807 := loc2t (s 0 + q)
    have w11808 := Wc (s 0) (s 0 + q) (by ring)
    have w11809 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11810 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m2 m3 m5 j0 j1 j2 j4 j7 j8 k7 p1 p2 p4 p7 p8 p0 g1 g2 g4 g8 w11660 hs11662 l11739 w11802 hs11804 l11805 w11808 w11809 A11807; rcases A11807 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11807
    have l11811 := L4 (0) (s 0 + q) (by clear * - hs11810; omega) (by clear * - m0 hs11804; omega)
    have l11812 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs11810; omega) (by clear * - hs11810; omega)
    have A11813 := loc2u (s 0 - q)
    have w11814 := Wc (s 0 - q) (s 0) (by ring)
    have w11815 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - m2 m3 m5 j0 j1 j2 j7 j8 k7 p1 p2 p7 p8 p0 g1 g2 g8 w11660 hs11662 l11739 hs11745 w11803 hs11804 l11806 hs11810 w11814 w11815 A11813; rcases A11813 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub11658 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11659 := loc2t (s 2 + q)
  have w11660 := Wc (s 2) (s 2 + q) (by ring)
  have w11661 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs11662 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 g1 g2 g3 g4 g5 g7 w11660 w11661 A11659; rcases A11659 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11659
  rcases hs11662 with hs11662 | hs11662 | hs11662 | hs11662 | hs11662 | hs11662
  ·
    have l11663 := L3 (0) (s 2 + q) (by clear * - hs11662; omega) (by clear * - hs11662; omega)
    have l11664 := L3 (0) (s 2 + q - 1) (by clear * - hs11662; omega) (by clear * - hs11662; omega)
    have A11665 := loc2t (s 0 + q)
    have w11666 := Wc (s 0) (s 0 + q) (by ring)
    have w11667 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11668 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) := by clear * - m0 m1 m2 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 g1 g2 w11660 hs11662 l11663 w11666 A11665; rcases A11665 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11665
    have l11669 := L0 (0) (s 0 + q) (by clear * - hs11668; omega) (by clear * - hs11668; omega)
    have l11670 := L0 (0) (s 0 + q - 1) (by clear * - hs11668; omega) (by clear * - hs11668; omega)
    have A11671 := loc2t (s 1 + q)
    have w11672 := Wc (s 1) (s 1 + q) (by ring)
    have w11673 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m4 m5 m6 m7 m8 hlast j1 j2 p2 g1 g2 w11660 hs11662 l11663 hs11668 w11673 A11671; rcases A11671 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11674 := L6 (0) (s 2 + q) (by clear * - hs11662; omega) (by clear * - m6 hs11662; omega)
    have l11675 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs11662; omega) (by clear * - hs11662; omega)
    have A11676 := loc2t (s 0 + q)
    have w11677 := Wc (s 0) (s 0 + q) (by ring)
    have w11678 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11679 : s 0 + q = (s 5 + 0 * K) := by clear * - hA m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j1 j3 j4 j5 j7 j8 k7 p1 p2 p3 p4 p5 p7 p8 p0 g1 g3 g4 g5 g8 w11660 w11661 hs11662 l11674 l11675 w11677 w11678 A11676; rcases A11676 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11676
    have l11680 := L5 (0) (s 0 + q) (by clear * - hs11679; omega) (by clear * - m0 m1 hs11662; omega)
    have l11681 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs11679; omega) (by clear * - hs11679; omega)
    have A11682 := loc2t (s 1 + q)
    have w11683 := Wc (s 1) (s 1 + q) (by ring)
    have w11684 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11685 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs11662 hs11679; omega
    clear A11682
    have l11686 := L5 (0) (s 1 + q) (by clear * - hs11685; omega) (by clear * - hs11685; omega)
    have l11687 := L5 (0) (s 1 + q - 1) (by clear * - hs11685; omega) (by clear * - hs11685; omega)
    have A11688 := loc2t (s 3 + q)
    have w11689 := Wc (s 3) (s 3 + q) (by ring)
    have w11690 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11691 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 j3 j4 j5 j8 p4 p5 p8 p0 g3 g4 g5 g8 w11678 hs11679 l11681 hs11685 w11689 w11690 A11688; rcases A11688 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11688
    have l11692 := L6 (0) (s 3 + q) (by clear * - hs11691; omega) (by clear * - hs11691; omega)
    have l11693 := L6 (0) (s 3 + q - 1) (by clear * - hs11691; omega) (by clear * - hs11691; omega)
    have A11694 := loc2t (s 5 + q)
    have w11695 := Wc (s 5) (s 5 + q) (by ring)
    have w11696 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11697 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m3 m4 m7 j0 j3 j4 j5 j7 j8 k7 p4 p5 p7 p8 p0 g3 g4 g5 g8 hs11662 w11677 hs11679 l11680 w11690 hs11691 l11693 w11695 w11696 A11694; rcases A11694 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11694
    have l11698 := L7 (0) (s 5 + q) (by clear * - hs11697; omega) (by clear * - hs11697; omega)
    have l11699 := L7 (0) (s 5 + q - 1) (by clear * - hs11697; omega) (by clear * - hs11697; omega)
    have A11700 := loc2t (s 4 + q)
    have w11701 := Wc (s 4) (s 4 + q) (by ring)
    have w11702 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs11703 : s 4 + q = (s 7 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m8 hlast j3 j4 j5 p4 p5 g3 g4 g5 hs11685 w11690 l11693 w11695 hs11697 l11698 w11701 w11702 A11700; rcases A11700 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11700
    have l11704 := L7 (0) (s 4 + q) (by clear * - hs11703; omega) (by clear * - m4 hs11697; omega)
    have l11705 := L6 (0) (s 4 + q - 1) (by clear * - m3 hs11691; omega) (by clear * - hs11703; omega)
    have A11706 := loc2t (s 6 + q)
    have w11707 := Wc (s 6) (s 6 + q) (by ring)
    have w11708 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs11709 : s 6 + q = (s 8 + 0 * K) := by clear * - hq1 m0 m6 m8 hlast j3 j4 j5 p2 p3 p4 p5 p6 g3 g4 g5 w11660 w11661 hs11662 l11674 l11675 w11677 l11680 hs11685 hs11697 w11707 w11708 A11706; rcases A11706 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11706
    have l11710 := L8 (0) (s 6 + q) (by clear * - hs11709; omega) (by clear * - m8 hlast hs11709; omega)
    have l11711 := L7 (0) (s 6 + q - 1) (by clear * - hs11685 hs11697; omega) (by clear * - hs11709; omega)
    have A11712 := loc2t (s 7 + q)
    have w11713 := Wc (s 7) (s 7 + q) (by ring)
    have w11714 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs11715 : s 7 + q = (s 0 + 1 * K) := by clear * - m0 m1 m8 hlast j1 j3 j4 j5 p1 p3 p4 p5 p7 g1 g3 g4 g5 w11660 hs11662 l11674 hs11679 hs11691 w11695 hs11697 l11698 hs11703 w11713 w11714 A11712; rcases A11712 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11712
    have l11716 := L0 (1) (s 7 + q) (by clear * - hs11715; omega) (by clear * - m0 hs11715; omega)
    have l11717 := L8 (0) (s 7 + q - 1) (by clear * - m8 hlast hs11715; omega) (by clear * - hs11715; omega)
    have A11718 := loc2t (s 8 + q)
    have w11719 := Wc (s 8) (s 8 + q) (by ring)
    have w11720 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs11721 : ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) := by clear * - hA m0 m2 j4 j5 j8 p4 p8 p0 g4 g5 g8 w11678 l11681 hs11685 hs11691 w11696 l11699 hs11709 hs11715 w11719 w11720 A11718; rcases A11718 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11718
    have l11722 := L4 (1) (s 8 + q) (by clear * - hs11721; omega) (by clear * - hs11721; omega)
    have l11723 := L4 (1) (s 8 + q - 1) (by clear * - hs11721; omega) (by clear * - hs11721; omega)
    have A11724 := loc2u (s 0 - q)
    have w11725 := Wc (s 0 - q) (s 0) (by ring)
    have w11726 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs11727 : s 0 - q = (s 7 - 1 * K) := by clear * - hs11715; omega
    clear A11724
    have l11728 := L7 (-1) (s 0 - q) (by clear * - hs11727; omega) (by clear * - m0 m1 m2 m3 hs11721; omega)
    have l11729 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs11715; omega) (by clear * - hs11715; omega)
    have A11730 := loc2u (s 1 - q)
    have w11731 := Wc (s 1 - q) (s 1) (by ring)
    have w11732 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs11733 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by clear * - hA m0 m1 hs11662 hs11691 hs11709 hs11715; omega
    clear A11730
    have l11734 := L7 (-1) (s 1 - q) (by clear * - hs11733; omega) (by clear * - hs11733; omega)
    have l11735 := L7 (-1) (s 1 - q - 1) (by clear * - hs11733; omega) (by clear * - hs11733; omega)
    have A11736 := loc2u (s 2 - q)
    have w11737 := Wc (s 2 - q) (s 2) (by ring)
    have w11738 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    exfalso; (clear * - m0 m1 j3 j4 j5 p3 p4 p5 g3 g4 g5 w11661 hs11662 l11675 hs11679 hs11691 hs11703 hs11715 hs11721 w11737 w11738 A11736; rcases A11736 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11739 := L6 (0) (s 2 + q) (by clear * - hs11662; omega) (by clear * - hs11662; omega)
    have l11740 := L6 (0) (s 2 + q - 1) (by clear * - hs11662; omega) (by clear * - hs11662; omega)
    exact sub11741 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs11662
  ·
    have l11816 := L7 (0) (s 2 + q) (by clear * - hs11662; omega) (by clear * - hs11662; omega)
    have l11817 := L7 (0) (s 2 + q - 1) (by clear * - hs11662; omega) (by clear * - hs11662; omega)
    have A11818 := loc2t (s 0 + q)
    have w11819 := Wc (s 0) (s 0 + q) (by ring)
    have w11820 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11821 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 j3 j4 j5 j8 p1 p2 p3 p4 p5 p8 p0 g1 g2 g3 g4 g5 g8 w11660 hs11662 l11816 w11819 w11820 A11818; rcases A11818 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11818
    have l11822 := L3 (0) (s 0 + q) (by clear * - hs11821; omega) (by clear * - m3 hs11821; omega)
    have l11823 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs11821; omega) (by clear * - hs11821; omega)
    have A11824 := loc2t (s 1 + q)
    have w11825 := Wc (s 1) (s 1 + q) (by ring)
    have w11826 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11827 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j1 j2 j4 j5 j7 p1 p2 p4 p5 p7 g1 g2 g4 g5 g7 w11660 hs11662 l11816 w11819 l11822 w11825 w11826 A11824; rcases A11824 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11824
    have l11828 := L3 (0) (s 1 + q) (by clear * - hs11827; omega) (by clear * - hs11827; omega)
    have l11829 := L3 (0) (s 1 + q - 1) (by clear * - hs11827; omega) (by clear * - hs11827; omega)
    have A11830 := loc2t (s 3 + q)
    have w11831 := Wc (s 3) (s 3 + q) (by ring)
    have w11832 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m4 m5 m6 j1 j2 j8 p1 p2 p3 p8 g1 g2 g8 hs11662 w11819 hs11821 l11822 hs11827 w11831 w11832 A11830; rcases A11830 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11833 := L8 (0) (s 2 + q) (by clear * - hs11662; omega) (by clear * - m8 hlast hs11662; omega)
    have l11834 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs11662; omega) (by clear * - hs11662; omega)
    have A11835 := loc2u (s 2 - q)
    have w11836 := Wc (s 2 - q) (s 2) (by ring)
    have w11837 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs11838 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 g1 g2 hs11662 w11836 A11835; rcases A11835 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11835
    have l11839 := L8 (-1) (s 2 - q) (by clear * - hs11838; omega) (by clear * - hs11838; omega)
    have l11840 := L8 (-1) (s 2 - q - 1) (by clear * - hs11838; omega) (by clear * - hs11838; omega)
    have A11841 := loc2t (s 5 + q)
    have w11842 := Wc (s 5) (s 5 + q) (by ring)
    have w11843 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11844 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w11660 hs11662 l11833 w11837 hs11838 l11840 w11842 w11843 A11841; rcases A11841 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11841
    have l11845 := L0 (1) (s 5 + q) (by clear * - hs11844; omega) (by clear * - hs11844; omega)
    have l11846 := L0 (1) (s 5 + q - 1) (by clear * - hs11844; omega) (by clear * - hs11844; omega)
    have A11847 := loc2t (s 0 + q)
    have w11848 := Wc (s 0) (s 0 + q) (by ring)
    have w11849 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11850 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m2 m3 m5 m6 m7 j1 j2 j4 j5 p1 p2 p4 p5 p0 g1 g2 g4 g5 w11660 l11833 hs11838 w11842 hs11844 l11845 w11848 w11849 A11847; rcases A11847 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11847
    have l11851 := L4 (0) (s 0 + q) (by clear * - hs11850; omega) (by clear * - hq1 hs11844; omega)
    have l11852 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs11850; omega) (by clear * - hs11850; omega)
    have A11853 := loc2t (s 3 + q)
    have w11854 := Wc (s 3) (s 3 + q) (by ring)
    have w11855 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11856 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 hs11662 hs11850; omega
    clear A11853
    have l11857 := L8 (0) (s 3 + q) (by clear * - hs11856; omega) (by clear * - hs11856; omega)
    have l11858 := L8 (0) (s 3 + q - 1) (by clear * - hs11856; omega) (by clear * - hs11856; omega)
    have A11859 := loc2t (s 4 + q)
    have w11860 := Wc (s 4) (s 4 + q) (by ring)
    have w11861 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m4 m5 m6 m7 j1 j2 p1 p2 p5 p0 g1 g2 w11660 hs11662 l11833 hs11838 w11843 l11846 w11849 hs11850 l11852 w11860 A11859; rcases A11859 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11862 := L8 (0) (s 2 + q) (by clear * - hs11662; omega) (by clear * - hs11662; omega)
    have l11863 := L8 (0) (s 2 + q - 1) (by clear * - hs11662; omega) (by clear * - hs11662; omega)
    have A11864 := loc2t (s 5 + q)
    have w11865 := Wc (s 5) (s 5 + q) (by ring)
    have w11866 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11867 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w11660 w11661 hs11662 l11862 l11863 w11865 w11866 A11864; rcases A11864 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11864
    have l11868 := L0 (1) (s 5 + q) (by clear * - hs11867; omega) (by clear * - hs11867; omega)
    have l11869 := L0 (1) (s 5 + q - 1) (by clear * - hs11867; omega) (by clear * - hs11867; omega)
    have A11870 := loc2t (s 0 + q)
    have w11871 := Wc (s 0) (s 0 + q) (by ring)
    have w11872 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11873 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m2 m3 m5 m6 m7 j1 j2 j4 j5 p1 p2 p4 p5 p0 g1 g2 g4 g5 w11660 hs11662 l11862 w11865 hs11867 l11868 w11871 w11872 A11870; rcases A11870 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11870
    have l11874 := L4 (0) (s 0 + q) (by clear * - hs11873; omega) (by clear * - hq1 hs11867; omega)
    have l11875 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs11873; omega) (by clear * - hs11873; omega)
    have A11876 := loc2t (s 3 + q)
    have w11877 := Wc (s 3) (s 3 + q) (by ring)
    have w11878 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11879 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 hs11662 hs11873; omega
    clear A11876
    have l11880 := L8 (0) (s 3 + q) (by clear * - hs11879; omega) (by clear * - hs11879; omega)
    have l11881 := L8 (0) (s 3 + q - 1) (by clear * - hs11879; omega) (by clear * - hs11879; omega)
    have A11882 := loc2t (s 4 + q)
    have w11883 := Wc (s 4) (s 4 + q) (by ring)
    have w11884 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m5 m6 m7 j1 j2 p1 p2 p5 g1 g2 w11660 hs11662 l11862 w11866 hs11867 l11869 hs11873 w11883 A11882; rcases A11882 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11885 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11886 := loc2t (s 0 + q)
  have w11887 := Wc (s 0) (s 0 + q) (by ring)
  have w11888 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs11889 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g6 g7 w11887 w11888 A11886; rcases A11886 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11886
  rcases hs11889 with hs11889 | hs11889 | hs11889 | hs11889 | hs11889 | hs11889 | hs11889 | hs11889
  ·
    have l11890 := L0 (0) (s 0 + q) (by clear * - hs11889; omega) (by clear * - hs11889; omega)
    have l11891 := L0 (0) (s 0 + q - 1) (by clear * - hs11889; omega) (by clear * - hs11889; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w11888 l11891; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g6 g7 w11888 l11891; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g6 g7 w11888 l11891; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w11888 l11891; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w11888 l11891; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w11888 l11891; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g6 g7 w11888 l11891; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g6 g7 w11888 l11891; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w11888 l11891; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T37
  ·
    have l11892 := L3 (0) (s 0 + q) (by clear * - hs11889; omega) (by clear * - m3 hs11889; omega)
    have l11893 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs11889; omega) (by clear * - hs11889; omega)
    have A11894 := loc2t (s 3 + q)
    have w11895 := Wc (s 3) (s 3 + q) (by ring)
    have w11896 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j4 j5 j7 p1 p2 p3 p4 p5 p7 p0 g1 g2 g4 g5 g7 w11887 w11888 hs11889 l11892 l11893 w11895 w11896 A11894; rcases A11894 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11897 := L4 (0) (s 0 + q) (by clear * - hs11889; omega) (by clear * - m4 hs11889; omega)
    have l11898 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs11889; omega) (by clear * - hs11889; omega)
    have A11899 := loc2u (s 0 - q)
    have w11900 := Wc (s 0 - q) (s 0) (by ring)
    have w11901 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs11902 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j5 j8 p5 p8 p0 g0 g5 g8 w11887 hs11889 l11897 w11900 w11901 A11899; rcases A11899 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11899
    rcases hs11902 with hs11902 | hs11902 | hs11902 | hs11902 | hs11902
    ·
      have l11903 := L4 (-1) (s 0 - q) (by clear * - hs11902; omega) (by clear * - hs11902; omega)
      have l11904 := L4 (-1) (s 0 - q - 1) (by clear * - hs11902; omega) (by clear * - hs11902; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w11887 l11897 w11901 l11904; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w11887 w11888 l11897 l11898 w11901 l11904; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w11887 w11888 l11897 l11898 w11901 l11904; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w11887 l11897 w11901 l11904; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w11887 l11897 w11901 l11904; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w11887 l11897 w11901 l11904; omega
      have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w11887 l11897 w11901 l11904; omega
      have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w11887 l11897 w11901 l11904; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w11887 l11897 w11901 l11904; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T37
    ·
      have l11905 := L5 (-1) (s 0 - q) (by clear * - hs11902; omega) (by clear * - m5 hs11902; omega)
      have l11906 := L4 (-1) (s 0 - q - 1) (by clear * - hq1 hs11889; omega) (by clear * - hs11902; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w11887 l11897 w11901 l11906; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w11887 w11888 l11897 l11898 w11901 l11906; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w11887 w11888 l11897 l11898 w11901 l11906; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w11887 l11897 w11901 l11906; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w11887 l11897 w11901 l11906; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w11887 l11897 w11901 l11906; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 k8 p6 p7 p8 p0 g6 g7 w11887 l11897 w11900 w11901 l11905 l11906; omega
      have e7 : v 7 = 1 := by clear * - j0 j6 j7 j8 k8 p6 p7 p8 p0 g6 g7 w11887 l11897 w11900 w11901 l11905 l11906; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w11887 l11897 w11901 l11906; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T37
    ·
      have l11907 := L6 (-1) (s 0 - q) (by clear * - hs11902; omega) (by clear * - hs11902; omega)
      have l11908 := L6 (-1) (s 0 - q - 1) (by clear * - hs11902; omega) (by clear * - hs11902; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w11900 w11901 l11907 l11908; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w11888 l11898 w11900 w11901 l11907 l11908; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w11888 l11898 w11900 w11901 l11907 l11908; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w11900 w11901 l11907 l11908; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w11900 w11901 l11907 l11908; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w11900 w11901 l11907 l11908; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 k5 p1 p2 p3 p4 p5 p6 g1 g2 g6 w11900 w11901 l11907 l11908; omega
      have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w11900 w11901 l11907 l11908; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w11900 w11901 l11907 l11908; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T37
    ·
      have l11909 := L8 (-1) (s 0 - q) (by clear * - hs11902; omega) (by clear * - hq1 hq2; omega)
      have l11910 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs11902; omega) (by clear * - hs11902; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w11900 l11909; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w11888 l11898 w11900 l11909; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w11888 l11898 w11900 l11909; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w11900 l11909; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w11900 l11909; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w11900 l11909; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g6 g7 w11900 w11901 l11909 l11910; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g6 g7 w11900 w11901 l11909 l11910; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w11900 l11909; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T37
    ·
      have l11911 := L8 (-1) (s 0 - q) (by clear * - hs11902; omega) (by clear * - hs11902; omega)
      have l11912 := L8 (-1) (s 0 - q - 1) (by clear * - hs11902; omega) (by clear * - hs11902; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w11900 l11911; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w11888 l11898 w11900 l11911; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w11888 l11898 w11900 l11911; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w11900 l11911; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w11900 l11911; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w11900 l11911; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g6 g7 w11900 l11911; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g6 g7 w11900 l11911; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w11900 l11911; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T37
  ·
    have l11913 := L4 (0) (s 0 + q) (by clear * - hs11889; omega) (by clear * - hs11889; omega)
    have l11914 := L4 (0) (s 0 + q - 1) (by clear * - hs11889; omega) (by clear * - hs11889; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w11887 w11888 l11913 l11914; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k3 k4 p1 p2 p3 p4 g1 g2 w11887 w11888 l11913 l11914; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k3 k4 p1 p2 p3 p4 g1 g2 w11887 w11888 l11913 l11914; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w11887 w11888 l11913 l11914; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w11887 w11888 l11913 l11914; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w11887 w11888 l11913 l11914; omega
    have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w11887 w11888 l11913 l11914; omega
    have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w11887 w11888 l11913 l11914; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w11887 w11888 l11913 l11914; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T37
  ·
    have l11915 := L5 (0) (s 0 + q) (by clear * - hs11889; omega) (by clear * - m5 hs11889; omega)
    have l11916 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs11889; omega) (by clear * - hs11889; omega)
    have A11917 := loc2t (s 5 + q)
    have w11918 := Wc (s 5) (s 5 + q) (by ring)
    have w11919 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11920 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j6 j7 j8 k8 p6 p7 p8 p0 g6 g7 w11887 hs11889 l11915 w11918 A11917; rcases A11917 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11917
    have l11921 := L5 (0) (s 5 + q) (by clear * - hs11920; omega) (by clear * - hs11920; omega)
    have l11922 := L5 (0) (s 5 + q - 1) (by clear * - hs11920; omega) (by clear * - hs11920; omega)
    have A11923 := loc2t (s 1 + q)
    have w11924 := Wc (s 1) (s 1 + q) (by ring)
    have w11925 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11926 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs11889 hs11920; omega
    clear A11923
    have l11927 := L5 (0) (s 1 + q) (by clear * - hs11926; omega) (by clear * - hs11926; omega)
    have l11928 := L5 (0) (s 1 + q - 1) (by clear * - hs11926; omega) (by clear * - hs11926; omega)
    have A11929 := loc2t (s 2 + q)
    have w11930 := Wc (s 2) (s 2 + q) (by ring)
    have w11931 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 hs11920 w11924 l11927 w11930 w11931 A11929; rcases A11929 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11932 := L6 (0) (s 0 + q) (by clear * - hs11889; omega) (by clear * - hs11889; omega)
    have l11933 := L6 (0) (s 0 + q - 1) (by clear * - hs11889; omega) (by clear * - hs11889; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w11887 w11888 l11932 l11933; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 k5 p1 p2 p3 p4 p5 p6 g1 g2 g6 w11887 w11888 l11932 l11933; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 k5 p1 p2 p3 p4 p5 p6 g1 g2 g6 w11887 w11888 l11932 l11933; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w11887 w11888 l11932 l11933; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w11887 w11888 l11932 l11933; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w11887 w11888 l11932 l11933; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 k5 p1 p2 p3 p4 p5 p6 g1 g2 g6 w11887 w11888 l11932 l11933; omega
    have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w11887 w11888 l11932 l11933; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w11887 w11888 l11932 l11933; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T37
  ·
    have l11934 := L8 (0) (s 0 + q) (by clear * - hs11889; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast; omega)
    have l11935 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs11889; omega) (by clear * - hs11889; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w11887 l11934; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g6 g7 w11887 w11888 l11934 l11935; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g6 g7 w11887 w11888 l11934 l11935; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w11887 l11934; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w11887 l11934; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w11887 l11934; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g6 g7 w11887 w11888 l11934 l11935; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g6 g7 w11887 w11888 l11934 l11935; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w11887 l11934; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T37
  ·
    have l11936 := L8 (0) (s 0 + q) (by clear * - hs11889; omega) (by clear * - hs11889; omega)
    have l11937 := L8 (0) (s 0 + q - 1) (by clear * - hs11889; omega) (by clear * - hs11889; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w11887 l11936; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g6 g7 w11887 l11936; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g6 g7 w11887 l11936; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w11887 l11936; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w11887 l11936; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w11887 l11936; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g6 g7 w11887 l11936; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g6 g7 w11887 l11936; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w11887 l11936; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T37
theorem sub11938 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11939 := loc2t (s 0 + q)
  have w11940 := Wc (s 0) (s 0 + q) (by ring)
  have w11941 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs11942 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g6 g7 g8 w11940 w11941 A11939; rcases A11939 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11939
  rcases hs11942 with hs11942 | hs11942 | hs11942
  ·
    have l11943 := L3 (0) (s 0 + q) (by clear * - hs11942; omega) (by clear * - m3 hs11942; omega)
    have l11944 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs11942; omega) (by clear * - hs11942; omega)
    have A11945 := loc2t (s 3 + q)
    have w11946 := Wc (s 3) (s 3 + q) (by ring)
    have w11947 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j4 j5 j7 p1 p2 p3 p4 p5 p7 p0 g1 g2 g4 g5 g7 w11940 w11941 hs11942 l11943 l11944 w11946 w11947 A11945; rcases A11945 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11948 := L4 (0) (s 0 + q) (by clear * - hs11942; omega) (by clear * - m4 hs11942; omega)
    have l11949 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs11942; omega) (by clear * - hs11942; omega)
    have A11950 := loc2t (s 3 + q)
    have w11951 := Wc (s 3) (s 3 + q) (by ring)
    have w11952 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11953 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 j1 j2 j3 j5 j7 j8 p1 p2 p3 p5 p7 p8 p0 g1 g2 g3 g5 g7 g8 w11940 w11941 hs11942 l11948 l11949 w11952 A11950; rcases A11950 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11950
    have l11954 := L8 (0) (s 3 + q) (by clear * - hs11953; omega) (by clear * - hs11953; omega)
    have l11955 := L8 (0) (s 3 + q - 1) (by clear * - hs11953; omega) (by clear * - hs11953; omega)
    have A11956 := loc2t (s 4 + q)
    have w11957 := Wc (s 4) (s 4 + q) (by ring)
    have w11958 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 p3 g1 g2 w11940 hs11942 l11948 w11952 hs11953 l11955 w11957 A11956; rcases A11956 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11959 := L5 (0) (s 0 + q) (by clear * - hs11942; omega) (by clear * - m5 hs11942; omega)
    have l11960 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs11942; omega) (by clear * - hs11942; omega)
    have A11961 := loc2t (s 2 + q)
    have w11962 := Wc (s 2) (s 2 + q) (by ring)
    have w11963 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 j3 j4 j6 j7 j8 p3 p4 p6 p7 p8 p0 g3 g4 g6 g7 g8 w11941 hs11942 l11960 w11962 A11961; rcases A11961 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11964 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11965 := loc2t (s 1 + q)
  have w11966 := Wc (s 1) (s 1 + q) (by ring)
  have w11967 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs11968 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j6 j7 j8 p1 p2 p4 p6 p7 p8 p0 g0 g1 g2 g4 g6 g7 g8 w11966 w11967 A11965; rcases A11965 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11965
  rcases hs11968 with hs11968 | hs11968 | hs11968 | hs11968
  ·
    have l11969 := L3 (0) (s 1 + q) (by clear * - hs11968; omega) (by clear * - hs11968; omega)
    have l11970 := L3 (0) (s 1 + q - 1) (by clear * - hs11968; omega) (by clear * - hs11968; omega)
    have A11971 := loc2t (s 0 + q)
    have w11972 := Wc (s 0) (s 0 + q) (by ring)
    have w11973 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11974 : s 0 + q = (s 3 + 0 * K) := by clear * - m0 m1 m2 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 k3 p2 p3 g1 g2 w11967 hs11968 l11970 w11972 w11973 A11971; rcases A11971 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11971
    have l11975 := L3 (0) (s 0 + q) (by clear * - hs11974; omega) (by clear * - m0 hs11968; omega)
    have l11976 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs11974; omega) (by clear * - hs11974; omega)
    have A11977 := loc2t (s 2 + q)
    have w11978 := Wc (s 2) (s 2 + q) (by ring)
    have w11979 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11980 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m4 m5 m6 j1 j2 j4 j6 j7 j8 p2 p4 p6 p7 p8 p0 g1 g2 g4 g6 g7 g8 w11967 hs11968 l11970 w11973 hs11974 l11976 w11978 w11979 A11977; rcases A11977 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11977
    have l11981 := L8 (0) (s 2 + q) (by clear * - hs11980; omega) (by clear * - hs11980; omega)
    have l11982 := L8 (0) (s 2 + q - 1) (by clear * - hs11980; omega) (by clear * - hs11980; omega)
    have A11983 := loc2t (s 3 + q)
    have w11984 := Wc (s 3) (s 3 + q) (by ring)
    have w11985 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m4 m5 m6 m7 j1 j2 p2 p0 g1 g2 w11967 hs11968 l11970 w11973 hs11974 l11976 hs11980 w11984 A11983; rcases A11983 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11986 := L4 (0) (s 1 + q) (by clear * - hs11968; omega) (by clear * - hs11968; omega)
    have l11987 := L4 (0) (s 1 + q - 1) (by clear * - hs11968; omega) (by clear * - hs11968; omega)
    have A11988 := loc2t (s 5 + q)
    have w11989 := Wc (s 5) (s 5 + q) (by ring)
    have w11990 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11991 : s 5 + q = (s 2 + 1 * K) := by clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j0 j4 j6 j7 j8 k4 p1 p4 p5 p6 p7 p8 p0 g0 g6 g7 g8 w11966 w11967 hs11968 l11986 l11987 w11989 w11990 A11988; rcases A11988 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11988
    have l11992 := L2 (1) (s 5 + q) (by clear * - hs11991; omega) (by clear * - m2 hs11991; omega)
    have l11993 := L1 (1) (s 5 + q - 1) (by clear * - m1 hs11991; omega) (by clear * - hs11991; omega)
    have A11994 := loc2t (s 0 + q)
    have w11995 := Wc (s 0) (s 0 + q) (by ring)
    have w11996 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11997 : s 0 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j0 j3 j4 j6 j7 j8 k3 k4 p1 p3 p4 p6 p7 p8 p0 g6 g7 g8 w11967 hs11968 l11987 w11989 l11992 w11995 w11996 A11994; rcases A11994 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11994
    have l11998 := L4 (0) (s 0 + q) (by clear * - hs11997; omega) (by clear * - hq1 m0 m1 hs11991; omega)
    have l11999 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs11997; omega) (by clear * - hs11997; omega)
    have A12000 := loc2t (s 2 + q)
    have w12001 := Wc (s 2) (s 2 + q) (by ring)
    have w12002 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m3 m5 m6 m7 m8 hlast j0 j3 j6 j7 j8 k3 p1 p3 p6 p7 p8 p0 g6 g7 g8 w11967 hs11968 l11987 w11989 hs11991 l11992 w11996 l11999 w12001 A12000; rcases A12000 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12003 := L5 (0) (s 1 + q) (by clear * - hs11968; omega) (by clear * - m5 hs11968; omega)
    have l12004 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs11968; omega) (by clear * - hs11968; omega)
    have A12005 := loc2t (s 0 + q)
    have w12006 := Wc (s 0) (s 0 + q) (by ring)
    have w12007 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs12008 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m2 m3 m5 m6 m7 m8 hlast j0 j2 j3 j4 j6 j7 j8 k3 k4 p1 p2 p3 p4 p6 p7 p8 p0 g2 g6 g7 g8 w11966 w11967 hs11968 l12003 l12004 w12006 w12007 A12005; rcases A12005 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12005
    have l12009 := L4 (0) (s 0 + q) (by clear * - hs12008; omega) (by clear * - m0 hs11968; omega)
    have l12010 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs12008; omega) (by clear * - hs12008; omega)
    have A12011 := loc2t (s 2 + q)
    have w12012 := Wc (s 2) (s 2 + q) (by ring)
    have w12013 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs12014 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j3 j6 j7 j8 k3 p2 p3 p6 p7 p8 p0 g2 g6 g7 g8 w11966 hs11968 l12003 w12007 l12010 w12012 A12011; rcases A12011 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12011
    have l12015 := L5 (0) (s 2 + q) (by clear * - hs12014; omega) (by clear * - hs12014; omega)
    have l12016 := L5 (0) (s 2 + q - 1) (by clear * - hs12014; omega) (by clear * - hs12014; omega)
    have A12017 := loc2t (s 3 + q)
    have w12018 := Wc (s 3) (s 3 + q) (by ring)
    have w12019 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j2 j6 j7 j8 p2 p3 p6 p7 p8 p0 g2 g6 g7 g8 w11966 l12003 w12007 l12010 hs12014 w12018 w12019 A12017; rcases A12017 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12020 := L8 (0) (s 1 + q) (by clear * - hs11968; omega) (by clear * - hs11968; omega)
    have l12021 := L8 (0) (s 1 + q - 1) (by clear * - hs11968; omega) (by clear * - hs11968; omega)
    have A12022 := loc2t (s 2 + q)
    have w12023 := Wc (s 2) (s 2 + q) (by ring)
    have w12024 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 g1 g2 w11967 hs11968 l12021 w12023 A12022; rcases A12022 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
