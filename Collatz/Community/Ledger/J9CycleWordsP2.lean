import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 2

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
----+-+--, ----+-+-+, ----+-++-, ----+-+++, ----++---, ----++--+, ----++-+-, ----++-++, ----+++--, ----+++-+, ----++++-, ----+++++, ---+-----, ---+----+, ---+---+-, ---+---++, ---+--+--, ---+--+-+, ---+--++-, ---+--+++ of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub329 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A330 := loc2t (s 4 + q)
  have w331 := Wc (s 4) (s 4 + q) (by ring)
  have w332 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs333 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 k5 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g3 g4 g7 g8 w331 w332 A330; rcases A330 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A330
  rcases hs333 with hs333 | hs333
  ·
    have l334 := L5 (0) (s 4 + q) (by clear * - hs333; omega) (by clear * - hs333; omega)
    have l335 := L5 (0) (s 4 + q - 1) (by clear * - hs333; omega) (by clear * - hs333; omega)
    have A336 := loc2t (s 6 + q)
    have w337 := Wc (s 6) (s 6 + q) (by ring)
    have w338 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g7 g8 w332 hs333 l335 w337 w338 A336; rcases A336 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l339 := L2 (1) (s 4 + q) (by clear * - hs333; omega) (by clear * - hs333; omega)
    have l340 := L2 (1) (s 4 + q - 1) (by clear * - hs333; omega) (by clear * - hs333; omega)
    have A341 := loc2t (s 0 + q)
    have w342 := Wc (s 0) (s 0 + q) (by ring)
    have w343 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p4 g1 g2 w332 hs333 l340 w342 A341; rcases A341 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub344 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A345 := loc2t (s 4 + q)
  have w346 := Wc (s 4) (s 4 + q) (by ring)
  have w347 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs348 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j7 p1 p2 p3 p4 p7 p0 g0 g1 g2 g3 g4 g7 w346 w347 A345; rcases A345 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A345
  rcases hs348 with hs348 | hs348 | hs348 | hs348 | hs348 | hs348
  ·
    have l349 := L5 (0) (s 4 + q) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have l350 := L5 (0) (s 4 + q - 1) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have A351 := loc2t (s 8 + q)
    have w352 := Wc (s 8) (s 8 + q) (by ring)
    have w353 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs354 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m6 m7 m8 hlast j0 j1 j2 j3 j8 p1 p2 p3 p4 p0 g0 g1 g2 g3 g8 w346 w347 hs348 l349 l350 w352 w353 A351; rcases A351 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A351
    have l355 := L0 (1) (s 8 + q) (by clear * - hs354; omega) (by clear * - hs354; omega)
    have l356 := L0 (1) (s 8 + q - 1) (by clear * - hs354; omega) (by clear * - hs354; omega)
    have A357 := loc2t (s 1 + q)
    have w358 := Wc (s 1) (s 1 + q) (by ring)
    have w359 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m6 m7 m8 hlast j1 j2 j3 p2 p3 p4 g1 g2 g3 w346 w347 hs348 l349 l350 hs354 w359 A357; rcases A357 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l360 := L6 (0) (s 4 + q) (by clear * - hs348; omega) (by clear * - m6 hs348; omega)
    have l361 := L5 (0) (s 4 + q - 1) (by clear * - m5 hs348; omega) (by clear * - hs348; omega)
    have A362 := loc2t (s 8 + q)
    have w363 := Wc (s 8) (s 8 + q) (by ring)
    have w364 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m6 m7 m8 hlast j0 j1 j2 j3 j5 j7 k5 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g3 g7 w346 w347 hs348 l360 l361 w363 w364 A362; rcases A362 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l365 := L6 (0) (s 4 + q) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have l366 := L6 (0) (s 4 + q - 1) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have A367 := loc2t (s 0 + q)
    have w368 := Wc (s 0) (s 0 + q) (by ring)
    have w369 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 k5 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g6 w347 hs348 l366 w369 A367; rcases A367 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l370 := L7 (0) (s 4 + q) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have l371 := L7 (0) (s 4 + q - 1) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have A372 := loc2t (s 8 + q)
    have w373 := Wc (s 8) (s 8 + q) (by ring)
    have w374 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j1 j2 j3 j6 j7 k7 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g2 g3 g6 w346 w347 hs348 l370 l371 w373 w374 A372; rcases A372 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l375 := L8 (0) (s 4 + q) (by clear * - hs348; omega) (by clear * - m8 hlast hs348; omega)
    have l376 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs348; omega) (by clear * - hs348; omega)
    have A377 := loc2t (s 0 + q)
    have w378 := Wc (s 0) (s 0 + q) (by ring)
    have w379 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs380 : s 0 + q = (s 5 + 0 * K) := by clear * - hA m0 m1 m2 m3 m4 m8 hlast j0 j1 j2 j3 j5 j6 j7 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g6 w346 w347 hs348 l375 l376 w378 w379 A377; rcases A377 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A377
    have l381 := L5 (0) (s 0 + q) (by clear * - hs380; omega) (by clear * - m5 hs380; omega)
    have l382 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs380; omega) (by clear * - hs380; omega)
    have A383 := loc2t (s 1 + q)
    have w384 := Wc (s 1) (s 1 + q) (by ring)
    have w385 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs386 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m8 hlast j1 j2 j3 j6 p1 p2 p3 p4 p6 g1 g2 g3 g6 w347 hs348 l376 w378 hs380 l381 w384 A383; rcases A383 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A383
    have l387 := L5 (0) (s 1 + q) (by clear * - hs386; omega) (by clear * - hs386; omega)
    have l388 := L5 (0) (s 1 + q - 1) (by clear * - hs386; omega) (by clear * - hs386; omega)
    have A389 := loc2t (s 2 + q)
    have w390 := Wc (s 2) (s 2 + q) (by ring)
    have w391 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 j0 j1 j2 j3 j5 j6 j7 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g6 w346 w347 l375 l376 hs380 hs386 w390 w391 A389; rcases A389 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l392 := L2 (1) (s 4 + q) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have l393 := L2 (1) (s 4 + q - 1) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have A394 := loc2t (s 0 + q)
    have w395 := Wc (s 0) (s 0 + q) (by ring)
    have w396 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 m8 hlast j1 j2 j3 p1 p2 p3 g1 g2 g3 hs348 w395 A394; rcases A394 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub397 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A398 := loc2t (s 7 + q)
  have w399 := Wc (s 7) (s 7 + q) (by ring)
  have w400 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs401 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) ∨ ((s 4 + 1 * K) < s 7 + q ∧ s 7 + q < (s 5 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j6 j7 j8 k5 p1 p2 p3 p5 p6 p7 p8 p0 g0 g1 g2 g3 g6 g7 g8 w399 w400 A398; rcases A398 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A398
  rcases hs401 with hs401 | hs401
  ·
    have l402 := L8 (0) (s 7 + q) (by clear * - hs401; omega) (by clear * - hs401; omega)
    have l403 := L8 (0) (s 7 + q - 1) (by clear * - hs401; omega) (by clear * - hs401; omega)
    have A404 := loc2t (s 4 + q)
    have w405 := Wc (s 4) (s 4 + q) (by ring)
    have w406 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs407 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j7 k5 p1 p2 p3 p4 p5 p7 p0 g0 g1 g2 g3 g4 g7 w400 hs401 l403 w405 w406 A404; rcases A404 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A404
    have l408 := L5 (0) (s 4 + q) (by clear * - hs407; omega) (by clear * - hs407; omega)
    have l409 := L5 (0) (s 4 + q - 1) (by clear * - hs407; omega) (by clear * - hs407; omega)
    have A410 := loc2t (s 0 + q)
    have w411 := Wc (s 0) (s 0 + q) (by ring)
    have w412 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m6 m7 j1 j2 j3 p1 p2 p3 p4 g1 g2 g3 hs401 w405 w406 hs407 l408 l409 w411 A410; rcases A410 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l413 := L4 (1) (s 7 + q) (by clear * - hs401; omega) (by clear * - hs401; omega)
    have l414 := L4 (1) (s 7 + q - 1) (by clear * - hs401; omega) (by clear * - hs401; omega)
    have A415 := loc2t (s 0 + q)
    have w416 := Wc (s 0) (s 0 + q) (by ring)
    have w417 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs418 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m7 m8 hlast j0 j5 j6 j7 k5 p5 p6 p7 g6 g7 w399 hs401 l413 w416 w417 A415; rcases A415 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A415
    have l419 := L5 (0) (s 0 + q) (by clear * - hs418; omega) (by clear * - m5 hs418; omega)
    have l420 := L4 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs401; omega) (by clear * - hs418; omega)
    have A421 := loc2t (s 1 + q)
    have w422 := Wc (s 1) (s 1 + q) (by ring)
    have w423 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m7 j0 j1 j5 j6 j8 k5 p1 p5 p6 p8 p0 g1 g6 g8 w399 hs401 l413 hs418 w422 A421; rcases A421 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub424 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A425 := loc2t (s 8 + q)
  have w426 := Wc (s 8) (s 8 + q) (by ring)
  have w427 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs428 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j6 j7 j8 k5 p1 p2 p3 p5 p6 p7 p8 p0 g0 g1 g2 g3 g6 g7 g8 w426 w427 A425; rcases A425 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A425
  rcases hs428 with hs428 | hs428
  ·
    have l429 := L0 (1) (s 8 + q) (by clear * - hs428; omega) (by clear * - hs428; omega)
    have l430 := L0 (1) (s 8 + q - 1) (by clear * - hs428; omega) (by clear * - hs428; omega)
    have A431 := loc2t (s 5 + q)
    have w432 := Wc (s 5) (s 5 + q) (by ring)
    have w433 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs434 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j6 j7 j8 p6 p7 p8 g6 g7 g8 w426 hs428 l429 w432 A431; rcases A431 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A431
    have l435 := L5 (0) (s 5 + q) (by clear * - hs434; omega) (by clear * - hs434; omega)
    have l436 := L5 (0) (s 5 + q - 1) (by clear * - hs434; omega) (by clear * - hs434; omega)
    have A437 := loc2t (s 1 + q)
    have w438 := Wc (s 1) (s 1 + q) (by ring)
    have w439 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m4 m6 m7 m8 hlast j6 j7 j8 p1 p6 p7 p8 g6 g7 g8 w426 hs428 l429 hs434 w439 A437; rcases A437 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l440 := L4 (1) (s 8 + q) (by clear * - hs428; omega) (by clear * - hs428; omega)
    have l441 := L4 (1) (s 8 + q - 1) (by clear * - hs428; omega) (by clear * - hs428; omega)
    have A442 := loc2t (s 0 + q)
    have w443 := Wc (s 0) (s 0 + q) (by ring)
    have w444 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs445 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m8 hlast j0 j5 j6 j7 j8 k5 p5 p6 p7 p8 p0 g6 g7 g8 hs428 w443 w444 A442; rcases A442 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A442
    have l446 := L5 (0) (s 0 + q) (by clear * - hs445; omega) (by clear * - m5 hs445; omega)
    have l447 := L4 (0) (s 0 + q - 1) (by clear * - m8 hlast hs428; omega) (by clear * - hs445; omega)
    have A448 := loc2t (s 1 + q)
    have w449 := Wc (s 1) (s 1 + q) (by ring)
    have w450 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs451 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m5 j1 j6 j7 p1 p6 p7 g1 g6 g7 hs428 w443 hs445 l446 w449 A448; rcases A448 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A448
    have l452 := L5 (0) (s 1 + q) (by clear * - hs451; omega) (by clear * - hs451; omega)
    have l453 := L5 (0) (s 1 + q - 1) (by clear * - hs451; omega) (by clear * - hs451; omega)
    have A454 := loc2t (s 2 + q)
    have w455 := Wc (s 2) (s 2 + q) (by ring)
    have w456 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m8 hlast j0 j1 j2 j5 j6 j7 k5 p1 p2 p5 p6 p7 p0 g1 g2 g6 g7 w426 hs428 l440 hs451 w455 A454; rcases A454 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub457 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A458 := loc2t (s 4 + q)
  have w459 := Wc (s 4) (s 4 + q) (by ring)
  have w460 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs461 : ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 j8 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g2 g3 g4 g6 g7 g8 w459 w460 A458; rcases A458 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A458
  have l462 := L2 (1) (s 4 + q) (by clear * - hs461; omega) (by clear * - hs461; omega)
  have l463 := L2 (1) (s 4 + q - 1) (by clear * - hs461; omega) (by clear * - hs461; omega)
  have A464 := loc2t (s 0 + q)
  have w465 := Wc (s 0) (s 0 + q) (by ring)
  have w466 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 m8 hlast j1 j2 j3 p1 p2 p3 g1 g2 g3 hs461 w465 A464; rcases A464 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub467 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A468 := loc2t (s 4 + q)
  have w469 := Wc (s 4) (s 4 + q) (by ring)
  have w470 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs471 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 p0 g0 g1 g2 g3 g4 g5 g7 w469 w470 A468; rcases A468 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A468
  rcases hs471 with hs471 | hs471 | hs471 | hs471
  ·
    have l472 := L6 (0) (s 4 + q) (by clear * - hs471; omega) (by clear * - hs471; omega)
    have l473 := L6 (0) (s 4 + q - 1) (by clear * - hs471; omega) (by clear * - hs471; omega)
    have A474 := loc2t (s 0 + q)
    have w475 := Wc (s 0) (s 0 + q) (by ring)
    have w476 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 k6 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 w470 hs471 l473 w476 A474; rcases A474 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l477 := L7 (0) (s 4 + q) (by clear * - hs471; omega) (by clear * - hs471; omega)
    have l478 := L7 (0) (s 4 + q - 1) (by clear * - hs471; omega) (by clear * - hs471; omega)
    have A479 := loc2t (s 8 + q)
    have w480 := Wc (s 8) (s 8 + q) (by ring)
    have w481 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs482 : s 8 + q = (s 5 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j1 j2 j3 j4 j5 p1 p2 p3 p4 p5 p8 p0 g0 g1 g2 g3 g4 g5 w469 w470 hs471 l477 l478 w480 w481 A479; rcases A479 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A479
    have l483 := L5 (1) (s 8 + q) (by clear * - hs482; omega) (by clear * - m5 hs482; omega)
    have l484 := L4 (1) (s 8 + q - 1) (by clear * - m4 hs482; omega) (by clear * - hs482; omega)
    have A485 := loc2t (s 0 + q)
    have w486 := Wc (s 0) (s 0 + q) (by ring)
    have w487 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs488 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 j2 j3 j6 j7 k6 k7 p1 p2 p3 p4 p6 p7 g1 g2 g3 w470 l478 hs482 w486 w487 A485; rcases A485 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A485
    have l489 := L6 (0) (s 0 + q) (by clear * - hs488; omega) (by clear * - m6 hs488; omega)
    have l490 := L5 (0) (s 0 + q - 1) (by clear * - m8 hlast hs482; omega) (by clear * - hs488; omega)
    have A491 := loc2t (s 1 + q)
    have w492 := Wc (s 1) (s 1 + q) (by ring)
    have w493 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs494 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m8 hlast j2 j3 p2 p3 p4 g2 g3 w470 hs471 l478 hs482 hs488 w492 A491; rcases A491 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A491
    have l495 := L6 (0) (s 1 + q) (by clear * - hs494; omega) (by clear * - hs494; omega)
    have l496 := L6 (0) (s 1 + q - 1) (by clear * - hs494; omega) (by clear * - hs494; omega)
    have A497 := loc2t (s 2 + q)
    have w498 := Wc (s 2) (s 2 + q) (by ring)
    have w499 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs500 : s 2 + q = (s 7 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m8 hlast j1 j2 j3 p1 p2 p3 p4 g1 g2 g3 w470 l478 hs482 w486 hs488 l489 w498 w499 A497; rcases A497 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A497
    have l501 := L7 (0) (s 2 + q) (by clear * - hs500; omega) (by clear * - m2 m3 hs471; omega)
    have l502 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs494; omega) (by clear * - hs500; omega)
    have A503 := loc2t (s 3 + q)
    have w504 := Wc (s 3) (s 3 + q) (by ring)
    have w505 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs506 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m2 m3 hs471 hs500; omega
    clear A503
    have l507 := L7 (0) (s 3 + q) (by clear * - hs506; omega) (by clear * - hs506; omega)
    have l508 := L7 (0) (s 3 + q - 1) (by clear * - hs506; omega) (by clear * - hs506; omega)
    have A509 := loc2t (s 5 + q)
    have w510 := Wc (s 5) (s 5 + q) (by ring)
    have w511 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m8 hlast j0 j1 j2 j3 j7 k7 p1 p2 p3 p4 p5 p7 p0 g1 g2 g3 w469 w470 l477 l478 w480 hs482 l483 w486 l489 w510 w511 A509; rcases A509 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l512 := L8 (0) (s 4 + q) (by clear * - hs471; omega) (by clear * - m8 hlast hs471; omega)
    have l513 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs471; omega) (by clear * - hs471; omega)
    have A514 := loc2t (s 0 + q)
    have w515 := Wc (s 0) (s 0 + q) (by ring)
    have w516 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs517 : s 0 + q = (s 6 + 0 * K) := by clear * - hA m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 j2 j3 j5 j6 j7 k6 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g5 w469 w470 hs471 l512 l513 w515 w516 A514; rcases A514 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A514
    have l518 := L6 (0) (s 0 + q) (by clear * - hs517; omega) (by clear * - m6 hs517; omega)
    have l519 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs517; omega) (by clear * - hs517; omega)
    have A520 := loc2t (s 1 + q)
    have w521 := Wc (s 1) (s 1 + q) (by ring)
    have w522 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 j2 j3 j5 j6 k6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g3 g5 w469 w470 hs471 l512 l513 hs517 w521 A520; rcases A520 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l523 := L2 (1) (s 4 + q) (by clear * - hs471; omega) (by clear * - hs471; omega)
    have l524 := L2 (1) (s 4 + q - 1) (by clear * - hs471; omega) (by clear * - hs471; omega)
    have A525 := loc2t (s 0 + q)
    have w526 := Wc (s 0) (s 0 + q) (by ring)
    have w527 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p4 g1 g2 w470 hs471 l524 w526 A525; rcases A525 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub528 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A529 := loc2t (s 4 + q)
  have w530 := Wc (s 4) (s 4 + q) (by ring)
  have w531 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs532 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j8 k6 p1 p2 p3 p4 p5 p6 p8 p0 g0 g1 g2 g3 g4 g5 g8 w530 w531 A529; rcases A529 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A529
  rcases hs532 with hs532 | hs532
  ·
    have l533 := L6 (0) (s 4 + q) (by clear * - hs532; omega) (by clear * - hs532; omega)
    have l534 := L6 (0) (s 4 + q - 1) (by clear * - hs532; omega) (by clear * - hs532; omega)
    have A535 := loc2t (s 0 + q)
    have w536 := Wc (s 0) (s 0 + q) (by ring)
    have w537 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 k6 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 w531 hs532 l534 w537 A535; rcases A535 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l538 := L2 (1) (s 4 + q) (by clear * - hs532; omega) (by clear * - hs532; omega)
    have l539 := L2 (1) (s 4 + q - 1) (by clear * - hs532; omega) (by clear * - hs532; omega)
    have A540 := loc2t (s 0 + q)
    have w541 := Wc (s 0) (s 0 + q) (by ring)
    have w542 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p4 g1 g2 w531 hs532 l539 w541 A540; rcases A540 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub543 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A544 := loc2t (s 0 + q)
  have w545 := Wc (s 0) (s 0 + q) (by ring)
  have w546 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs547 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j5 j6 j7 j8 k6 p1 p2 p3 p5 p6 p7 p8 p0 g0 g1 g2 g3 g5 g7 g8 w545 w546 A544; rcases A544 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A544
  rcases hs547 with hs547 | hs547 | hs547 | hs547
  ·
    have l548 := L0 (0) (s 0 + q) (by clear * - hs547; omega) (by clear * - hs547; omega)
    have l549 := L0 (0) (s 0 + q - 1) (by clear * - hs547; omega) (by clear * - hs547; omega)
    have A550 := loc2t (s 3 + q)
    have w551 := Wc (s 3) (s 3 + q) (by ring)
    have w552 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs553 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j6 j7 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g5 g7 w546 hs547 l549 w551 w552 A550; rcases A550 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A550
    have l554 := L3 (0) (s 3 + q) (by clear * - hs547; omega) (by clear * - hs553; omega)
    have l555 := L3 (0) (s 3 + q - 1) (by clear * - hs547; omega) (by clear * - hs553; omega)
    have A556 := loc2t (s 1 + q)
    have w557 := Wc (s 1) (s 1 + q) (by ring)
    have w558 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m4 m5 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 hs547 hs553 w557 A556; rcases A556 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l559 := L1 (0) (s 0 + q) (by clear * - hs547; omega) (by clear * - m1 hs547; omega)
    have l560 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs547; omega)
    have A561 := loc2t (s 3 + q)
    have w562 := Wc (s 3) (s 3 + q) (by ring)
    have w563 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs564 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j6 j7 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g5 g7 w546 hs547 l560 w562 w563 A561; rcases A561 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A561
    have l565 := L3 (0) (s 3 + q) (by clear * - hs564; omega) (by clear * - hs564; omega)
    have l566 := L3 (0) (s 3 + q - 1) (by clear * - hs564; omega) (by clear * - hs564; omega)
    have A567 := loc2t (s 1 + q)
    have w568 := Wc (s 1) (s 1 + q) (by ring)
    have w569 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m4 m5 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 hs547 hs564 w568 A567; rcases A567 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l570 := L6 (0) (s 0 + q) (by clear * - hs547; omega) (by clear * - m6 hs547; omega)
    have l571 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs547; omega) (by clear * - hs547; omega)
    have A572 := loc2t (s 1 + q)
    have w573 := Wc (s 1) (s 1 + q) (by ring)
    have w574 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs575 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j7 j8 p1 p7 p8 g1 g7 g8 w545 hs547 l570 w573 A572; rcases A572 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A572
    have l576 := L6 (0) (s 1 + q) (by clear * - hs575; omega) (by clear * - hs575; omega)
    have l577 := L6 (0) (s 1 + q - 1) (by clear * - hs575; omega) (by clear * - hs575; omega)
    have A578 := loc2t (s 2 + q)
    have w579 := Wc (s 2) (s 2 + q) (by ring)
    have w580 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j1 j2 j7 j8 p1 p2 p7 p8 g1 g2 g7 g8 w545 hs547 l570 hs575 w579 A578; rcases A578 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l581 := L8 (0) (s 0 + q) (by clear * - hs547; omega) (by clear * - hs547; omega)
    have l582 := L8 (0) (s 0 + q - 1) (by clear * - hs547; omega) (by clear * - hs547; omega)
    have A583 := loc2t (s 1 + q)
    have w584 := Wc (s 1) (s 1 + q) (by ring)
    have w585 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 p1 p0 g0 g1 hs547 w584 A583; rcases A583 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub586 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A587 := loc2t (s 4 + q)
  have w588 := Wc (s 4) (s 4 + q) (by ring)
  have w589 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs590 : ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g3 g4 g5 g7 g8 w588 w589 A587; rcases A587 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A587
  have l591 := L2 (1) (s 4 + q) (by clear * - hs590; omega) (by clear * - hs590; omega)
  have l592 := L2 (1) (s 4 + q - 1) (by clear * - hs590; omega) (by clear * - hs590; omega)
  have A593 := loc2t (s 0 + q)
  have w594 := Wc (s 0) (s 0 + q) (by ring)
  have w595 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 m8 hlast j1 j2 j3 p1 p2 p3 g1 g2 g3 hs590 w594 A593; rcases A593 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub596 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A597 := loc2t (s 4 + q)
  have w598 := Wc (s 4) (s 4 + q) (by ring)
  have w599 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs600 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 k7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 w598 w599 A597; rcases A597 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A597
  rcases hs600 with hs600 | hs600
  ·
    have l601 := L7 (0) (s 4 + q) (by clear * - hs600; omega) (by clear * - hs600; omega)
    have l602 := L7 (0) (s 4 + q - 1) (by clear * - hs600; omega) (by clear * - hs600; omega)
    have A603 := loc2t (s 0 + q)
    have w604 := Wc (s 0) (s 0 + q) (by ring)
    have w605 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 k7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g3 g4 g5 g6 w599 hs600 l602 w605 A603; rcases A603 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l606 := L2 (1) (s 4 + q) (by clear * - hs600; omega) (by clear * - hs600; omega)
    have l607 := L2 (1) (s 4 + q - 1) (by clear * - hs600; omega) (by clear * - hs600; omega)
    have A608 := loc2t (s 0 + q)
    have w609 := Wc (s 0) (s 0 + q) (by ring)
    have w610 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p4 g1 g2 w599 hs600 l607 w609 A608; rcases A608 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub611 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A612 := loc2t (s 4 + q)
  have w613 := Wc (s 4) (s 4 + q) (by ring)
  have w614 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs615 : ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 g7 w613 w614 A612; rcases A612 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A612
  have l616 := L2 (1) (s 4 + q) (by clear * - hs615; omega) (by clear * - hs615; omega)
  have l617 := L2 (1) (s 4 + q - 1) (by clear * - hs615; omega) (by clear * - hs615; omega)
  have A618 := loc2t (s 0 + q)
  have w619 := Wc (s 0) (s 0 + q) (by ring)
  have w620 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p4 g1 g2 w614 hs615 l617 w619 A618; rcases A618 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub621 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A622 := loc2t (s 0 + q)
  have w623 := Wc (s 0) (s 0 + q) (by ring)
  have w624 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k3 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g5 g6 g7 g8 w623 w624 A622; rcases A622 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub625 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A626 := loc2t (s 3 + q)
  have w627 := Wc (s 3) (s 3 + q) (by ring)
  have w628 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g1 g2 g4 g5 g6 g7 g8 w627 w628 A626; rcases A626 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub629 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A630 := loc2t (s 3 + q)
  have w631 := Wc (s 3) (s 3 + q) (by ring)
  have w632 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs633 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 g7 w631 w632 A630; rcases A630 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A630
  rcases hs633 with hs633 | hs633 | hs633
  ·
    have l634 := L4 (0) (s 3 + q) (by clear * - hs633; omega) (by clear * - hs633; omega)
    have l635 := L4 (0) (s 3 + q - 1) (by clear * - hs633; omega) (by clear * - hs633; omega)
    have A636 := loc2t (s 7 + q)
    have w637 := Wc (s 7) (s 7 + q) (by ring)
    have w638 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs639 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m5 m6 m7 m8 hlast j1 j2 j3 j5 j6 j7 j8 p1 p2 p3 p5 p6 p7 p8 g1 g2 g3 g5 g6 g7 g8 w632 hs633 l635 w637 A636; rcases A636 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A636
    have l640 := L7 (0) (s 7 + q) (by clear * - hs639; omega) (by clear * - hs639; omega)
    have l641 := L7 (0) (s 7 + q - 1) (by clear * - hs639; omega) (by clear * - hs639; omega)
    have A642 := loc2t (s 0 + q)
    have w643 := Wc (s 0) (s 0 + q) (by ring)
    have w644 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m6 m8 hlast j0 j1 j2 p1 p2 p3 g0 g1 g2 w631 w632 hs633 l634 l635 hs639 w644 A642; rcases A642 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l645 := L8 (0) (s 3 + q) (by clear * - hs633; omega) (by clear * - m8 hlast hs633; omega)
    have l646 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs633; omega) (by clear * - hs633; omega)
    have A647 := loc2t (s 8 + q)
    have w648 := Wc (s 8) (s 8 + q) (by ring)
    have w649 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 p3 p8 p0 g0 g1 g2 w632 hs633 l646 w648 w649 A647; rcases A647 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l650 := L1 (1) (s 3 + q) (by clear * - hs633; omega) (by clear * - hs633; omega)
    have l651 := L1 (1) (s 3 + q - 1) (by clear * - hs633; omega) (by clear * - hs633; omega)
    have A652 := loc2t (s 0 + q)
    have w653 := Wc (s 0) (s 0 + q) (by ring)
    have w654 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs633 w654 A652; rcases A652 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub655 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A656 := loc2t (s 3 + q)
  have w657 := Wc (s 3) (s 3 + q) (by ring)
  have w658 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs659 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j8 p1 p2 p3 p4 p5 p6 p8 p0 g0 g1 g2 g3 g4 g5 g6 g8 w657 w658 A656; rcases A656 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A656
  rcases hs659 with hs659 | hs659 | hs659
  ·
    have l660 := L4 (0) (s 3 + q) (by clear * - hs659; omega) (by clear * - hs659; omega)
    have l661 := L4 (0) (s 3 + q - 1) (by clear * - hs659; omega) (by clear * - hs659; omega)
    have A662 := loc2t (s 6 + q)
    have w663 := Wc (s 6) (s 6 + q) (by ring)
    have w664 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs665 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j6 j8 p1 p2 p3 p4 p5 p6 p8 p0 g0 g1 g2 g4 g5 g6 g8 w658 hs659 l661 w663 A662; rcases A662 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A662
    have l666 := L6 (0) (s 6 + q) (by clear * - hs665; omega) (by clear * - hs665; omega)
    have l667 := L6 (0) (s 6 + q - 1) (by clear * - hs665; omega) (by clear * - hs665; omega)
    have A668 := loc2t (s 0 + q)
    have w669 := Wc (s 0) (s 0 + q) (by ring)
    have w670 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m7 m8 hlast j0 j1 j2 p1 p2 p3 g0 g1 g2 w657 w658 hs659 l660 l661 hs665 w670 A668; rcases A668 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l671 := L7 (0) (s 3 + q) (by clear * - hs659; omega) (by clear * - m7 hs659; omega)
    have l672 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs659; omega) (by clear * - hs659; omega)
    have A673 := loc2t (s 7 + q)
    have w674 := Wc (s 7) (s 7 + q) (by ring)
    have w675 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m0 m1 m2 m7 m8 hlast j0 j1 j2 j4 j5 j8 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g4 g5 g8 w658 hs659 l672 w674 w675 A673; rcases A673 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l676 := L1 (1) (s 3 + q) (by clear * - hs659; omega) (by clear * - hs659; omega)
    have l677 := L1 (1) (s 3 + q - 1) (by clear * - hs659; omega) (by clear * - hs659; omega)
    have A678 := loc2t (s 0 + q)
    have w679 := Wc (s 0) (s 0 + q) (by ring)
    have w680 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs659 w680 A678; rcases A678 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub681 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A682 := loc2t (s 3 + q)
  have w683 := Wc (s 3) (s 3 + q) (by ring)
  have w684 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs685 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p0 g0 g1 g2 g3 g4 g5 g6 w683 w684 A682; rcases A682 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A682
  rcases hs685 with hs685 | hs685 | hs685 | hs685 | hs685
  ·
    have l686 := L4 (0) (s 3 + q) (by clear * - hs685; omega) (by clear * - hs685; omega)
    have l687 := L4 (0) (s 3 + q - 1) (by clear * - hs685; omega) (by clear * - hs685; omega)
    have A688 := loc2t (s 6 + q)
    have w689 := Wc (s 6) (s 6 + q) (by ring)
    have w690 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs691 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j6 j7 p1 p2 p3 p5 p6 p7 p0 g0 g1 g2 g3 g5 g6 g7 w684 hs685 l687 w689 A688; rcases A688 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A688
    have l692 := L6 (0) (s 6 + q) (by clear * - hs691; omega) (by clear * - hs691; omega)
    have l693 := L6 (0) (s 6 + q - 1) (by clear * - hs691; omega) (by clear * - hs691; omega)
    have A694 := loc2t (s 0 + q)
    have w695 := Wc (s 0) (s 0 + q) (by ring)
    have w696 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m7 m8 hlast j0 j1 j2 p1 p2 p3 g0 g1 g2 w683 w684 hs685 l686 l687 hs691 w696 A694; rcases A694 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l697 := L7 (0) (s 3 + q) (by clear * - hs685; omega) (by clear * - m7 hs685; omega)
    have l698 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs685; omega) (by clear * - hs685; omega)
    have A699 := loc2t (s 7 + q)
    have w700 := Wc (s 7) (s 7 + q) (by ring)
    have w701 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m0 m1 m2 m7 m8 hlast j0 j1 j2 j4 j5 j6 p1 p2 p4 p5 p6 p7 p0 g0 g1 g2 g4 g5 g6 w683 hs685 l697 w700 w701 A699; rcases A699 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l702 := L7 (0) (s 3 + q) (by clear * - hs685; omega) (by clear * - hs685; omega)
    have l703 := L7 (0) (s 3 + q - 1) (by clear * - hs685; omega) (by clear * - hs685; omega)
    have A704 := loc2t (s 6 + q)
    have w705 := Wc (s 6) (s 6 + q) (by ring)
    have w706 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j1 j2 j4 j5 j6 k1 p1 p2 p3 p4 p5 p6 p0 g1 g2 g4 g5 g6 w683 w684 hs685 l702 l703 w705 A704; rcases A704 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l707 := L8 (0) (s 3 + q) (by clear * - hs685; omega) (by clear * - m8 hlast hs685; omega)
    have l708 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs685; omega) (by clear * - hs685; omega)
    have A709 := loc2t (s 7 + q)
    have w710 := Wc (s 7) (s 7 + q) (by ring)
    have w711 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs712 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j7 p1 p2 p3 p0 g0 g1 g2 g7 w684 hs685 l708 w711 A709; rcases A709 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A709
    have l713 := L2 (1) (s 7 + q) (by clear * - hs712; omega) (by clear * - hs712; omega)
    have l714 := L2 (1) (s 7 + q - 1) (by clear * - hs712; omega) (by clear * - hs712; omega)
    have A715 := loc2t (s 8 + q)
    have w716 := Wc (s 8) (s 8 + q) (by ring)
    have w717 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 p0 g0 g1 g2 hs685 hs712 w716 A715; rcases A715 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l718 := L1 (1) (s 3 + q) (by clear * - hs685; omega) (by clear * - hs685; omega)
    have l719 := L1 (1) (s 3 + q - 1) (by clear * - hs685; omega) (by clear * - hs685; omega)
    have A720 := loc2t (s 0 + q)
    have w721 := Wc (s 0) (s 0 + q) (by ring)
    have w722 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 p1 p3 g0 g1 w684 hs685 l719 w722 A720; rcases A720 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub723 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A724 := loc2t (s 3 + q)
  have w725 := Wc (s 3) (s 3 + q) (by ring)
  have w726 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs727 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 6 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g3 g4 g5 g7 g8 w725 w726 A724; rcases A724 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A724
  rcases hs727 with hs727 | hs727 | hs727
  ·
    have l728 := L4 (0) (s 3 + q) (by clear * - hs727; omega) (by clear * - hs727; omega)
    have l729 := L4 (0) (s 3 + q - 1) (by clear * - hs727; omega) (by clear * - hs727; omega)
    have A730 := loc2t (s 6 + q)
    have w731 := Wc (s 6) (s 6 + q) (by ring)
    have w732 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j7 j8 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g1 g2 g5 g7 g8 w726 hs727 l729 w731 w732 A730; rcases A730 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l733 := L6 (0) (s 3 + q) (by clear * - hs727; omega) (by clear * - m6 hs727; omega)
    have l734 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs727; omega) (by clear * - hs727; omega)
    have A735 := loc2t (s 0 + q)
    have w736 := Wc (s 0) (s 0 + q) (by ring)
    have w737 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m6 m7 m8 hlast j0 j1 j2 j4 j5 j7 j8 k4 k5 p1 p2 p3 p4 p5 p7 p8 p0 g1 g2 g7 g8 w725 w726 hs727 l733 l734 w737 A735; rcases A735 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l738 := L1 (1) (s 3 + q) (by clear * - hs727; omega) (by clear * - hs727; omega)
    have l739 := L1 (1) (s 3 + q - 1) (by clear * - hs727; omega) (by clear * - hs727; omega)
    have A740 := loc2t (s 0 + q)
    have w741 := Wc (s 0) (s 0 + q) (by ring)
    have w742 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs727 w742 A740; rcases A740 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub743 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A744 := loc2t (s 3 + q)
  have w745 := Wc (s 3) (s 3 + q) (by ring)
  have w746 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs747 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 p0 g0 g1 g2 g3 g4 g5 g7 w745 w746 A744; rcases A744 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A744
  rcases hs747 with hs747 | hs747 | hs747 | hs747 | hs747 | hs747
  ·
    have l748 := L4 (0) (s 3 + q) (by clear * - hs747; omega) (by clear * - hs747; omega)
    have l749 := L4 (0) (s 3 + q - 1) (by clear * - hs747; omega) (by clear * - hs747; omega)
    have A750 := loc2t (s 8 + q)
    have w751 := Wc (s 8) (s 8 + q) (by ring)
    have w752 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs753 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by clear * - hA m0 m1 m2 m5 m6 m7 m8 hlast j0 j1 j2 j8 p1 p2 p3 p0 g0 g1 g2 g8 w745 w746 hs747 l748 l749 w751 w752 A750; rcases A750 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A750
    have l754 := L0 (1) (s 8 + q) (by clear * - hs753; omega) (by clear * - hs753; omega)
    have l755 := L0 (1) (s 8 + q - 1) (by clear * - hs753; omega) (by clear * - hs753; omega)
    have A756 := loc2t (s 5 + q)
    have w757 := Wc (s 5) (s 5 + q) (by ring)
    have w758 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 p3 p5 p0 g0 g1 g2 w746 hs747 l749 hs753 w758 A756; rcases A756 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l759 := L6 (0) (s 3 + q) (by clear * - hs747; omega) (by clear * - m6 hs747; omega)
    have l760 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs747; omega) (by clear * - hs747; omega)
    have A761 := loc2u (s 6 - q)
    have w762 := Wc (s 6 - q) (s 6) (by ring)
    have w763 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs764 : s 6 - q = (s 3 + 0 * K) := by clear * - hs747; omega
    clear A761
    have l765 := L3 (0) (s 6 - q) (by clear * - hs747; omega) (by clear * - m3 hs747; omega)
    have l766 := L2 (0) (s 6 - q - 1) (by clear * - m2 hs747; omega) (by clear * - hs747; omega)
    have A767 := loc2u (s 8 - q)
    have w768 := Wc (s 8 - q) (s 8) (by ring)
    have w769 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs770 : ((s 3 + 0 * K) < s 8 - q ∧ s 8 - q < (s 4 + 0 * K)) ∨ ((s 6 + 0 * K) < s 8 - q ∧ s 8 - q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m5 m6 m7 m8 hlast j0 j1 j2 j5 j7 j8 k5 k7 p1 p2 p3 p5 p7 p8 p0 g0 g1 g2 g8 w746 hs747 l760 w768 w769 A767; rcases A767 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A767
    rcases hs770 with hs770 | hs770
    ·
      have l771 := L3 (0) (s 8 - q) (by clear * - hs770; omega) (by clear * - hs770; omega)
      have l772 := L3 (0) (s 8 - q - 1) (by clear * - hs770; omega) (by clear * - hs770; omega)
      have A773 := loc2t (s 6 + q)
      have w774 := Wc (s 6) (s 6 + q) (by ring)
      have w775 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (clear * - hq1 m0 m1 m2 m4 m5 m8 hlast j0 j1 j2 j4 j5 j7 p1 p2 p4 p5 p6 p7 p8 p0 g0 g1 g2 g4 g5 g7 hs747 w769 hs770 l772 w774 w775 A773; rcases A773 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l776 := L6 (0) (s 8 - q) (by clear * - hs770; omega) (by clear * - hs770; omega)
      have l777 := L6 (0) (s 8 - q - 1) (by clear * - hs770; omega) (by clear * - hs770; omega)
      have A778 := loc2t (s 5 + q)
      have w779 := Wc (s 5) (s 5 + q) (by ring)
      have w780 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 j2 j7 k7 p1 p2 p3 p7 p0 g0 g1 g2 w746 hs747 l760 w768 hs770 l776 w779 A778; rcases A778 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l781 := L6 (0) (s 3 + q) (by clear * - hs747; omega) (by clear * - hs747; omega)
    have l782 := L6 (0) (s 3 + q - 1) (by clear * - hs747; omega) (by clear * - hs747; omega)
    have A783 := loc2t (s 8 + q)
    have w784 := Wc (s 8) (s 8 + q) (by ring)
    have w785 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j2 j4 j5 j7 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g4 g5 g7 w745 w746 hs747 l781 l782 w784 w785 A783; rcases A783 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l786 := L7 (0) (s 3 + q) (by clear * - hs747; omega) (by clear * - hs747; omega)
    have l787 := L7 (0) (s 3 + q - 1) (by clear * - hs747; omega) (by clear * - hs747; omega)
    have A788 := loc2t (s 6 + q)
    have w789 := Wc (s 6) (s 6 + q) (by ring)
    have w790 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j1 j2 j4 j5 j7 p1 p2 p4 p5 p6 p7 p0 g0 g1 g2 g4 g5 g7 w745 hs747 l786 w789 w790 A788; rcases A788 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l791 := L8 (0) (s 3 + q) (by clear * - hs747; omega) (by clear * - m8 hlast hs747; omega)
    have l792 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs747; omega) (by clear * - hs747; omega)
    have A793 := loc2t (s 8 + q)
    have w794 := Wc (s 8) (s 8 + q) (by ring)
    have w795 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 p3 p8 p0 g0 g1 g2 w746 hs747 l792 w794 w795 A793; rcases A793 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l796 := L1 (1) (s 3 + q) (by clear * - hs747; omega) (by clear * - hs747; omega)
    have l797 := L1 (1) (s 3 + q - 1) (by clear * - hs747; omega) (by clear * - hs747; omega)
    have A798 := loc2t (s 0 + q)
    have w799 := Wc (s 0) (s 0 + q) (by ring)
    have w800 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs747 w800 A798; rcases A798 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub801 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A802 := loc2t (s 7 + q)
  have w803 := Wc (s 7) (s 7 + q) (by ring)
  have w804 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs805 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) ∨ s 7 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) ∨ ((s 4 + 1 * K) < s 7 + q ∧ s 7 + q < (s 5 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j6 j7 j8 p1 p2 p4 p6 p7 p8 p0 g0 g1 g2 g4 g6 g7 g8 w803 w804 A802; rcases A802 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A802
  rcases hs805 with hs805 | hs805 | hs805 | hs805
  ·
    have l806 := L8 (0) (s 7 + q) (by clear * - hs805; omega) (by clear * - hs805; omega)
    have l807 := L8 (0) (s 7 + q - 1) (by clear * - hs805; omega) (by clear * - hs805; omega)
    have A808 := loc2t (s 5 + q)
    have w809 := Wc (s 5) (s 5 + q) (by ring)
    have w810 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs811 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j6 j7 p6 p7 g6 g7 w803 hs805 l806 w809 A808; rcases A808 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A808
    have l812 := L5 (0) (s 5 + q) (by clear * - hs811; omega) (by clear * - hs811; omega)
    have l813 := L5 (0) (s 5 + q - 1) (by clear * - hs811; omega) (by clear * - hs811; omega)
    have A814 := loc2t (s 0 + q)
    have w815 := Wc (s 0) (s 0 + q) (by ring)
    have w816 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m4 m6 m7 j6 j7 p6 p7 p0 g6 g7 w803 hs805 l806 hs811 w816 A814; rcases A814 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l817 := L3 (1) (s 7 + q) (by clear * - hs805; omega) (by clear * - m3 hs805; omega)
    have l818 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs805; omega) (by clear * - hs805; omega)
    have A819 := loc2t (s 0 + q)
    have w820 := Wc (s 0) (s 0 + q) (by ring)
    have w821 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs822 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m7 m8 hlast j0 j1 j2 j4 j5 j6 k4 k5 p1 p2 p4 p5 p6 p7 g1 g2 g6 w804 hs805 l818 w820 w821 A819; rcases A819 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A819
    have l823 := L4 (0) (s 0 + q) (by clear * - hs822; omega) (by clear * - m4 hs822; omega)
    have l824 := L3 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs805; omega) (by clear * - hs822; omega)
    have A825 := loc2t (s 1 + q)
    have w826 := Wc (s 1) (s 1 + q) (by ring)
    have w827 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m7 m8 hlast j0 j1 j2 j4 j6 j8 k4 p1 p2 p4 p6 p7 p8 p0 g1 g2 g6 g8 w803 w804 hs805 l817 l818 hs822 w826 w827 A825; rcases A825 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l828 := L3 (1) (s 7 + q) (by clear * - hs805; omega) (by clear * - hs805; omega)
    have l829 := L3 (1) (s 7 + q - 1) (by clear * - hs805; omega) (by clear * - hs805; omega)
    have A830 := loc2t (s 2 + q)
    have w831 := Wc (s 2) (s 2 + q) (by ring)
    have w832 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs833 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m4 m7 m8 hlast j0 j1 j2 j4 j8 k4 p1 p2 p4 p7 p8 p0 g0 g1 g2 g8 w803 w804 hs805 l828 l829 w831 w832 A830; rcases A830 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A830
    have l834 := L5 (0) (s 2 + q) (by clear * - hs833; omega) (by clear * - hs833; omega)
    have l835 := L5 (0) (s 2 + q - 1) (by clear * - hs833; omega) (by clear * - hs833; omega)
    have A836 := loc2t (s 0 + q)
    have w837 := Wc (s 0) (s 0 + q) (by ring)
    have w838 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs839 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m7 m8 hlast j0 j1 j2 j4 j5 j8 k4 k5 p1 p2 p4 p5 p8 p0 g1 g2 g8 w803 hs805 l828 w831 l834 w837 w838 A836; rcases A836 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A836
    have l840 := L4 (0) (s 0 + q) (by clear * - hs839; omega) (by clear * - m4 hs839; omega)
    have l841 := L3 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs805; omega) (by clear * - hs839; omega)
    have A842 := loc2t (s 1 + q)
    have w843 := Wc (s 1) (s 1 + q) (by ring)
    have w844 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs845 : s 1 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 j0 j1 j2 j4 j5 j8 k4 k5 p1 p2 p4 p5 p8 p0 g1 g2 g8 w803 hs805 l828 w831 hs833 l834 hs839 w843 w844 A842; rcases A842 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A842
    have l846 := L5 (0) (s 1 + q) (by clear * - hs845; omega) (by clear * - m1 hs833; omega)
    have l847 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs839; omega) (by clear * - hs845; omega)
    have A848 := loc2t (s 3 + q)
    have w849 := Wc (s 3) (s 3 + q) (by ring)
    have w850 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs851 : s 3 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m2 j0 j1 j2 j4 j5 j8 k4 k5 p1 p2 p3 p4 p5 p8 p0 g1 g2 g8 w803 hs805 l828 w831 hs833 l834 hs839 w849 w850 A848; rcases A848 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A848
    have l852 := L6 (0) (s 3 + q) (by clear * - hs851; omega) (by clear * - hq1 hs805; omega)
    have l853 := L5 (0) (s 3 + q - 1) (by clear * - m2 hs833; omega) (by clear * - hs851; omega)
    have A854 := loc2t (s 4 + q)
    have w855 := Wc (s 4) (s 4 + q) (by ring)
    have w856 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m7 j0 j1 j2 j4 j5 j8 k4 k5 p1 p2 p4 p5 p8 p0 g1 g2 g8 w803 hs805 l828 w831 l834 hs839 w855 w856 A854; rcases A854 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l857 := L4 (1) (s 7 + q) (by clear * - hs805; omega) (by clear * - hs805; omega)
    have l858 := L4 (1) (s 7 + q - 1) (by clear * - hs805; omega) (by clear * - hs805; omega)
    have A859 := loc2t (s 0 + q)
    have w860 := Wc (s 0) (s 0 + q) (by ring)
    have w861 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs862 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m7 m8 hlast j0 j5 j6 j7 k5 p5 p6 p7 g6 g7 w803 hs805 l857 w860 w861 A859; rcases A859 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A859
    have l863 := L5 (0) (s 0 + q) (by clear * - hs862; omega) (by clear * - m5 hs862; omega)
    have l864 := L4 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs805; omega) (by clear * - hs862; omega)
    have A865 := loc2t (s 1 + q)
    have w866 := Wc (s 1) (s 1 + q) (by ring)
    have w867 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m7 j0 j1 j5 j6 j8 k5 p1 p5 p6 p8 p0 g1 g6 g8 w803 hs805 l857 hs862 w866 A865; rcases A865 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub868 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A869 := loc2t (s 8 + q)
  have w870 := Wc (s 8) (s 8 + q) (by ring)
  have w871 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs872 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) ∨ ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j6 j7 j8 p1 p2 p4 p6 p7 p8 p0 g0 g1 g2 g4 g6 g7 g8 w870 w871 A869; rcases A869 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A869
  rcases hs872 with hs872 | hs872 | hs872 | hs872
  ·
    have l873 := L0 (1) (s 8 + q) (by clear * - hs872; omega) (by clear * - hs872; omega)
    have l874 := L0 (1) (s 8 + q - 1) (by clear * - hs872; omega) (by clear * - hs872; omega)
    have A875 := loc2t (s 5 + q)
    have w876 := Wc (s 5) (s 5 + q) (by ring)
    have w877 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs878 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j6 j7 j8 p6 p7 p8 g6 g7 g8 w870 hs872 l873 w876 A875; rcases A875 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A875
    have l879 := L5 (0) (s 5 + q) (by clear * - hs878; omega) (by clear * - hs878; omega)
    have l880 := L5 (0) (s 5 + q - 1) (by clear * - hs878; omega) (by clear * - hs878; omega)
    have A881 := loc2t (s 1 + q)
    have w882 := Wc (s 1) (s 1 + q) (by ring)
    have w883 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m4 m6 m7 m8 hlast j0 j1 j6 j7 j8 k1 p1 p6 p7 p8 p0 g6 g7 g8 w870 hs872 l873 hs878 w882 A881; rcases A881 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l884 := L3 (1) (s 8 + q) (by clear * - hs872; omega) (by clear * - m3 hs872; omega)
    have l885 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs872; omega) (by clear * - hs872; omega)
    have A886 := loc2t (s 0 + q)
    have w887 := Wc (s 0) (s 0 + q) (by ring)
    have w888 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs889 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m8 hlast j0 j1 j2 j4 j5 j6 j7 k4 k5 p1 p2 p4 p5 p6 p7 p8 g1 g2 g6 g7 w871 hs872 l885 w887 w888 A886; rcases A886 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A886
    have l890 := L4 (0) (s 0 + q) (by clear * - hs889; omega) (by clear * - m4 hs889; omega)
    have l891 := L3 (0) (s 0 + q - 1) (by clear * - m8 hlast hs872; omega) (by clear * - hs889; omega)
    have A892 := loc2t (s 1 + q)
    have w893 := Wc (s 1) (s 1 + q) (by ring)
    have w894 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs895 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m8 hlast j0 j1 j2 j5 j6 j7 k5 p1 p2 p5 p6 p7 p8 p0 g1 g2 g6 g7 w870 w871 hs872 l884 l885 w887 l890 w893 w894 A892; rcases A892 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A892
    have l896 := L4 (0) (s 1 + q) (by clear * - hs895; omega) (by clear * - hs895; omega)
    have l897 := L4 (0) (s 1 + q - 1) (by clear * - hs895; omega) (by clear * - hs895; omega)
    have A898 := loc2t (s 2 + q)
    have w899 := Wc (s 2) (s 2 + q) (by ring)
    have w900 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs901 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m8 hlast j1 j2 j6 j7 p1 p2 p6 p7 p8 g1 g2 g6 g7 w871 hs872 l885 w887 l890 hs895 w899 w900 A898; rcases A898 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A898
    have l902 := L7 (0) (s 2 + q) (by clear * - hs901; omega) (by clear * - hs901; omega)
    have l903 := L7 (0) (s 2 + q - 1) (by clear * - hs901; omega) (by clear * - hs901; omega)
    have A904 := loc2t (s 3 + q)
    have w905 := Wc (s 3) (s 3 + q) (by ring)
    have w906 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m5 m6 j0 j1 j2 j5 j6 j7 k5 p1 p2 p3 p5 p6 p7 p0 g1 g2 g6 g7 w870 hs872 l884 w887 hs889 l890 hs895 hs901 w905 w906 A904; rcases A904 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l907 := L3 (1) (s 8 + q) (by clear * - hs872; omega) (by clear * - hs872; omega)
    have l908 := L3 (1) (s 8 + q - 1) (by clear * - hs872; omega) (by clear * - hs872; omega)
    have A909 := loc2t (s 0 + q)
    have w910 := Wc (s 0) (s 0 + q) (by ring)
    have w911 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs912 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m8 hlast j0 j4 j5 j6 j7 j8 k4 k5 p4 p5 p6 p7 p8 p0 g4 g6 g7 g8 w871 hs872 l908 w910 w911 A909; rcases A909 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A909
    have l913 := L4 (0) (s 0 + q) (by clear * - hs912; omega) (by clear * - m4 hs912; omega)
    have l914 := L3 (0) (s 0 + q - 1) (by clear * - m8 hlast hs872; omega) (by clear * - hs912; omega)
    have A915 := loc2t (s 3 + q)
    have w916 := Wc (s 3) (s 3 + q) (by ring)
    have w917 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs918 : s 3 + q = (s 7 + 0 * K) := by clear * - hq1 m0 m1 m2 m4 m8 hlast j1 j2 j4 j7 j8 p1 p2 p3 p4 p7 p8 g1 g2 g4 g7 g8 w870 hs872 l907 w910 l913 w916 w917 A915; rcases A915 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A915
    have l919 := L7 (0) (s 3 + q) (by clear * - hs918; omega) (by clear * - hq1 hs872; omega)
    have l920 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs918; omega) (by clear * - hs918; omega)
    have A921 := loc2t (s 1 + q)
    have w922 := Wc (s 1) (s 1 + q) (by ring)
    have w923 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs924 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m4 m5 m6 m8 hlast j0 j1 j2 j5 j6 k5 p1 p2 p3 p5 p6 g1 g2 g6 hs872 w910 w911 l913 l914 w916 w917 l919 l920 w922 w923 A921; rcases A921 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A921
    have l925 := L4 (0) (s 1 + q) (by clear * - hs924; omega) (by clear * - hs924; omega)
    have l926 := L4 (0) (s 1 + q - 1) (by clear * - hs924; omega) (by clear * - hs924; omega)
    have A927 := loc2t (s 4 + q)
    have w928 := Wc (s 4) (s 4 + q) (by ring)
    have w929 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 j0 j1 j2 j5 j6 k5 p1 p2 p3 p4 p5 p6 p0 g1 g2 g6 w870 hs872 l907 hs912 w917 hs918 l920 hs924 w928 w929 A927; rcases A927 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l930 := L4 (1) (s 8 + q) (by clear * - hs872; omega) (by clear * - hs872; omega)
    have l931 := L4 (1) (s 8 + q - 1) (by clear * - hs872; omega) (by clear * - hs872; omega)
    have A932 := loc2t (s 0 + q)
    have w933 := Wc (s 0) (s 0 + q) (by ring)
    have w934 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs935 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m8 hlast j0 j5 j6 j7 j8 k5 p5 p6 p7 p8 p0 g6 g7 g8 hs872 w933 w934 A932; rcases A932 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A932
    have l936 := L5 (0) (s 0 + q) (by clear * - hs935; omega) (by clear * - m5 hs935; omega)
    have l937 := L4 (0) (s 0 + q - 1) (by clear * - m8 hlast hs872; omega) (by clear * - hs935; omega)
    have A938 := loc2t (s 1 + q)
    have w939 := Wc (s 1) (s 1 + q) (by ring)
    have w940 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs941 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m5 m8 hlast j1 j6 j7 j8 p1 p6 p7 p8 g1 g6 g7 g8 w870 hs872 l930 w933 l936 w939 w940 A938; rcases A938 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A938
    have l942 := L5 (0) (s 1 + q) (by clear * - hs941; omega) (by clear * - hs941; omega)
    have l943 := L5 (0) (s 1 + q - 1) (by clear * - hs941; omega) (by clear * - hs941; omega)
    have A944 := loc2t (s 2 + q)
    have w945 := Wc (s 2) (s 2 + q) (by ring)
    have w946 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m8 hlast j0 j1 j2 j5 j6 j7 k5 p1 p2 p5 p6 p7 p0 g1 g2 g6 g7 w870 hs872 l930 hs941 w945 A944; rcases A944 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
