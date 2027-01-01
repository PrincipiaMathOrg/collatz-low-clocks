import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 22

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+++++--+, -+++++-+-, -+++++-++, -++++++--, -++++++-+, -+++++++-, -++++++++ of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub14378 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14379 := loc2t (s 0 + q)
  have w14380 := Wc (s 0) (s 0 + q) (by ring)
  have w14381 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14382 : s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g5 g8 w14380 w14381 A14379; rcases A14379 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14379
  rcases hs14382 with hs14382 | hs14382
  ·
    have l14383 := L6 (0) (s 0 + q) (by clear * - hs14382; omega) (by clear * - m6 hs14382; omega)
    have l14384 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs14382; omega) (by clear * - hs14382; omega)
    have A14385 := loc2t (s 1 + q)
    have w14386 := Wc (s 1) (s 1 + q) (by ring)
    have w14387 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs14388 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 p0 g1 g2 g3 g4 g5 g7 w14380 w14381 hs14382 l14383 l14384 w14386 A14385; rcases A14385 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14385
    have l14389 := L6 (0) (s 1 + q) (by clear * - hs14388; omega) (by clear * - hs14388; omega)
    have l14390 := L6 (0) (s 1 + q - 1) (by clear * - hs14388; omega) (by clear * - hs14388; omega)
    have A14391 := loc2t (s 2 + q)
    have w14392 := Wc (s 2) (s 2 + q) (by ring)
    have w14393 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 p0 g1 g2 g3 g4 g5 g7 w14380 w14381 hs14382 l14383 l14384 hs14388 w14392 A14391; rcases A14391 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l14394 := L7 (0) (s 0 + q) (by clear * - hs14382; omega) (by clear * - m7 hs14382; omega)
    have l14395 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs14382; omega) (by clear * - hs14382; omega)
    have A14396 := loc2t (s 3 + q)
    have w14397 := Wc (s 3) (s 3 + q) (by ring)
    have w14398 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs14399 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 w14380 hs14382 l14394 w14398 A14396; rcases A14396 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14396
    have l14400 := L8 (0) (s 3 + q) (by clear * - hs14399; omega) (by clear * - hs14399; omega)
    have l14401 := L8 (0) (s 3 + q - 1) (by clear * - hs14399; omega) (by clear * - hs14399; omega)
    have A14402 := loc2t (s 1 + q)
    have w14403 := Wc (s 1) (s 1 + q) (by ring)
    have w14404 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs14405 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 p2 p3 g2 g3 hs14382 w14397 hs14399 l14400 w14403 A14402; rcases A14402 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14402
    have l14406 := L7 (0) (s 1 + q) (by clear * - hs14405; omega) (by clear * - hs14405; omega)
    have l14407 := L7 (0) (s 1 + q - 1) (by clear * - hs14405; omega) (by clear * - hs14405; omega)
    have A14408 := loc2t (s 2 + q)
    have w14409 := Wc (s 2) (s 2 + q) (by ring)
    have w14410 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs14411 : s 2 + q = (s 8 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 j1 j2 j3 p1 p2 p3 g1 g2 g3 w14380 hs14382 l14394 w14397 hs14399 l14400 hs14405 w14409 w14410 A14408; rcases A14408 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14408
    have l14412 := L8 (0) (s 2 + q) (by clear * - hs14411; omega) (by clear * - m2 hs14399; omega)
    have l14413 := L7 (0) (s 2 + q - 1) (by clear * - m1 hs14405; omega) (by clear * - hs14411; omega)
    have A14414 := loc2t (s 4 + q)
    have w14415 := Wc (s 4) (s 4 + q) (by ring)
    have w14416 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 j3 j4 p3 p4 g3 g4 hs14382 w14398 hs14399 l14401 hs14405 w14415 A14414; rcases A14414 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14417 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14418 := loc2t (s 0 + q)
  have w14419 := Wc (s 0) (s 0 + q) (by ring)
  have w14420 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14421 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g5 g7 w14419 w14420 A14418; rcases A14418 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14418
  have l14422 := L6 (0) (s 0 + q) (by clear * - hs14421; omega) (by clear * - m6 hs14421; omega)
  have l14423 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs14421; omega) (by clear * - hs14421; omega)
  have A14424 := loc2t (s 1 + q)
  have w14425 := Wc (s 1) (s 1 + q) (by ring)
  have w14426 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs14427 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j2 j3 j4 j5 j8 p2 p3 p4 p5 p8 p0 g2 g3 g4 g5 g8 w14420 hs14421 l14423 w14425 A14424; rcases A14424 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14424
  have l14428 := L6 (0) (s 1 + q) (by clear * - hs14427; omega) (by clear * - hs14427; omega)
  have l14429 := L6 (0) (s 1 + q - 1) (by clear * - hs14427; omega) (by clear * - hs14427; omega)
  have A14430 := loc2t (s 2 + q)
  have w14431 := Wc (s 2) (s 2 + q) (by ring)
  have w14432 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j1 j2 j3 j4 j5 j8 p1 p2 p3 p4 p5 p8 p0 g1 g2 g3 g4 g5 g8 w14419 w14420 hs14421 l14422 l14423 hs14427 w14431 A14430; rcases A14430 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14433 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14434 := loc2t (s 0 + q)
  have w14435 := Wc (s 0) (s 0 + q) (by ring)
  have w14436 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14437 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g5 g7 g8 w14435 w14436 A14434; rcases A14434 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14434
  have l14438 := L6 (0) (s 0 + q) (by clear * - hs14437; omega) (by clear * - m6 hs14437; omega)
  have l14439 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs14437; omega) (by clear * - hs14437; omega)
  have A14440 := loc2t (s 3 + q)
  have w14441 := Wc (s 3) (s 3 + q) (by ring)
  have w14442 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs14443 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 j4 j5 p1 p2 p3 p4 p5 p0 g1 g2 g4 g5 w14435 w14436 hs14437 l14438 l14439 w14441 w14442 A14440; rcases A14440 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14440
  have l14444 := L7 (0) (s 3 + q) (by clear * - hs14443; omega) (by clear * - hs14443; omega)
  have l14445 := L7 (0) (s 3 + q - 1) (by clear * - hs14443; omega) (by clear * - hs14443; omega)
  have A14446 := loc2t (s 1 + q)
  have w14447 := Wc (s 1) (s 1 + q) (by ring)
  have w14448 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs14449 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j2 j3 p2 p3 g2 g3 hs14437 w14441 hs14443 l14444 w14447 A14446; rcases A14446 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14446
  have l14450 := L6 (0) (s 1 + q) (by clear * - hs14449; omega) (by clear * - hs14449; omega)
  have l14451 := L6 (0) (s 1 + q - 1) (by clear * - hs14449; omega) (by clear * - hs14449; omega)
  have A14452 := loc2t (s 2 + q)
  have w14453 := Wc (s 2) (s 2 + q) (by ring)
  have w14454 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs14455 : s 2 + q = (s 7 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m8 hlast j1 j2 j3 p1 p2 p3 g1 g2 g3 w14435 hs14437 l14438 w14441 hs14443 l14444 hs14449 w14453 w14454 A14452; rcases A14452 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14452
  have l14456 := L7 (0) (s 2 + q) (by clear * - hs14455; omega) (by clear * - m2 hs14443; omega)
  have l14457 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs14449; omega) (by clear * - hs14455; omega)
  have A14458 := loc2t (s 4 + q)
  have w14459 := Wc (s 4) (s 4 + q) (by ring)
  have w14460 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs14461 : s 4 + q = (s 8 + 0 * K) := by clear * - hq1 m2 m3 m4 m5 j3 j4 j5 p3 p4 p5 p0 g3 g4 g5 w14436 hs14437 l14439 w14442 hs14443 l14445 hs14449 w14459 w14460 A14458; rcases A14458 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14458
  have l14462 := L8 (0) (s 4 + q) (by clear * - hs14461; omega) (by clear * - hq1 m4 m5 hs14437; omega)
  have l14463 := L7 (0) (s 4 + q - 1) (by clear * - m3 hs14443; omega) (by clear * - hs14461; omega)
  have A14464 := loc2t (s 5 + q)
  have w14465 := Wc (s 5) (s 5 + q) (by ring)
  have w14466 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs14467 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m4 m5 hs14437 hs14461; omega
  clear A14464
  have l14468 := L8 (0) (s 5 + q) (by clear * - hs14467; omega) (by clear * - hs14467; omega)
  have l14469 := L8 (0) (s 5 + q - 1) (by clear * - hs14467; omega) (by clear * - hs14467; omega)
  have A14470 := loc2t (s 6 + q)
  have w14471 := Wc (s 6) (s 6 + q) (by ring)
  have w14472 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  exfalso; (clear * - hq1 m3 m4 m5 j1 j2 j3 j4 j5 p1 p2 p3 p4 p5 p0 g1 g2 g3 g4 g5 w14435 w14436 hs14437 l14438 l14439 w14441 hs14443 l14444 hs14449 w14471 A14470; rcases A14470 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14473 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14474 := loc2t (s 0 + q)
  have w14475 := Wc (s 0) (s 0 + q) (by ring)
  have w14476 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA j0 j1 j2 j3 j4 j5 j6 j7 j8 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g5 g6 g8 w14475 w14476 A14474; rcases A14474 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14477 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14478 := loc2t (s 0 + q)
  have w14479 := Wc (s 0) (s 0 + q) (by ring)
  have w14480 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14481 : s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g5 g6 g8 w14479 w14480 A14478; rcases A14478 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14478
  have l14482 := L7 (0) (s 0 + q) (by clear * - hs14481; omega) (by clear * - m7 hs14481; omega)
  have l14483 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs14481; omega) (by clear * - hs14481; omega)
  have A14484 := loc2t (s 1 + q)
  have w14485 := Wc (s 1) (s 1 + q) (by ring)
  have w14486 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs14487 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j2 j3 j4 j5 j6 p2 p3 p4 p5 p6 p0 g2 g3 g4 g5 g6 w14480 hs14481 l14483 w14485 A14484; rcases A14484 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14484
  have l14488 := L7 (0) (s 1 + q) (by clear * - hs14487; omega) (by clear * - hs14487; omega)
  have l14489 := L7 (0) (s 1 + q - 1) (by clear * - hs14487; omega) (by clear * - hs14487; omega)
  have A14490 := loc2t (s 2 + q)
  have w14491 := Wc (s 2) (s 2 + q) (by ring)
  have w14492 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - m1 m2 m3 m4 m5 m6 m8 hlast j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g3 g4 g5 g6 w14479 w14480 hs14481 l14482 l14483 hs14487 w14491 A14490; rcases A14490 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14493 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14494 := loc2t (s 0 + q)
  have w14495 := Wc (s 0) (s 0 + q) (by ring)
  have w14496 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA j0 j1 j2 j3 j4 j5 j6 j7 j8 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g5 g6 g7 w14495 w14496 A14494; rcases A14494 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14497 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14498 := loc2t (s 0 + q)
  have w14499 := Wc (s 0) (s 0 + q) (by ring)
  have w14500 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA j1 j2 j3 j4 j5 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g5 g6 g7 g8 w14499 w14500 A14498; rcases A14498 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
