import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 12

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+--+++-+, -+--++++-, -+--+++++, -+-+-----, -+-+----+, -+-+---+-, -+-+---++, -+-+--+-- of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub7467 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A7468 := loc2t (s 0 + q)
  have w7469 := Wc (s 0) (s 0 + q) (by ring)
  have w7470 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs7471 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g8 w7469 w7470 A7468; rcases A7468 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7468
  rcases hs7471 with hs7471 | hs7471 | hs7471
  ·
    have l7472 := L2 (0) (s 0 + q) (by clear * - hs7471; omega) (by clear * - m2 hs7471; omega)
    have l7473 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs7471; omega) (by clear * - hs7471; omega)
    have A7474 := loc2u (s 0 - q)
    have w7475 := Wc (s 0 - q) (s 0) (by ring)
    have w7476 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs7477 : s 0 - q = (s 7 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 j8 k3 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g8 w7469 hs7471 l7472 w7475 w7476 A7474; rcases A7474 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7474
    have l7478 := L7 (-1) (s 0 - q) (by clear * - hs7477; omega) (by clear * - m7 hs7477; omega)
    have l7479 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs7477; omega) (by clear * - hs7477; omega)
    have A7480 := loc2t (s 2 + q)
    have w7481 := Wc (s 2) (s 2 + q) (by ring)
    have w7482 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs7483 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j3 j4 j5 j6 j7 j8 k3 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g8 w7469 hs7471 l7472 hs7477 w7481 A7480; rcases A7480 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7480
    have l7484 := L7 (0) (s 2 + q) (by clear * - hs7483; omega) (by clear * - hs7483; omega)
    have l7485 := L7 (0) (s 2 + q - 1) (by clear * - hs7483; omega) (by clear * - hs7483; omega)
    have A7486 := loc2t (s 3 + q)
    have w7487 := Wc (s 3) (s 3 + q) (by ring)
    have w7488 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m4 m5 m6 j4 j5 j6 p2 p4 p5 p6 p0 g4 g5 g6 w7470 hs7471 l7473 w7476 hs7477 l7479 w7482 l7485 w7487 A7486; rcases A7486 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7489 := L3 (0) (s 0 + q) (by clear * - hs7471; omega) (by clear * - m3 hs7471; omega)
    have l7490 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs7471; omega) (by clear * - hs7471; omega)
    have A7491 := loc2t (s 3 + q)
    have w7492 := Wc (s 3) (s 3 + q) (by ring)
    have w7493 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs7494 : s 3 + q = (s 7 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j4 j5 j6 j7 j8 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g8 w7469 w7470 hs7471 l7489 l7490 w7492 w7493 A7491; rcases A7491 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7491
    have l7495 := L7 (0) (s 3 + q) (by clear * - hs7494; omega) (by clear * - m7 hs7494; omega)
    have l7496 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs7494; omega) (by clear * - hs7494; omega)
    have A7497 := loc2t (s 1 + q)
    have w7498 := Wc (s 1) (s 1 + q) (by ring)
    have w7499 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m7 m8 hlast j2 j4 j5 j6 p1 p2 p3 p4 p5 p6 g2 g4 g5 g6 w7469 l7489 w7493 hs7494 l7496 w7498 w7499 A7497; rcases A7497 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7500 := L7 (0) (s 0 + q) (by clear * - hs7471; omega) (by clear * - m7 hs7471; omega)
    have l7501 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs7471; omega) (by clear * - hs7471; omega)
    have A7502 := loc2t (s 3 + q)
    have w7503 := Wc (s 3) (s 3 + q) (by ring)
    have w7504 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs7505 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w7470 hs7471 l7501 w7503 A7502; rcases A7502 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7502
    have l7506 := L7 (0) (s 3 + q) (by clear * - hs7505; omega) (by clear * - hs7505; omega)
    have l7507 := L7 (0) (s 3 + q - 1) (by clear * - hs7505; omega) (by clear * - hs7505; omega)
    have A7508 := loc2t (s 1 + q)
    have w7509 := Wc (s 1) (s 1 + q) (by ring)
    have w7510 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j2 j3 p2 p3 g2 g3 hs7471 w7503 hs7505 l7506 w7509 A7508; rcases A7508 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub7511 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A7512 := loc2t (s 0 + q)
  have w7513 := Wc (s 0) (s 0 + q) (by ring)
  have w7514 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs7515 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g7 w7513 w7514 A7512; rcases A7512 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7512
  rcases hs7515 with hs7515 | hs7515
  ·
    have l7516 := L2 (0) (s 0 + q) (by clear * - hs7515; omega) (by clear * - m2 hs7515; omega)
    have l7517 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs7515; omega) (by clear * - hs7515; omega)
    have A7518 := loc2u (s 0 - q)
    have w7519 := Wc (s 0 - q) (s 0) (by ring)
    have w7520 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j3 j4 j5 j6 j7 j8 k3 k8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 w7513 hs7515 l7516 w7519 w7520 A7518; rcases A7518 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7521 := L3 (0) (s 0 + q) (by clear * - hs7515; omega) (by clear * - m3 hs7515; omega)
    have l7522 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs7515; omega) (by clear * - hs7515; omega)
    have A7523 := loc2t (s 3 + q)
    have w7524 := Wc (s 3) (s 3 + q) (by ring)
    have w7525 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 j0 j4 j5 j6 j7 j8 k8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 w7513 w7514 hs7515 l7521 l7522 w7524 w7525 A7523; rcases A7523 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub7526 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A7527 := loc2t (s 0 + q)
  have w7528 := Wc (s 0) (s 0 + q) (by ring)
  have w7529 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs7530 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hA m0 m1 m2 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g7 g8 w7528 w7529 A7527; rcases A7527 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7527
  rcases hs7530 with hs7530 | hs7530
  ·
    have l7531 := L2 (0) (s 0 + q) (by clear * - hs7530; omega) (by clear * - m2 hs7530; omega)
    have l7532 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs7530; omega) (by clear * - hs7530; omega)
    have A7533 := loc2t (s 2 + q)
    have w7534 := Wc (s 2) (s 2 + q) (by ring)
    have w7535 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 j0 j3 j4 j5 j6 j7 j8 k3 p2 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w7528 w7529 hs7530 l7531 l7532 w7534 w7535 A7533; rcases A7533 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7536 := L3 (0) (s 0 + q) (by clear * - hs7530; omega) (by clear * - m3 hs7530; omega)
    have l7537 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs7530; omega) (by clear * - hs7530; omega)
    have A7538 := loc2t (s 1 + q)
    have w7539 := Wc (s 1) (s 1 + q) (by ring)
    have w7540 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j4 j5 j6 j7 j8 p1 p2 p4 p5 p6 p7 p8 p0 g2 g4 g5 g6 g7 g8 w7528 w7529 hs7530 l7536 l7537 w7539 w7540 A7538; rcases A7538 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub7541 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A7542 := loc2t (s 1 + q)
  have w7543 := Wc (s 1) (s 1 + q) (by ring)
  have w7544 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs7545 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j6 j7 j8 k2 p1 p2 p4 p5 p6 p7 p8 p0 g0 g1 g4 g5 g6 g7 g8 w7543 w7544 A7542; rcases A7542 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7542
  rcases hs7545 with hs7545 | hs7545
  ·
    have l7546 := L2 (0) (s 1 + q) (by clear * - hs7545; omega) (by clear * - hs7545; omega)
    have l7547 := L2 (0) (s 1 + q - 1) (by clear * - hs7545; omega) (by clear * - hs7545; omega)
    have A7548 := loc2t (s 3 + q)
    have w7549 := Wc (s 3) (s 3 + q) (by ring)
    have w7550 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j2 j4 j5 j6 j7 j8 k2 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g4 g5 g6 g7 g8 w7544 hs7545 l7547 w7549 w7550 A7548; rcases A7548 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7551 := L8 (0) (s 1 + q) (by clear * - hs7545; omega) (by clear * - hs7545; omega)
    have l7552 := L8 (0) (s 1 + q - 1) (by clear * - hs7545; omega) (by clear * - hs7545; omega)
    have A7553 := loc2t (s 3 + q)
    have w7554 := Wc (s 3) (s 3 + q) (by ring)
    have w7555 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 j4 j5 j6 j7 j8 p1 p2 p4 p5 p6 p7 p8 g1 g2 g4 g5 g6 g7 g8 w7543 hs7545 l7551 w7554 A7553; rcases A7553 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub7556 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A7557 := loc2t (s 3 + q)
  have w7558 := Wc (s 3) (s 3 + q) (by ring)
  have w7559 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs7560 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 3 + q ∧ s 3 + q < (s 1 + 1 * K)) ∨ s 3 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 k2 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g6 g7 w7558 w7559 A7557; rcases A7557 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7557
  rcases hs7560 with hs7560 | hs7560 | hs7560 | hs7560 | hs7560 | hs7560
  ·
    have l7561 := L4 (0) (s 3 + q) (by clear * - hs7560; omega) (by clear * - hs7560; omega)
    have l7562 := L4 (0) (s 3 + q - 1) (by clear * - hs7560; omega) (by clear * - hs7560; omega)
    have A7563 := loc2u (s 8 - q)
    have w7564 := Wc (s 8 - q) (s 8) (by ring)
    have w7565 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs7566 : ((s 6 + 0 * K) < s 8 - q ∧ s 8 - q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m5 m6 m7 m8 hlast j3 j5 j6 j7 j8 p5 p6 p7 p8 g3 g5 g6 g7 g8 w7559 hs7560 l7562 w7564 w7565 A7563; rcases A7563 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7563
    have l7567 := L6 (0) (s 8 - q) (by clear * - hs7566; omega) (by clear * - hs7566; omega)
    have l7568 := L6 (0) (s 8 - q - 1) (by clear * - hs7566; omega) (by clear * - hs7566; omega)
    have A7569 := loc2t (s 0 + q)
    have w7570 := Wc (s 0) (s 0 + q) (by ring)
    have w7571 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m8 hlast j0 j3 j5 j6 p5 p6 p0 g0 g3 g5 g6 w7559 hs7560 l7562 w7564 hs7566 l7567 w7570 A7569; rcases A7569 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7572 := L8 (0) (s 3 + q) (by clear * - hs7560; omega) (by clear * - m8 hlast hs7560; omega)
    have l7573 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs7560; omega) (by clear * - hs7560; omega)
    have A7574 := loc2t (s 8 + q)
    have w7575 := Wc (s 8) (s 8 + q) (by ring)
    have w7576 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs7577 : s 8 + q = (s 1 + 1 * K) := by clear * - hq1 hA m0 m1 m2 m8 hlast j4 j5 j6 j7 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 w7558 w7559 hs7560 l7572 l7573 w7575 w7576 A7574; rcases A7574 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7574
    have l7578 := L1 (1) (s 8 + q) (by clear * - hs7577; omega) (by clear * - m1 hs7577; omega)
    have l7579 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs7577; omega) (by clear * - hs7577; omega)
    have A7580 := loc2t (s 0 + q)
    have w7581 := Wc (s 0) (s 0 + q) (by ring)
    have w7582 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs7583 : s 0 + q = (s 2 + 0 * K) := by clear * - m0 m1 m2 m8 hlast j4 j5 j6 j7 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 w7558 hs7560 l7572 w7576 hs7577 l7579 w7581 w7582 A7580; rcases A7580 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7580
    have l7584 := L2 (0) (s 0 + q) (by clear * - hs7583; omega) (by clear * - m2 hs7583; omega)
    have l7585 := L1 (0) (s 0 + q - 1) (by clear * - m8 hlast hs7577; omega) (by clear * - hs7583; omega)
    have A7586 := loc2t (s 1 + q)
    have w7587 := Wc (s 1) (s 1 + q) (by ring)
    have w7588 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m8 hlast j4 j5 j6 j7 p1 p4 p5 p6 p7 p8 g4 g5 g6 g7 w7558 hs7560 l7572 w7575 w7576 hs7577 l7578 l7579 w7587 w7588 A7586; rcases A7586 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7589 := L8 (0) (s 3 + q) (by clear * - hs7560; omega) (by clear * - hs7560; omega)
    have l7590 := L8 (0) (s 3 + q - 1) (by clear * - hs7560; omega) (by clear * - hs7560; omega)
    have A7591 := loc2t (s 6 + q)
    have w7592 := Wc (s 6) (s 6 + q) (by ring)
    have w7593 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs7594 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j4 j5 j6 p2 p3 p4 p5 p6 g2 g4 g5 g6 w7558 w7559 hs7560 l7589 l7590 w7592 w7593 A7591; rcases A7591 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7591
    have l7595 := L0 (1) (s 6 + q) (by clear * - hs7594; omega) (by clear * - hs7594; omega)
    have l7596 := L0 (1) (s 6 + q - 1) (by clear * - hs7594; omega) (by clear * - hs7594; omega)
    have A7597 := loc2t (s 0 + q)
    have w7598 := Wc (s 0) (s 0 + q) (by ring)
    have w7599 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs7600 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m1 m3 m6 m7 j4 j5 j6 p3 p4 p5 p6 p0 g4 g5 g6 w7558 w7559 hs7560 l7589 l7590 w7592 hs7594 l7595 w7598 w7599 A7597; rcases A7597 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7597
    have l7601 := L5 (0) (s 0 + q) (by clear * - hs7600; omega) (by clear * - hq1 hs7594; omega)
    have l7602 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs7600; omega) (by clear * - hs7600; omega)
    have A7603 := loc2t (s 1 + q)
    have w7604 := Wc (s 1) (s 1 + q) (by ring)
    have w7605 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m6 m7 j2 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 g7 w7558 w7559 hs7560 l7589 l7590 w7592 w7593 hs7594 l7595 l7596 w7604 w7605 A7603; rcases A7603 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7606 := L0 (1) (s 3 + q) (by clear * - hs7560; omega) (by clear * - hs7560; omega)
    have l7607 := L0 (1) (s 3 + q - 1) (by clear * - hs7560; omega) (by clear * - hs7560; omega)
    have A7608 := loc2t (s 0 + q)
    have w7609 := Wc (s 0) (s 0 + q) (by ring)
    have w7610 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs7611 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w7558 hs7560 l7606 w7609 w7610 A7608; rcases A7608 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7608
    have l7612 := L2 (0) (s 0 + q) (by clear * - hs7611; omega) (by clear * - hq1 hs7560; omega)
    have l7613 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs7611; omega) (by clear * - hs7611; omega)
    have A7614 := loc2t (s 2 + q)
    have w7615 := Wc (s 2) (s 2 + q) (by ring)
    have w7616 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs7617 : s 2 + q = (s 4 + 0 * K) := by clear * - hq1 m3 m4 m5 m6 m7 m8 hlast j1 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g5 g6 g7 w7558 hs7560 l7606 hs7611 w7615 w7616 A7614; rcases A7614 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7614
    have l7618 := L4 (0) (s 2 + q) (by clear * - hs7617; omega) (by clear * - m4 hs7617; omega)
    have l7619 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs7617; omega) (by clear * - hs7617; omega)
    have A7620 := loc2t (s 4 + q)
    have w7621 := Wc (s 4) (s 4 + q) (by ring)
    have w7622 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs7623 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - m2 m3 m4 m5 m6 m7 m8 hlast j1 j3 p1 p3 g1 g3 w7558 hs7560 l7606 hs7611 w7615 l7618 w7621 A7620; rcases A7620 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7620
    have l7624 := L0 (1) (s 4 + q) (by clear * - hs7623; omega) (by clear * - hs7623; omega)
    have l7625 := L0 (1) (s 4 + q - 1) (by clear * - hs7623; omega) (by clear * - hs7623; omega)
    have A7626 := loc2t (s 5 + q)
    have w7627 := Wc (s 5) (s 5 + q) (by ring)
    have w7628 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m2 m3 m4 m5 m6 m7 m8 hlast j1 j3 j5 p1 p3 p5 g1 g3 g5 w7558 hs7560 l7606 hs7611 w7615 l7618 w7627 A7626; rcases A7626 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7629 := L1 (1) (s 3 + q) (by clear * - hs7560; omega) (by clear * - m1 hs7560; omega)
    have l7630 := L0 (1) (s 3 + q - 1) (by clear * - m0 hs7560; omega) (by clear * - hs7560; omega)
    have A7631 := loc2t (s 1 + q)
    have w7632 := Wc (s 1) (s 1 + q) (by ring)
    have w7633 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs7634 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j1 g1 hs7560 w7633 A7631; rcases A7631 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7631
    have l7635 := L2 (0) (s 1 + q) (by clear * - hs7634; omega) (by clear * - hs7634; omega)
    have l7636 := L2 (0) (s 1 + q - 1) (by clear * - hs7634; omega) (by clear * - hs7634; omega)
    have A7637 := loc2t (s 6 + q)
    have w7638 := Wc (s 6) (s 6 + q) (by ring)
    have w7639 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j4 j5 j6 p4 p5 p6 g4 g5 g6 w7558 hs7560 l7629 w7632 l7635 w7638 A7637; rcases A7637 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7640 := L1 (1) (s 3 + q) (by clear * - hs7560; omega) (by clear * - hs7560; omega)
    have l7641 := L1 (1) (s 3 + q - 1) (by clear * - hs7560; omega) (by clear * - hs7560; omega)
    have A7642 := loc2t (s 1 + q)
    have w7643 := Wc (s 1) (s 1 + q) (by ring)
    have w7644 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs7645 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j1 g1 hs7560 w7644 A7642; rcases A7642 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7642
    have l7646 := L2 (0) (s 1 + q) (by clear * - hs7645; omega) (by clear * - hs7645; omega)
    have l7647 := L2 (0) (s 1 + q - 1) (by clear * - hs7645; omega) (by clear * - hs7645; omega)
    have A7648 := loc2t (s 6 + q)
    have w7649 := Wc (s 6) (s 6 + q) (by ring)
    have w7650 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w7558 w7559 hs7560 l7640 l7641 w7649 A7648; rcases A7648 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub7651 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A7652 := loc2t (s 7 + q)
  have w7653 := Wc (s 7) (s 7 + q) (by ring)
  have w7654 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs7655 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) ∨ s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) ∨ s 7 + q = (s 3 + 1 * K) ∨ ((s 5 + 1 * K) < s 7 + q ∧ s 7 + q < (s 6 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j4 j5 j6 j7 j8 p2 p4 p5 p6 p7 p8 p0 g0 g2 g4 g5 g6 g7 g8 w7653 w7654 A7652; rcases A7652 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7652
  rcases hs7655 with hs7655 | hs7655 | hs7655 | hs7655 | hs7655 | hs7655
  ·
    have l7656 := L8 (0) (s 7 + q) (by clear * - hs7655; omega) (by clear * - hs7655; omega)
    have l7657 := L8 (0) (s 7 + q - 1) (by clear * - hs7655; omega) (by clear * - hs7655; omega)
    have A7658 := loc2t (s 3 + q)
    have w7659 := Wc (s 3) (s 3 + q) (by ring)
    have w7660 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs7661 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j3 j4 j5 j6 p4 p5 p6 p7 g3 g4 g5 g6 w7653 w7654 hs7655 l7656 l7657 w7659 w7660 A7658; rcases A7658 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7658
    have l7662 := L4 (0) (s 3 + q) (by clear * - hs7661; omega) (by clear * - hs7661; omega)
    have l7663 := L4 (0) (s 3 + q - 1) (by clear * - hs7661; omega) (by clear * - hs7661; omega)
    have A7664 := loc2t (s 0 + q)
    have w7665 := Wc (s 0) (s 0 + q) (by ring)
    have w7666 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m6 m7 j0 j3 j5 j6 p5 p6 p7 p0 g0 g3 g5 g6 w7654 hs7655 l7657 w7660 hs7661 l7663 w7665 A7664; rcases A7664 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7667 := L1 (1) (s 7 + q) (by clear * - hs7655; omega) (by clear * - m1 hs7655; omega)
    have l7668 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs7655; omega) (by clear * - hs7655; omega)
    have A7669 := loc2u (s 1 - q)
    have w7670 := Wc (s 1 - q) (s 1) (by ring)
    have w7671 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs7672 : s 1 - q = (s 7 - 1 * K) := by clear * - hs7655; omega
    clear A7669
    have l7673 := L7 (-1) (s 1 - q) (by clear * - hs7672; omega) (by clear * - m7 hs7672; omega)
    have l7674 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs7655; omega) (by clear * - hs7655; omega)
    have A7675 := loc2t (s 1 + q)
    have w7676 := Wc (s 1) (s 1 + q) (by ring)
    have w7677 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs7678 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 3 + 0 * K) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m7 m8 hlast j1 j4 j5 j6 p4 p5 p6 g1 g4 g5 g6 hs7655 w7671 l7674 w7676 w7677 A7675; rcases A7675 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7675
    rcases hs7678 with hs7678 | hs7678 | hs7678 | hs7678
    ·
      have l7679 := L2 (0) (s 1 + q) (by clear * - hs7678; omega) (by clear * - hs7678; omega)
      have l7680 := L2 (0) (s 1 + q - 1) (by clear * - hs7678; omega) (by clear * - hs7678; omega)
      have A7681 := loc2t (s 3 + q)
      have w7682 := Wc (s 3) (s 3 + q) (by ring)
      have w7683 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j4 j5 j6 j8 p1 p3 p4 p5 p6 p7 p8 g4 g5 g6 g8 w7654 hs7655 l7668 w7677 hs7678 l7680 w7682 w7683 A7681; rcases A7681 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l7684 := L3 (0) (s 1 + q) (by clear * - hs7678; omega) (by clear * - m3 hs7678; omega)
      have l7685 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs7678; omega) (by clear * - hs7678; omega)
      have A7686 := loc2t (s 0 + q)
      have w7687 := Wc (s 0) (s 0 + q) (by ring)
      have w7688 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs7689 : s 0 + q = (s 2 + 0 * K) := by clear * - hA m0 m1 m3 m4 m5 m6 m7 m8 hlast j0 j2 j4 j5 j6 k2 p1 p2 p4 p5 p6 p7 g4 g5 g6 w7654 l7668 w7676 w7677 hs7678 l7684 l7685 w7687 w7688 A7686; rcases A7686 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7686
      have l7690 := L2 (0) (s 0 + q) (by clear * - hs7689; omega) (by clear * - m0 hs7678; omega)
      have l7691 := L1 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs7655; omega) (by clear * - hs7689; omega)
      have A7692 := loc2t (s 2 + q)
      have w7693 := Wc (s 2) (s 2 + q) (by ring)
      have w7694 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs7695 : s 2 + q = (s 5 + 0 * K) := by clear * - m2 m3 m4 m5 m6 m7 m8 hlast j4 j5 j6 p1 p2 p4 p5 p6 p7 p0 g4 g5 g6 w7654 l7668 hs7672 w7676 w7677 hs7678 l7684 l7685 w7688 hs7689 l7691 w7693 w7694 A7692; rcases A7692 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7692
      have l7696 := L5 (0) (s 2 + q) (by clear * - hs7695; omega) (by clear * - m5 hs7695; omega)
      have l7697 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs7695; omega) (by clear * - hs7695; omega)
      have A7698 := loc2t (s 3 + q)
      have w7699 := Wc (s 3) (s 3 + q) (by ring)
      have w7700 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (clear * - hA m5 m6 m7 m8 hlast j4 j5 j6 p1 p3 p4 p5 p6 p7 g4 g5 g6 w7654 l7668 hs7672 w7677 hs7678 l7685 hs7689 hs7695 w7699 w7700 A7698; rcases A7698 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l7701 := L5 (0) (s 1 + q) (by clear * - hs7678; omega) (by clear * - hs7678; omega)
      have l7702 := L5 (0) (s 1 + q - 1) (by clear * - hs7678; omega) (by clear * - hs7678; omega)
      have A7703 := loc2t (s 3 + q)
      have w7704 := Wc (s 3) (s 3 + q) (by ring)
      have w7705 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs7706 : s 3 + q = (s 7 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j2 j4 j5 j8 k5 p2 p3 p4 p5 p7 p8 p0 g2 g4 g5 g8 w7653 w7654 l7667 l7668 w7676 hs7678 l7701 w7704 w7705 A7703; rcases A7703 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A7703
      have l7707 := L7 (0) (s 3 + q) (by clear * - hs7706; omega) (by clear * - m7 hs7706; omega)
      have l7708 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs7706; omega) (by clear * - hs7706; omega)
      have A7709 := loc2u (s 3 - q)
      have w7710 := Wc (s 3 - q) (s 3) (by ring)
      have w7711 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (clear * - m0 m3 m4 m6 m7 m8 hlast j2 j4 j5 j8 p1 p2 p3 p4 p5 p8 g2 g4 g5 g8 hs7672 w7676 w7677 hs7678 l7701 l7702 hs7706 w7710 w7711 A7709; rcases A7709 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l7712 := L6 (0) (s 1 + q) (by clear * - hs7678; omega) (by clear * - hs7678; omega)
      have l7713 := L6 (0) (s 1 + q - 1) (by clear * - hs7678; omega) (by clear * - hs7678; omega)
      have A7714 := loc2t (s 3 + q)
      have w7715 := Wc (s 3) (s 3 + q) (by ring)
      have w7716 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j2 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 g7 w7653 w7654 l7667 l7668 w7676 hs7678 l7712 w7715 w7716 A7714; rcases A7714 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7717 := L1 (1) (s 7 + q) (by clear * - hs7655; omega) (by clear * - hs7655; omega)
    have l7718 := L1 (1) (s 7 + q - 1) (by clear * - hs7655; omega) (by clear * - hs7655; omega)
    have A7719 := loc2t (s 3 + q)
    have w7720 := Wc (s 3) (s 3 + q) (by ring)
    have w7721 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g4 g5 g6 g7 w7653 w7654 hs7655 l7717 l7718 w7720 w7721 A7719; rcases A7719 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7722 := L2 (1) (s 7 + q) (by clear * - hs7655; omega) (by clear * - hs7655; omega)
    have l7723 := L2 (1) (s 7 + q - 1) (by clear * - hs7655; omega) (by clear * - hs7655; omega)
    have A7724 := loc2t (s 1 + q)
    have w7725 := Wc (s 1) (s 1 + q) (by ring)
    have w7726 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m7 m8 hlast j0 j2 j4 j5 j7 j8 p1 p2 p4 p5 p7 p8 p0 g0 g2 g4 g5 g7 g8 w7653 hs7655 l7722 w7725 w7726 A7724; rcases A7724 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7727 := L3 (1) (s 7 + q) (by clear * - hs7655; omega) (by clear * - m3 hs7655; omega)
    have l7728 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs7655; omega) (by clear * - hs7655; omega)
    have A7729 := loc2t (s 3 + q)
    have w7730 := Wc (s 3) (s 3 + q) (by ring)
    have w7731 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m7 m8 hlast j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w7654 hs7655 l7728 w7730 w7731 A7729; rcases A7729 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7732 := L5 (1) (s 7 + q) (by clear * - hs7655; omega) (by clear * - hs7655; omega)
    have l7733 := L5 (1) (s 7 + q - 1) (by clear * - hs7655; omega) (by clear * - hs7655; omega)
    have A7734 := loc2t (s 1 + q)
    have w7735 := Wc (s 1) (s 1 + q) (by ring)
    have w7736 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs7737 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m7 m8 hlast j0 j8 p1 p8 p0 g0 g8 w7653 hs7655 l7732 w7736 A7734; rcases A7734 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7734
    have l7738 := L6 (0) (s 1 + q) (by clear * - hs7737; omega) (by clear * - hs7737; omega)
    have l7739 := L6 (0) (s 1 + q - 1) (by clear * - hs7737; omega) (by clear * - hs7737; omega)
    have A7740 := loc2t (s 2 + q)
    have w7741 := Wc (s 2) (s 2 + q) (by ring)
    have w7742 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs7743 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 hs7655 hs7737; omega
    clear A7740
    have l7744 := L6 (0) (s 2 + q) (by clear * - hs7743; omega) (by clear * - hs7743; omega)
    have l7745 := L6 (0) (s 2 + q - 1) (by clear * - hs7743; omega) (by clear * - hs7743; omega)
    have A7746 := loc2t (s 3 + q)
    have w7747 := Wc (s 3) (s 3 + q) (by ring)
    have w7748 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m7 m8 hlast j4 j5 j7 p4 p5 p7 g4 g5 g7 w7653 hs7655 l7732 w7747 A7746; rcases A7746 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub7816 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs7753 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    (hs7760 : s 1 - q = (s 8 - 1 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w7751 := Wc (s 7) (s 7 + q) (by ring)
  have w7752 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l7754 := L0 (1) (s 7 + q) (by clear * - hs7753; omega) (by clear * - hs7753; omega)
  have l7755 := L0 (1) (s 7 + q - 1) (by clear * - hs7753; omega) (by clear * - hs7753; omega)
  have w7758 := Wc (s 1 - q) (s 1) (by ring)
  have w7759 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l7814 := L8 (-1) (s 1 - q) (by clear * - hs7760; omega) (by clear * - m8 hlast hs7760; omega)
  have l7815 := L7 (-1) (s 1 - q - 1) (by clear * - hs7753; omega) (by clear * - hs7760; omega)
  have A7817 := loc2t (s 8 + q)
  have w7818 := Wc (s 8) (s 8 + q) (by ring)
  have w7819 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs7820 : s 8 + q = (s 1 + 1 * K) := by clear * - hs7760; omega
  clear A7817
  have l7821 := L1 (1) (s 8 + q) (by clear * - hs7820; omega) (by clear * - m1 hs7760; omega)
  have l7822 := L0 (1) (s 8 + q - 1) (by clear * - m7 hs7753; omega) (by clear * - hs7820; omega)
  have A7823 := loc2t (s 0 + q)
  have w7824 := Wc (s 0) (s 0 + q) (by ring)
  have w7825 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs7826 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hA m1 m2 m3 m4 m5 m6 j4 j5 j6 j7 j8 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w7752 hs7753 l7755 w7824 w7825 A7823; rcases A7823 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7823
  rcases hs7826 with hs7826 | hs7826 | hs7826
  ·
    have l7827 := L2 (0) (s 0 + q) (by clear * - hs7826; omega) (by clear * - m2 hs7826; omega)
    have l7828 := L1 (0) (s 0 + q - 1) (by clear * - m8 hlast hs7760; omega) (by clear * - hs7826; omega)
    have A7829 := loc2t (s 3 + q)
    have w7830 := Wc (s 3) (s 3 + q) (by ring)
    have w7831 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs7832 : s 3 + q = (s 8 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 m7 j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w7751 w7752 hs7753 l7754 l7755 w7824 hs7826 l7827 w7830 w7831 A7829; rcases A7829 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7829
    have l7833 := L8 (0) (s 3 + q) (by clear * - hs7832; omega) (by clear * - m8 hlast hs7832; omega)
    have l7834 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs7832; omega) (by clear * - hs7832; omega)
    have A7835 := loc2t (s 4 + q)
    have w7836 := Wc (s 4) (s 4 + q) (by ring)
    have w7837 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs7838 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m6 j5 j6 p5 p6 p7 g5 g6 w7752 hs7753 l7755 hs7826 hs7832 w7836 A7835; rcases A7835 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7835
    have l7839 := L8 (0) (s 4 + q) (by clear * - hs7838; omega) (by clear * - hs7838; omega)
    have l7840 := L8 (0) (s 4 + q - 1) (by clear * - hs7838; omega) (by clear * - hs7838; omega)
    have A7841 := loc2t (s 5 + q)
    have w7842 := Wc (s 5) (s 5 + q) (by ring)
    have w7843 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs7844 : s 5 + q = (s 0 + 1 * K) := by clear * - m2 m3 m4 m5 m6 j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w7752 hs7753 l7755 hs7820 hs7826 w7830 l7833 hs7838 w7842 w7843 A7841; rcases A7841 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7841
    have l7845 := L0 (1) (s 5 + q) (by clear * - hs7844; omega) (by clear * - m5 m6 hs7753; omega)
    have l7846 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs7838; omega) (by clear * - hs7844; omega)
    have A7847 := loc2t (s 6 + q)
    have w7848 := Wc (s 6) (s 6 + q) (by ring)
    have w7849 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs7850 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 hs7753 hs7844; omega
    clear A7847
    have l7851 := L0 (1) (s 6 + q) (by clear * - hs7850; omega) (by clear * - hs7850; omega)
    have l7852 := L0 (1) (s 6 + q - 1) (by clear * - hs7850; omega) (by clear * - hs7850; omega)
    have A7853 := loc2u (s 0 - q)
    have w7854 := Wc (s 0 - q) (s 0) (by ring)
    have w7855 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs7856 : s 0 - q = (s 5 - 1 * K) := by clear * - hs7844; omega
    clear A7853
    have l7857 := L5 (-1) (s 0 - q) (by clear * - hs7856; omega) (by clear * - hs7850; omega)
    have l7858 := L4 (-1) (s 0 - q - 1) (by clear * - hs7838; omega) (by clear * - hs7844; omega)
    have A7859 := loc2u (s 2 - q)
    have w7860 := Wc (s 2 - q) (s 2) (by ring)
    have w7861 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs7862 : s 2 - q = (s 0 + 0 * K) := by clear * - hs7826; omega
    clear A7859
    have l7863 := L0 (0) (s 2 - q) (by clear * - hs7826; omega) (by clear * - hs7753 hs7826; omega)
    have l7864 := L8 (-1) (s 2 - q - 1) (by clear * - m1 hs7760; omega) (by clear * - hs7826; omega)
    have A7865 := loc2u (s 3 - q)
    have w7866 := Wc (s 3 - q) (s 3) (by ring)
    have w7867 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m4 j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w7751 w7752 l7754 l7755 hs7760 hs7826 hs7832 hs7844 w7866 A7865; rcases A7865 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7868 := L5 (0) (s 0 + q) (by clear * - hs7826; omega) (by clear * - m5 hs7826; omega)
    have l7869 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs7826; omega) (by clear * - hs7826; omega)
    have A7870 := loc2t (s 4 + q)
    have w7871 := Wc (s 4) (s 4 + q) (by ring)
    have w7872 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs7873 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 j4 j5 j6 p5 p6 p7 g4 g5 g6 w7751 w7752 hs7753 l7754 l7755 hs7826 w7871 w7872 A7870; rcases A7870 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7870
    have l7874 := L8 (0) (s 4 + q) (by clear * - hs7873; omega) (by clear * - hs7873; omega)
    have l7875 := L8 (0) (s 4 + q - 1) (by clear * - hs7873; omega) (by clear * - hs7873; omega)
    have A7876 := loc2t (s 5 + q)
    have w7877 := Wc (s 5) (s 5 + q) (by ring)
    have w7878 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 m7 j4 j5 p5 g4 g5 hs7753 hs7826 w7872 hs7873 l7875 w7877 A7876; rcases A7876 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7879 := L6 (0) (s 0 + q) (by clear * - hs7826; omega) (by clear * - hq1 hs7753; omega)
    have l7880 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs7826; omega) (by clear * - hs7826; omega)
    have A7881 := loc2t (s 3 + q)
    have w7882 := Wc (s 3) (s 3 + q) (by ring)
    have w7883 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j4 j5 j7 j8 p4 p5 p7 p8 p0 g4 g5 g7 g8 hs7753 w7825 hs7826 l7880 w7882 A7881; rcases A7881 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub7756 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs7753 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w7751 := Wc (s 7) (s 7 + q) (by ring)
  have w7752 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l7754 := L0 (1) (s 7 + q) (by clear * - hs7753; omega) (by clear * - hs7753; omega)
  have l7755 := L0 (1) (s 7 + q - 1) (by clear * - hs7753; omega) (by clear * - hs7753; omega)
  have A7757 := loc2u (s 1 - q)
  have w7758 := Wc (s 1 - q) (s 1) (by ring)
  have w7759 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs7760 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) ∨ s 1 - q = (s 8 - 1 * K) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j7 j8 p1 p8 g1 g7 g8 w7752 hs7753 l7755 w7758 w7759 A7757; rcases A7757 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7757
  rcases hs7760 with hs7760 | hs7760
  ·
    have l7761 := L7 (-1) (s 1 - q) (by clear * - hs7753; omega) (by clear * - hs7760; omega)
    have l7762 := L7 (-1) (s 1 - q - 1) (by clear * - hs7753; omega) (by clear * - hs7760; omega)
    have A7763 := loc2t (s 3 + q)
    have w7764 := Wc (s 3) (s 3 + q) (by ring)
    have w7765 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs7766 : s 3 + q = (s 8 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j2 j4 j5 j6 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 w7751 w7752 l7754 l7755 w7758 hs7760 l7761 w7764 w7765 A7763; rcases A7763 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7763
    have l7767 := L8 (0) (s 3 + q) (by clear * - hs7766; omega) (by clear * - m8 hlast hs7766; omega)
    have l7768 := L7 (0) (s 3 + q - 1) (by clear * - hs7760 hs7766; omega) (by clear * - hs7766; omega)
    have A7769 := loc2t (s 4 + q)
    have w7770 := Wc (s 4) (s 4 + q) (by ring)
    have w7771 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs7772 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m8 hlast j5 j6 p5 p6 p7 g5 g6 w7752 l7755 hs7760 hs7766 w7770 A7769; rcases A7769 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7769
    have l7773 := L8 (0) (s 4 + q) (by clear * - hs7772; omega) (by clear * - hs7772; omega)
    have l7774 := L8 (0) (s 4 + q - 1) (by clear * - hs7772; omega) (by clear * - hs7772; omega)
    have A7775 := loc2t (s 5 + q)
    have w7776 := Wc (s 5) (s 5 + q) (by ring)
    have w7777 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs7778 : s 5 + q = (s 0 + 1 * K) := by clear * - m1 m2 m3 m4 m5 m6 j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w7752 hs7753 l7755 hs7760 w7764 l7767 hs7772 w7776 w7777 A7775; rcases A7775 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7775
    have l7779 := L0 (1) (s 5 + q) (by clear * - hs7778; omega) (by clear * - m5 m6 hs7753; omega)
    have l7780 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs7772; omega) (by clear * - hs7778; omega)
    have A7781 := loc2t (s 0 + q)
    have w7782 := Wc (s 0) (s 0 + q) (by ring)
    have w7783 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs7784 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 m5 m6 j4 j5 j6 p4 p5 p6 p7 p0 g4 g5 g6 w7751 w7752 l7754 l7755 w7758 hs7760 l7761 w7764 l7767 hs7772 hs7778 w7782 w7783 A7781; rcases A7781 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7781
    have l7785 := L2 (0) (s 0 + q) (by clear * - hs7784; omega) (by clear * - m2 hs7784; omega)
    have l7786 := L1 (0) (s 0 + q - 1) (by clear * - hs7760 hs7772; omega) (by clear * - hs7784; omega)
    have A7787 := loc2t (s 6 + q)
    have w7788 := Wc (s 6) (s 6 + q) (by ring)
    have w7789 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs7790 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 hs7753 hs7778; omega
    clear A7787
    have l7791 := L0 (1) (s 6 + q) (by clear * - hs7790; omega) (by clear * - hs7790; omega)
    have l7792 := L0 (1) (s 6 + q - 1) (by clear * - hs7790; omega) (by clear * - hs7790; omega)
    have A7793 := loc2t (s 8 + q)
    have w7794 := Wc (s 8) (s 8 + q) (by ring)
    have w7795 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs7796 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - hs7760 hs7772 hs7784; omega
    clear A7793
    have l7797 := L1 (1) (s 8 + q) (by clear * - hs7760; omega) (by clear * - hs7796; omega)
    have l7798 := L1 (1) (s 8 + q - 1) (by clear * - hs7760; omega) (by clear * - hs7796; omega)
    have A7799 := loc2u (s 0 - q)
    have w7800 := Wc (s 0 - q) (s 0) (by ring)
    have w7801 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs7802 : s 0 - q = (s 5 - 1 * K) := by clear * - hs7778; omega
    clear A7799
    have l7803 := L5 (-1) (s 0 - q) (by clear * - hs7778; omega) (by clear * - hs7790; omega)
    have l7804 := L4 (-1) (s 0 - q - 1) (by clear * - hs7772; omega) (by clear * - hs7802; omega)
    have A7805 := loc2u (s 2 - q)
    have w7806 := Wc (s 2 - q) (s 2) (by ring)
    have w7807 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs7808 : s 2 - q = (s 0 + 0 * K) := by clear * - hs7784; omega
    clear A7805
    have l7809 := L0 (0) (s 2 - q) (by clear * - hs7784; omega) (by clear * - hs7753 hs7784; omega)
    have l7810 := L8 (-1) (s 2 - q - 1) (by clear * - hs7796; omega) (by clear * - hs7784; omega)
    have A7811 := loc2u (s 3 - q)
    have w7812 := Wc (s 3 - q) (s 3) (by ring)
    have w7813 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (clear * - m2 m3 m5 m6 j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w7751 w7752 l7754 l7755 w7758 hs7760 l7761 hs7772 hs7778 w7782 hs7784 l7785 w7812 A7811; rcases A7811 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7814 := L8 (-1) (s 1 - q) (by clear * - hs7760; omega) (by clear * - m8 hlast hs7760; omega)
    have l7815 := L7 (-1) (s 1 - q - 1) (by clear * - hs7753; omega) (by clear * - hs7760; omega)
    exact sub7816 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs7753 hs7760

theorem sub7893 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs7753 : s 7 + q = (s 1 + 1 * K))
    (hs7890 : s 1 - q = (s 7 - 1 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w7751 := Wc (s 7) (s 7 + q) (by ring)
  have w7752 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l7884 := L1 (1) (s 7 + q) (by clear * - hs7753; omega) (by clear * - m1 hs7753; omega)
  have l7885 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs7753; omega) (by clear * - hs7753; omega)
  have w7888 := Wc (s 1 - q) (s 1) (by ring)
  have w7889 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l7891 := L7 (-1) (s 1 - q) (by clear * - hs7753; omega) (by clear * - m7 hs7753; omega)
  have l7892 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs7753; omega) (by clear * - hs7753; omega)
  have A7894 := loc2t (s 0 + q)
  have w7895 := Wc (s 0) (s 0 + q) (by ring)
  have w7896 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs7897 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j1 j4 j5 j6 j8 p1 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g8 w7751 w7752 l7884 l7885 w7895 w7896 A7894; rcases A7894 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7894
  rcases hs7897 with hs7897 | hs7897 | hs7897
  ·
    have l7898 := L2 (0) (s 0 + q) (by clear * - hs7897; omega) (by clear * - m2 hs7897; omega)
    have l7899 := L1 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs7753; omega) (by clear * - hs7897; omega)
    have A7900 := loc2t (s 8 + q)
    have w7901 := Wc (s 8) (s 8 + q) (by ring)
    have w7902 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs7903 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m7 m8 hlast hs7753 hs7897; omega
    clear A7900
    have l7904 := L1 (1) (s 8 + q) (by clear * - hs7903; omega) (by clear * - hs7903; omega)
    have l7905 := L1 (1) (s 8 + q - 1) (by clear * - hs7903; omega) (by clear * - hs7903; omega)
    have A7906 := loc2u (s 2 - q)
    have w7907 := Wc (s 2 - q) (s 2) (by ring)
    have w7908 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs7909 : s 2 - q = (s 0 + 0 * K) := by clear * - hs7897; omega
    clear A7906
    have l7910 := L0 (0) (s 2 - q) (by clear * - hs7897; omega) (by clear * - m0 hs7897; omega)
    have l7911 := L8 (-1) (s 2 - q - 1) (by clear * - hs7903; omega) (by clear * - hs7897; omega)
    have A7912 := loc2u (s 3 - q)
    have w7913 := Wc (s 3 - q) (s 3) (by ring)
    have w7914 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs7915 : s 3 - q = (s 1 + 0 * K) := by clear * - hA m2 m3 m4 m5 m6 m7 j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w7752 l7885 w7895 hs7897 l7898 hs7903 w7913 w7914 A7912; rcases A7912 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7912
    have l7916 := L1 (0) (s 3 - q) (by clear * - hs7915; omega) (by clear * - hs7903 hs7915; omega)
    have l7917 := L0 (0) (s 3 - q - 1) (by clear * - m2 hs7897; omega) (by clear * - hs7915; omega)
    have A7918 := loc2t (s 1 + q)
    have w7919 := Wc (s 1) (s 1 + q) (by ring)
    have w7920 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs7921 : s 1 + q = (s 3 + 0 * K) := by clear * - hs7915; omega
    clear A7918
    have l7922 := L3 (0) (s 1 + q) (by clear * - hs7915; omega) (by clear * - m3 hs7915; omega)
    have l7923 := L2 (0) (s 1 + q - 1) (by clear * - m0 hs7897; omega) (by clear * - hs7915; omega)
    have A7924 := loc2t (s 2 + q)
    have w7925 := Wc (s 2) (s 2 + q) (by ring)
    have w7926 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs7927 : s 2 + q = (s 5 + 0 * K) := by clear * - m2 m3 m4 m5 m6 j4 j5 j6 j8 p2 p4 p5 p6 p7 p8 g4 g5 g6 g8 w7752 hs7753 l7885 w7895 hs7897 l7898 hs7903 w7913 hs7915 l7916 w7925 w7926 A7924; rcases A7924 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7924
    have l7928 := L5 (0) (s 2 + q) (by clear * - hs7927; omega) (by clear * - m5 hs7927; omega)
    have l7929 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs7927; omega) (by clear * - hs7927; omega)
    have A7930 := loc2t (s 3 + q)
    have w7931 := Wc (s 3) (s 3 + q) (by ring)
    have w7932 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m5 m6 j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w7752 hs7753 l7885 w7895 hs7897 l7898 hs7903 hs7915 hs7927 w7931 w7932 A7930; rcases A7930 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7933 := L5 (0) (s 0 + q) (by clear * - hs7897; omega) (by clear * - m5 hs7897; omega)
    have l7934 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs7897; omega) (by clear * - hs7897; omega)
    have A7935 := loc2t (s 1 + q)
    have w7936 := Wc (s 1) (s 1 + q) (by ring)
    have w7937 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs7938 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m7 j1 j6 p1 p6 g1 g6 hs7753 w7895 hs7897 l7933 w7936 A7935; rcases A7935 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7935
    have l7939 := L5 (0) (s 1 + q) (by clear * - hs7938; omega) (by clear * - hs7938; omega)
    have l7940 := L5 (0) (s 1 + q - 1) (by clear * - hs7938; omega) (by clear * - hs7938; omega)
    have A7941 := loc2t (s 3 + q)
    have w7942 := Wc (s 3) (s 3 + q) (by ring)
    have w7943 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs7944 : s 3 + q = (s 8 + 0 * K) := by clear * - m1 m2 m3 m4 m6 m7 m8 hlast j2 j4 j6 j8 p2 p3 p4 p6 p8 p0 g2 g4 g6 g8 w7751 l7884 w7896 hs7897 l7934 hs7938 w7942 w7943 A7941; rcases A7941 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7941
    have l7945 := L8 (0) (s 3 + q) (by clear * - hs7944; omega) (by clear * - m3 m4 m6 hs7753 hs7897 hs7938; omega)
    have l7946 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs7944; omega) (by clear * - hs7944; omega)
    have A7947 := loc2t (s 4 + q)
    have w7948 := Wc (s 4) (s 4 + q) (by ring)
    have w7949 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs7950 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m3 m4 m6 hs7890 hs7897 hs7938 hs7944; omega
    clear A7947
    have l7951 := L8 (0) (s 4 + q) (by clear * - hs7950; omega) (by clear * - hs7950; omega)
    have l7952 := L8 (0) (s 4 + q - 1) (by clear * - hs7950; omega) (by clear * - hs7950; omega)
    have A7953 := loc2t (s 5 + q)
    have w7954 := Wc (s 5) (s 5 + q) (by ring)
    have w7955 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m4 m6 m7 j4 j5 p4 p5 g4 g5 hs7897 hs7938 w7942 hs7944 l7945 hs7950 w7954 A7953; rcases A7953 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7956 := L6 (0) (s 0 + q) (by clear * - hs7897; omega) (by clear * - hq1 m0 hs7753; omega)
    have l7957 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs7897; omega) (by clear * - hs7897; omega)
    have A7958 := loc2t (s 1 + q)
    have w7959 := Wc (s 1) (s 1 + q) (by ring)
    have w7960 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs7961 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 hs7890 hs7897; omega
    clear A7958
    have l7962 := L6 (0) (s 1 + q) (by clear * - hs7961; omega) (by clear * - hs7961; omega)
    have l7963 := L6 (0) (s 1 + q - 1) (by clear * - hs7961; omega) (by clear * - hs7961; omega)
    have A7964 := loc2t (s 2 + q)
    have w7965 := Wc (s 2) (s 2 + q) (by ring)
    have w7966 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs7967 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 j2 j7 j8 p2 p7 p8 g2 g7 g8 hs7897 w7959 hs7961 l7962 w7965 A7964; rcases A7964 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7964
    have l7968 := L6 (0) (s 2 + q) (by clear * - hs7967; omega) (by clear * - hs7967; omega)
    have l7969 := L6 (0) (s 2 + q - 1) (by clear * - hs7967; omega) (by clear * - hs7967; omega)
    have A7970 := loc2t (s 3 + q)
    have w7971 := Wc (s 3) (s 3 + q) (by ring)
    have w7972 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m2 m3 m4 m5 m7 m8 hlast j2 j4 j5 j7 j8 p2 p3 p4 p5 p7 p8 p0 g2 g4 g5 g7 g8 w7896 hs7897 l7957 w7959 l7962 hs7967 w7971 w7972 A7970; rcases A7970 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub7886 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs7753 : s 7 + q = (s 1 + 1 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w7751 := Wc (s 7) (s 7 + q) (by ring)
  have w7752 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l7884 := L1 (1) (s 7 + q) (by clear * - hs7753; omega) (by clear * - m1 hs7753; omega)
  have l7885 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs7753; omega) (by clear * - hs7753; omega)
  have A7887 := loc2u (s 1 - q)
  have w7888 := Wc (s 1 - q) (s 1) (by ring)
  have w7889 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs7890 : s 1 - q = (s 7 - 1 * K) := by clear * - hs7753; omega
  clear A7887
  have l7891 := L7 (-1) (s 1 - q) (by clear * - hs7753; omega) (by clear * - m7 hs7753; omega)
  have l7892 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs7753; omega) (by clear * - hs7753; omega)
  exact sub7893 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs7753 hs7890

theorem sub7749 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A7750 := loc2t (s 7 + q)
  have w7751 := Wc (s 7) (s 7 + q) (by ring)
  have w7752 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs7753 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) ∨ s 7 + q = (s 3 + 1 * K) ∨ ((s 5 + 1 * K) < s 7 + q ∧ s 7 + q < (s 6 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j4 j5 j6 j7 j8 p2 p4 p5 p6 p7 p8 g2 g4 g5 g6 g7 g8 w7751 w7752 A7750; rcases A7750 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A7750
  rcases hs7753 with hs7753 | hs7753 | hs7753 | hs7753 | hs7753 | hs7753
  ·
    have l7754 := L0 (1) (s 7 + q) (by clear * - hs7753; omega) (by clear * - hs7753; omega)
    have l7755 := L0 (1) (s 7 + q - 1) (by clear * - hs7753; omega) (by clear * - hs7753; omega)
    exact sub7756 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs7753
  ·
    have l7884 := L1 (1) (s 7 + q) (by clear * - hs7753; omega) (by clear * - m1 hs7753; omega)
    have l7885 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs7753; omega) (by clear * - hs7753; omega)
    exact sub7886 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs7753
  ·
    have l7973 := L1 (1) (s 7 + q) (by clear * - hs7753; omega) (by clear * - hs7753; omega)
    have l7974 := L1 (1) (s 7 + q - 1) (by clear * - hs7753; omega) (by clear * - hs7753; omega)
    have A7975 := loc2t (s 0 + q)
    have w7976 := Wc (s 0) (s 0 + q) (by ring)
    have w7977 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs7978 : s 0 + q = (s 6 + 0 * K) := by clear * - m0 m2 m3 m4 m5 m6 m7 m8 hlast j1 j4 j5 j6 j7 j8 p1 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g7 g8 w7752 hs7753 l7974 w7976 w7977 A7975; rcases A7975 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7975
    have l7979 := L6 (0) (s 0 + q) (by clear * - hs7978; omega) (by clear * - hq1 m0 hs7753; omega)
    have l7980 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs7978; omega) (by clear * - hs7978; omega)
    have A7981 := loc2t (s 1 + q)
    have w7982 := Wc (s 1) (s 1 + q) (by ring)
    have w7983 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs7984 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 hs7753 hs7978; omega
    clear A7981
    have l7985 := L6 (0) (s 1 + q) (by clear * - hs7984; omega) (by clear * - hs7984; omega)
    have l7986 := L6 (0) (s 1 + q - 1) (by clear * - hs7984; omega) (by clear * - hs7984; omega)
    have A7987 := loc2t (s 2 + q)
    have w7988 := Wc (s 2) (s 2 + q) (by ring)
    have w7989 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs7990 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m2 m3 m4 m5 j2 j7 j8 p2 p8 g2 g7 g8 w7752 hs7753 l7974 hs7978 hs7984 w7988 A7987; rcases A7987 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7987
    have l7991 := L6 (0) (s 2 + q) (by clear * - hs7990; omega) (by clear * - hs7990; omega)
    have l7992 := L6 (0) (s 2 + q - 1) (by clear * - hs7990; omega) (by clear * - hs7990; omega)
    have A7993 := loc2t (s 3 + q)
    have w7994 := Wc (s 3) (s 3 + q) (by ring)
    have w7995 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m2 m3 m4 m5 m7 m8 hlast j1 j4 j5 j7 j8 p1 p4 p5 p7 p8 p0 g1 g4 g5 g7 g8 w7752 l7974 w7977 hs7978 l7980 w7988 hs7990 l7991 w7994 A7993; rcases A7993 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l7996 := L2 (1) (s 7 + q) (by clear * - hs7753; omega) (by clear * - hs7753; omega)
    have l7997 := L2 (1) (s 7 + q - 1) (by clear * - hs7753; omega) (by clear * - hs7753; omega)
    have A7998 := loc2t (s 3 + q)
    have w7999 := Wc (s 3) (s 3 + q) (by ring)
    have w8000 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs8001 : s 3 + q = (s 8 + 0 * K) ∨ s 3 + q = (s 1 + 1 * K) := by clear * - m0 m1 m3 m4 m5 m6 m7 m8 hlast j4 j5 j6 j7 j8 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 g8 w7751 w7752 hs7753 l7996 l7997 w7999 w8000 A7998; rcases A7998 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A7998
    rcases hs8001 with hs8001 | hs8001
    ·
      have l8002 := L8 (0) (s 3 + q) (by clear * - hs8001; omega) (by clear * - m8 hlast hs8001; omega)
      have l8003 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs8001; omega) (by clear * - hs8001; omega)
      have A8004 := loc2t (s 8 + q)
      have w8005 := Wc (s 8) (s 8 + q) (by ring)
      have w8006 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      exfalso; (clear * - hq1 m0 m1 m3 m4 m5 m6 m7 m8 hlast j4 j5 j6 p4 p5 p6 p7 g4 g5 g6 w7752 hs7753 l7997 w7999 hs8001 l8002 w8005 A8004; rcases A8004 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l8007 := L1 (1) (s 3 + q) (by clear * - hs8001; omega) (by clear * - m1 hs8001; omega)
      have l8008 := L0 (1) (s 3 + q - 1) (by clear * - m0 hs8001; omega) (by clear * - hs8001; omega)
      have A8009 := loc2t (s 0 + q)
      have w8010 := Wc (s 0) (s 0 + q) (by ring)
      have w8011 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      exfalso; (clear * - hq1 m0 m1 m3 m4 m5 m7 m8 hlast j7 j8 p8 p0 g7 g8 w7752 hs7753 l7997 hs8001 w8011 A8009; rcases A8009 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8012 := L3 (1) (s 7 + q) (by clear * - hs7753; omega) (by clear * - m3 hs7753; omega)
    have l8013 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs7753; omega) (by clear * - hs7753; omega)
    have A8014 := loc2t (s 0 + q)
    have w8015 := Wc (s 0) (s 0 + q) (by ring)
    have w8016 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs8017 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m7 m8 hlast j0 j1 j2 j4 j5 j6 j8 k2 p1 p2 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g8 w7751 w7752 hs7753 l8012 l8013 w8015 w8016 A8014; rcases A8014 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8014
    have l8018 := L4 (0) (s 0 + q) (by clear * - hs8017; omega) (by clear * - m4 hs8017; omega)
    have l8019 := L3 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs7753; omega) (by clear * - hs8017; omega)
    have A8020 := loc2t (s 1 + q)
    have w8021 := Wc (s 1) (s 1 + q) (by ring)
    have w8022 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs8023 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m7 m8 hlast j1 j5 j6 p1 p5 p6 g1 g5 g6 hs7753 w8015 hs8017 l8018 w8021 A8020; rcases A8020 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8020
    have l8024 := L4 (0) (s 1 + q) (by clear * - hs8023; omega) (by clear * - hs8023; omega)
    have l8025 := L4 (0) (s 1 + q - 1) (by clear * - hs8023; omega) (by clear * - hs8023; omega)
    have A8026 := loc2t (s 2 + q)
    have w8027 := Wc (s 2) (s 2 + q) (by ring)
    have w8028 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8029 : s 2 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m7 m8 hlast j1 j5 j6 p1 p2 p5 p6 p7 g1 g5 g6 w7752 hs7753 l8013 w8015 l8018 w8027 w8028 A8026; rcases A8026 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8026
    have l8030 := L5 (0) (s 2 + q) (by clear * - hs8029; omega) (by clear * - m5 hs8029; omega)
    have l8031 := L4 (0) (s 2 + q - 1) (by clear * - m1 hs8023; omega) (by clear * - hs8029; omega)
    have A8032 := loc2t (s 3 + q)
    have w8033 := Wc (s 3) (s 3 + q) (by ring)
    have w8034 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m2 m7 m8 hlast j4 j5 j6 p4 p5 p6 g4 g5 g6 hs7753 hs8023 hs8029 w8033 A8032; rcases A8032 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8035 := L5 (1) (s 7 + q) (by clear * - hs7753; omega) (by clear * - hs7753; omega)
    have l8036 := L5 (1) (s 7 + q - 1) (by clear * - hs7753; omega) (by clear * - hs7753; omega)
    have A8037 := loc2t (s 0 + q)
    have w8038 := Wc (s 0) (s 0 + q) (by ring)
    have w8039 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m7 m8 hlast j7 j8 p7 p8 p0 g7 g8 w7752 hs7753 l8036 w8039 A8037; rcases A8037 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub8040 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A8041 := loc2t (s 6 + q)
  have w8042 := Wc (s 6) (s 6 + q) (by ring)
  have w8043 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs8044 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) ∨ s 6 + q = (s 3 + 1 * K) ∨ ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j4 j5 j6 j7 j8 p2 p4 p5 p6 p7 p8 p0 g0 g2 g4 g5 g6 g7 g8 w8042 w8043 A8041; rcases A8041 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8041
  rcases hs8044 with hs8044 | hs8044 | hs8044 | hs8044 | hs8044 | hs8044
  ·
    have l8045 := L7 (0) (s 6 + q) (by clear * - hs8044; omega) (by clear * - hs8044; omega)
    have l8046 := L7 (0) (s 6 + q - 1) (by clear * - hs8044; omega) (by clear * - hs8044; omega)
    have A8047 := loc2t (s 1 + q)
    have w8048 := Wc (s 1) (s 1 + q) (by ring)
    have w8049 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs8050 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j1 j2 j4 j5 j7 j8 k2 p1 p2 p4 p5 p6 p7 p8 p0 g0 g1 g4 g5 g7 g8 w8043 hs8044 l8046 w8048 w8049 A8047; rcases A8047 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8047
    have l8051 := L2 (0) (s 1 + q) (by clear * - hs8050; omega) (by clear * - hs8050; omega)
    have l8052 := L2 (0) (s 1 + q - 1) (by clear * - hs8050; omega) (by clear * - hs8050; omega)
    have A8053 := loc2t (s 2 + q)
    have w8054 := Wc (s 2) (s 2 + q) (by ring)
    have w8055 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8056 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by clear * - m0 m3 m4 m5 m6 m8 hlast j0 j1 j2 j4 j5 j6 j8 k2 p1 p2 p4 p5 p6 p8 p0 g1 g4 g5 g6 g8 w8043 hs8044 l8046 w8049 hs8050 l8052 w8054 A8053; rcases A8053 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8053
    have l8057 := L2 (0) (s 2 + q) (by clear * - hs8056; omega) (by clear * - hs8056; omega)
    have l8058 := L2 (0) (s 2 + q - 1) (by clear * - hs8056; omega) (by clear * - hs8056; omega)
    have A8059 := loc2t (s 0 + q)
    have w8060 := Wc (s 0) (s 0 + q) (by ring)
    have w8061 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs8062 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m4 m5 m8 hlast hs8044 hs8056; omega
    clear A8059
    have l8063 := L2 (0) (s 0 + q) (by clear * - hs8062; omega) (by clear * - hs8062; omega)
    have l8064 := L2 (0) (s 0 + q - 1) (by clear * - hs8062; omega) (by clear * - hs8062; omega)
    have A8065 := loc2t (s 3 + q)
    have w8066 := Wc (s 3) (s 3 + q) (by ring)
    have w8067 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m3 m4 m5 m8 hlast j0 j4 j5 j8 p1 p3 p4 p5 p6 p8 p0 g0 g4 g5 g8 w8043 hs8044 l8046 w8049 l8052 hs8056 w8066 w8067 A8065; rcases A8065 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8068 := L1 (1) (s 6 + q) (by clear * - hs8044; omega) (by clear * - m1 hs8044; omega)
    have l8069 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs8044; omega) (by clear * - hs8044; omega)
    have A8070 := loc2t (s 1 + q)
    have w8071 := Wc (s 1) (s 1 + q) (by ring)
    have w8072 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m6 m7 m8 hlast j0 j2 j3 j5 j7 j8 k2 p1 p2 p3 p5 p7 p8 p0 g0 g3 g5 g7 g8 w8042 hs8044 l8068 w8071 w8072 A8070; rcases A8070 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8073 := L1 (1) (s 6 + q) (by clear * - hs8044; omega) (by clear * - hs8044; omega)
    have l8074 := L1 (1) (s 6 + q - 1) (by clear * - hs8044; omega) (by clear * - hs8044; omega)
    have A8075 := loc2t (s 0 + q)
    have w8076 := Wc (s 0) (s 0 + q) (by ring)
    have w8077 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m2 m3 m4 m6 m7 m8 hlast j0 j2 j4 j5 j7 j8 k2 p2 p4 p5 p6 p7 p8 p0 g0 g4 g5 g7 g8 w8042 w8043 hs8044 l8073 l8074 w8076 A8075; rcases A8075 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8078 := L2 (1) (s 6 + q) (by clear * - hs8044; omega) (by clear * - hs8044; omega)
    have l8079 := L2 (1) (s 6 + q - 1) (by clear * - hs8044; omega) (by clear * - hs8044; omega)
    have A8080 := loc2t (s 0 + q)
    have w8081 := Wc (s 0) (s 0 + q) (by ring)
    have w8082 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m3 m4 m6 m7 m8 hlast j0 j3 j4 j7 j8 k4 p3 p4 p6 p7 p8 p0 g0 g3 g7 g8 w8042 w8043 hs8044 l8078 l8079 w8081 A8080; rcases A8080 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8083 := L3 (1) (s 6 + q) (by clear * - hs8044; omega) (by clear * - m3 hs8044; omega)
    have l8084 := L2 (1) (s 6 + q - 1) (by clear * - m2 hs8044; omega) (by clear * - hs8044; omega)
    have A8085 := loc2t (s 1 + q)
    have w8086 := Wc (s 1) (s 1 + q) (by ring)
    have w8087 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs8088 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m6 m7 m8 hlast j0 j4 j7 j8 k4 p1 p4 p7 p8 p0 g0 g7 g8 w8042 hs8044 l8083 w8087 A8085; rcases A8085 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8085
    have l8089 := L5 (0) (s 1 + q) (by clear * - hs8088; omega) (by clear * - hs8088; omega)
    have l8090 := L5 (0) (s 1 + q - 1) (by clear * - hs8088; omega) (by clear * - hs8088; omega)
    have A8091 := loc2t (s 2 + q)
    have w8092 := Wc (s 2) (s 2 + q) (by ring)
    have w8093 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8094 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hq1 m1 m2 hs8044 hs8088; omega
    clear A8091
    have l8095 := L5 (0) (s 2 + q) (by clear * - hs8094; omega) (by clear * - hs8094; omega)
    have l8096 := L5 (0) (s 2 + q - 1) (by clear * - hs8094; omega) (by clear * - hs8094; omega)
    have A8097 := loc2t (s 3 + q)
    have w8098 := Wc (s 3) (s 3 + q) (by ring)
    have w8099 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m6 m7 m8 hlast j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 hs8044 w8086 l8089 w8098 w8099 A8097; rcases A8097 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8100 := L4 (1) (s 6 + q) (by clear * - hs8044; omega) (by clear * - hs8044; omega)
    have l8101 := L4 (1) (s 6 + q - 1) (by clear * - hs8044; omega) (by clear * - hs8044; omega)
    have A8102 := loc2t (s 0 + q)
    have w8103 := Wc (s 0) (s 0 + q) (by ring)
    have w8104 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m6 m7 m8 hlast j0 j5 j7 j8 k5 p5 p7 p8 p0 g0 g7 g8 w8042 hs8044 l8100 w8103 A8102; rcases A8102 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
