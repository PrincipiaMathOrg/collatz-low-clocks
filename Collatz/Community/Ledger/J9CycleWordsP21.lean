import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 21

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-++-++++-, -++-+++++, -+++-----, -+++----+, -+++---+-, -+++---++, -+++--+--, -+++--+-+, -+++--++-, -+++--+++, -+++-+---, -+++-+--+, -+++-+-+-, -+++-+-++, -+++-++--, -+++-++-+, -+++-+++-, -+++-++++, -++++----, -++++---+, -++++--+-, -++++--++, -++++-+--, -++++-+-+, -++++-++-, -++++-+++, -+++++--- of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub13516 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13517 := loc2t (s 0 + q)
  have w13518 := Wc (s 0) (s 0 + q) (by ring)
  have w13519 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13520 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hA m0 m1 m2 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g5 g6 g7 w13518 w13519 A13517; rcases A13517 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13517
  have l13521 := L3 (0) (s 0 + q) (by clear * - hs13520; omega) (by clear * - m3 hs13520; omega)
  have l13522 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs13520; omega) (by clear * - hs13520; omega)
  have A13523 := loc2t (s 3 + q)
  have w13524 := Wc (s 3) (s 3 + q) (by ring)
  have w13525 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA j1 j2 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g5 g6 g7 w13518 w13519 hs13520 l13521 l13522 w13524 w13525 A13523; rcases A13523 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13526 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13527 := loc2t (s 0 + q)
  have w13528 := Wc (s 0) (s 0 + q) (by ring)
  have w13529 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13530 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hA m0 m1 m2 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g4 g5 g6 g7 g8 w13528 w13529 A13527; rcases A13527 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13527
  have l13531 := L3 (0) (s 0 + q) (by clear * - hs13530; omega) (by clear * - m3 hs13530; omega)
  have l13532 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs13530; omega) (by clear * - hs13530; omega)
  have A13533 := loc2t (s 3 + q)
  have w13534 := Wc (s 3) (s 3 + q) (by ring)
  have w13535 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA j1 j2 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g5 g6 g7 w13528 w13529 hs13530 l13531 l13532 w13534 w13535 A13533; rcases A13533 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13536 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13537 := loc2t (s 1 + q)
  have w13538 := Wc (s 1) (s 1 + q) (by ring)
  have w13539 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs13540 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j6 j7 j8 p1 p2 p4 p5 p6 p7 p8 p0 g0 g1 g2 g4 g5 g6 g7 g8 w13538 w13539 A13537; rcases A13537 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13537
  have l13541 := L8 (0) (s 1 + q) (by clear * - hs13540; omega) (by clear * - hs13540; omega)
  have l13542 := L8 (0) (s 1 + q - 1) (by clear * - hs13540; omega) (by clear * - hs13540; omega)
  have A13543 := loc2t (s 2 + q)
  have w13544 := Wc (s 2) (s 2 + q) (by ring)
  have w13545 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 g1 g2 w13539 hs13540 l13542 w13544 A13543; rcases A13543 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13546 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13547 := loc2t (s 3 + q)
  have w13548 := Wc (s 3) (s 3 + q) (by ring)
  have w13549 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs13550 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g3 g4 g5 g6 g7 w13548 w13549 A13547; rcases A13547 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13547
  rcases hs13550 with hs13550 | hs13550 | hs13550
  ·
    have l13551 := L4 (0) (s 3 + q) (by clear * - hs13550; omega) (by clear * - hs13550; omega)
    have l13552 := L4 (0) (s 3 + q - 1) (by clear * - hs13550; omega) (by clear * - hs13550; omega)
    have A13553 := loc2t (s 0 + q)
    have w13554 := Wc (s 0) (s 0 + q) (by ring)
    have w13555 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs13556 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) := by clear * - hA m0 m1 m2 m5 m6 m7 m8 hlast j1 j2 j3 p1 p2 p3 g1 g2 g3 w13548 hs13550 l13551 w13554 A13553; rcases A13553 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13553
    have l13557 := L0 (0) (s 0 + q) (by clear * - hs13556; omega) (by clear * - hs13556; omega)
    have l13558 := L0 (0) (s 0 + q - 1) (by clear * - hs13556; omega) (by clear * - hs13556; omega)
    have A13559 := loc2t (s 1 + q)
    have w13560 := Wc (s 1) (s 1 + q) (by ring)
    have w13561 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m5 m6 m7 m8 hlast j1 j2 j3 p2 p3 g1 g2 g3 w13548 hs13550 l13551 hs13556 w13561 A13559; rcases A13559 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13562 := L8 (0) (s 3 + q) (by clear * - hs13550; omega) (by clear * - m8 hlast hs13550; omega)
    have l13563 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs13550; omega) (by clear * - hs13550; omega)
    have A13564 := loc2t (s 0 + q)
    have w13565 := Wc (s 0) (s 0 + q) (by ring)
    have w13566 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m8 hlast j1 j2 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g5 g6 g7 w13548 w13549 hs13550 l13562 l13563 w13565 w13566 A13564; rcases A13564 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13567 := L8 (0) (s 3 + q) (by clear * - hs13550; omega) (by clear * - hs13550; omega)
    have l13568 := L8 (0) (s 3 + q - 1) (by clear * - hs13550; omega) (by clear * - hs13550; omega)
    have A13569 := loc2t (s 8 + q)
    have w13570 := Wc (s 8) (s 8 + q) (by ring)
    have w13571 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs13572 : s 8 + q = (s 2 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 p8 g2 g3 g4 g5 g6 g7 w13548 w13549 hs13550 l13567 l13568 w13570 w13571 A13569; rcases A13569 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13569
    have l13573 := L2 (1) (s 8 + q) (by clear * - hs13572; omega) (by clear * - hq1 hs13550; omega)
    have l13574 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs13572; omega) (by clear * - hs13572; omega)
    have A13575 := loc2t (s 0 + q)
    have w13576 := Wc (s 0) (s 0 + q) (by ring)
    have w13577 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 j1 j4 j5 j6 j7 p1 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g7 w13548 hs13550 l13567 w13571 hs13572 l13574 w13576 w13577 A13575; rcases A13575 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13578 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13579 := loc2t (s 3 + q)
  have w13580 := Wc (s 3) (s 3 + q) (by ring)
  have w13581 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs13582 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j3 j4 j5 j6 j8 p1 p2 p3 p4 p5 p6 p8 g1 g2 g3 g4 g5 g6 g8 w13580 w13581 A13579; rcases A13579 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13579
  rcases hs13582 with hs13582 | hs13582 | hs13582 | hs13582
  ·
    have l13583 := L4 (0) (s 3 + q) (by clear * - hs13582; omega) (by clear * - hs13582; omega)
    have l13584 := L4 (0) (s 3 + q - 1) (by clear * - hs13582; omega) (by clear * - hs13582; omega)
    have A13585 := loc2t (s 0 + q)
    have w13586 := Wc (s 0) (s 0 + q) (by ring)
    have w13587 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs13588 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) := by clear * - hA m0 m1 m2 m5 m6 m7 m8 hlast j1 j2 j3 p1 p2 p3 g1 g2 g3 w13580 hs13582 l13583 w13586 A13585; rcases A13585 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13585
    have l13589 := L0 (0) (s 0 + q) (by clear * - hs13588; omega) (by clear * - hs13588; omega)
    have l13590 := L0 (0) (s 0 + q - 1) (by clear * - hs13588; omega) (by clear * - hs13588; omega)
    have A13591 := loc2t (s 1 + q)
    have w13592 := Wc (s 1) (s 1 + q) (by ring)
    have w13593 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m5 m6 m7 m8 hlast j1 j2 j3 p2 p3 g1 g2 g3 w13580 hs13582 l13583 hs13588 w13593 A13591; rcases A13591 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13594 := L7 (0) (s 3 + q) (by clear * - hs13582; omega) (by clear * - m7 hs13582; omega)
    have l13595 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs13582; omega) (by clear * - hs13582; omega)
    have A13596 := loc2t (s 0 + q)
    have w13597 := Wc (s 0) (s 0 + q) (by ring)
    have w13598 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j6 j8 k8 p1 p2 p3 p4 p5 p6 p8 p0 g1 g2 g4 g5 g6 w13580 w13581 hs13582 l13594 l13595 w13597 w13598 A13596; rcases A13596 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13599 := L7 (0) (s 3 + q) (by clear * - hs13582; omega) (by clear * - hs13582; omega)
    have l13600 := L7 (0) (s 3 + q - 1) (by clear * - hs13582; omega) (by clear * - hs13582; omega)
    have A13601 := loc2t (s 7 + q)
    have w13602 := Wc (s 7) (s 7 + q) (by ring)
    have w13603 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs13604 : s 7 + q = (s 2 + 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m8 hlast j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p7 g1 g2 g3 g4 g5 g6 w13580 hs13582 l13599 w13602 w13603 A13601; rcases A13601 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13601
    have l13605 := L2 (1) (s 7 + q) (by clear * - hs13604; omega) (by clear * - hq1 hs13582; omega)
    have l13606 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs13604; omega) (by clear * - hs13604; omega)
    have A13607 := loc2t (s 0 + q)
    have w13608 := Wc (s 0) (s 0 + q) (by ring)
    have w13609 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs13610 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m3 m4 m5 m8 hlast j0 j1 j4 j5 j6 j8 k8 p1 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 w13580 hs13582 l13599 w13603 hs13604 l13606 w13608 w13609 A13607; rcases A13607 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13607
    have l13611 := L6 (0) (s 0 + q) (by clear * - hs13610; omega) (by clear * - hq1 m0 m1 hs13604; omega)
    have l13612 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs13610; omega) (by clear * - hs13610; omega)
    have A13613 := loc2t (s 1 + q)
    have w13614 := Wc (s 1) (s 1 + q) (by ring)
    have w13615 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13616 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 hs13604 hs13610; omega
    clear A13613
    have l13617 := L6 (0) (s 1 + q) (by clear * - hs13616; omega) (by clear * - hs13616; omega)
    have l13618 := L6 (0) (s 1 + q - 1) (by clear * - hs13616; omega) (by clear * - hs13616; omega)
    have A13619 := loc2t (s 2 + q)
    have w13620 := Wc (s 2) (s 2 + q) (by ring)
    have w13621 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m3 m4 m5 j1 j2 p2 g1 g2 hs13582 hs13604 hs13610 w13615 hs13616 l13618 w13620 A13619; rcases A13619 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13622 := L8 (0) (s 3 + q) (by clear * - hs13582; omega) (by clear * - hs13582; omega)
    have l13623 := L8 (0) (s 3 + q - 1) (by clear * - hs13582; omega) (by clear * - hs13582; omega)
    have A13624 := loc2t (s 7 + q)
    have w13625 := Wc (s 7) (s 7 + q) (by ring)
    have w13626 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 j4 j5 j6 j8 p2 p3 p4 p5 p6 p7 p8 g2 g3 g4 g5 g6 g8 w13580 hs13582 l13622 w13625 w13626 A13624; rcases A13624 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13627 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13628 := loc2t (s 0 + q)
  have w13629 := Wc (s 0) (s 0 + q) (by ring)
  have w13630 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13631 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g7 g8 w13629 w13630 A13628; rcases A13628 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13628
  rcases hs13631 with hs13631 | hs13631 | hs13631
  ·
    have l13632 := L4 (0) (s 0 + q) (by clear * - hs13631; omega) (by clear * - m4 hs13631; omega)
    have l13633 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs13631; omega) (by clear * - hs13631; omega)
    have A13634 := loc2t (s 4 + q)
    have w13635 := Wc (s 4) (s 4 + q) (by ring)
    have w13636 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA j1 j2 j3 j5 j6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g3 g5 g6 w13629 w13630 hs13631 l13632 l13633 w13635 w13636 A13634; rcases A13634 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13637 := L5 (0) (s 0 + q) (by clear * - hs13631; omega) (by clear * - m5 hs13631; omega)
    have l13638 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs13631; omega) (by clear * - hs13631; omega)
    have A13639 := loc2t (s 4 + q)
    have w13640 := Wc (s 4) (s 4 + q) (by ring)
    have w13641 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs13642 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j1 j2 j3 j4 j6 j8 p1 p2 p3 p4 p6 p8 p0 g1 g2 g3 g4 g6 g8 w13629 w13630 hs13631 l13637 l13638 w13641 A13639; rcases A13639 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13639
    have l13643 := L8 (0) (s 4 + q) (by clear * - hs13642; omega) (by clear * - hs13642; omega)
    have l13644 := L8 (0) (s 4 + q - 1) (by clear * - hs13642; omega) (by clear * - hs13642; omega)
    have A13645 := loc2t (s 5 + q)
    have w13646 := Wc (s 5) (s 5 + q) (by ring)
    have w13647 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 j3 p1 p2 p3 p4 g1 g2 g3 w13629 hs13631 l13637 w13641 hs13642 l13644 w13646 A13645; rcases A13645 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13648 := L6 (0) (s 0 + q) (by clear * - hs13631; omega) (by clear * - m6 hs13631; omega)
    have l13649 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs13631; omega) (by clear * - hs13631; omega)
    have A13650 := loc2t (s 3 + q)
    have w13651 := Wc (s 3) (s 3 + q) (by ring)
    have w13652 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 j4 j5 j6 j8 p4 p5 p6 p8 p0 g4 g5 g6 g8 w13630 hs13631 l13649 w13651 A13650; rcases A13650 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13653 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13654 := loc2t (s 1 + q)
  have w13655 := Wc (s 1) (s 1 + q) (by ring)
  have w13656 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs13657 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j7 j8 p1 p2 p3 p5 p7 p8 p0 g0 g1 g2 g3 g5 g7 g8 w13655 w13656 A13654; rcases A13654 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13654
  rcases hs13657 with hs13657 | hs13657 | hs13657 | hs13657
  ·
    have l13658 := L4 (0) (s 1 + q) (by clear * - hs13657; omega) (by clear * - hs13657; omega)
    have l13659 := L4 (0) (s 1 + q - 1) (by clear * - hs13657; omega) (by clear * - hs13657; omega)
    have A13660 := loc2t (s 0 + q)
    have w13661 := Wc (s 0) (s 0 + q) (by ring)
    have w13662 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs13663 : s 0 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k4 p2 p3 p4 g1 g2 g3 w13656 hs13657 l13659 w13661 w13662 A13660; rcases A13660 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13660
    have l13664 := L4 (0) (s 0 + q) (by clear * - hs13663; omega) (by clear * - m0 hs13657; omega)
    have l13665 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs13663; omega) (by clear * - hs13663; omega)
    have A13666 := loc2t (s 2 + q)
    have w13667 := Wc (s 2) (s 2 + q) (by ring)
    have w13668 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j1 j2 j3 j5 j7 j8 p1 p2 p3 p5 p7 p8 p0 g1 g2 g3 g5 g7 g8 w13656 hs13657 l13659 w13662 l13665 w13667 w13668 A13666; rcases A13666 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13669 := L5 (0) (s 1 + q) (by clear * - hs13657; omega) (by clear * - hs13657; omega)
    have l13670 := L5 (0) (s 1 + q - 1) (by clear * - hs13657; omega) (by clear * - hs13657; omega)
    have A13671 := loc2t (s 0 + q)
    have w13672 := Wc (s 0) (s 0 + q) (by ring)
    have w13673 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs13674 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m6 m7 j0 j1 j2 j3 j4 j5 k4 k5 p1 p2 p3 p4 p5 g1 g2 g3 g5 w13655 w13656 hs13657 l13669 l13670 w13672 w13673 A13671; rcases A13671 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13671
    have l13675 := L5 (0) (s 0 + q) (by clear * - hs13674; omega) (by clear * - m0 hs13657; omega)
    have l13676 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs13674; omega) (by clear * - hs13674; omega)
    have A13677 := loc2t (s 5 + q)
    have w13678 := Wc (s 5) (s 5 + q) (by ring)
    have w13679 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs13680 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m6 m7 j0 j1 j2 j3 j4 j5 j7 j8 k4 k5 p1 p2 p3 p4 p5 p7 p8 p0 g1 g2 g3 g7 g8 w13656 hs13657 l13670 hs13674 w13678 A13677; rcases A13677 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13677
    have l13681 := L5 (0) (s 5 + q) (by clear * - hs13680; omega) (by clear * - hs13680; omega)
    have l13682 := L5 (0) (s 5 + q - 1) (by clear * - hs13680; omega) (by clear * - hs13680; omega)
    have A13683 := loc2t (s 2 + q)
    have w13684 := Wc (s 2) (s 2 + q) (by ring)
    have w13685 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j2 p2 g1 g2 w13656 l13670 hs13674 hs13680 w13684 A13683; rcases A13683 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13686 := L6 (0) (s 1 + q) (by clear * - hs13657; omega) (by clear * - m6 hs13657; omega)
    have l13687 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs13657; omega) (by clear * - hs13657; omega)
    have A13688 := loc2t (s 0 + q)
    have w13689 := Wc (s 0) (s 0 + q) (by ring)
    have w13690 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs13691 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 j0 j2 j3 j4 j5 j7 j8 k4 k5 p1 p2 p3 p4 p5 p7 p8 p0 g2 g3 g7 g8 w13655 w13656 l13686 l13687 w13689 w13690 A13688; rcases A13688 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13688
    have l13692 := L5 (0) (s 0 + q) (by clear * - hs13691; omega) (by clear * - m0 hs13657; omega)
    have l13693 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs13691; omega) (by clear * - hs13691; omega)
    have A13694 := loc2t (s 2 + q)
    have w13695 := Wc (s 2) (s 2 + q) (by ring)
    have w13696 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs13697 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j2 j7 j8 p2 p7 p8 g2 g7 g8 w13655 hs13657 l13686 hs13691 w13695 A13694; rcases A13694 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13694
    have l13698 := L6 (0) (s 2 + q) (by clear * - hs13697; omega) (by clear * - hs13697; omega)
    have l13699 := L6 (0) (s 2 + q - 1) (by clear * - hs13697; omega) (by clear * - hs13697; omega)
    have A13700 := loc2t (s 3 + q)
    have w13701 := Wc (s 3) (s 3 + q) (by ring)
    have w13702 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 j2 j3 j7 j8 p2 p3 p7 p8 g2 g3 g7 g8 w13655 hs13657 l13686 hs13691 hs13697 w13701 A13700; rcases A13700 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13703 := L8 (0) (s 1 + q) (by clear * - hs13657; omega) (by clear * - hs13657; omega)
    have l13704 := L8 (0) (s 1 + q - 1) (by clear * - hs13657; omega) (by clear * - hs13657; omega)
    have A13705 := loc2t (s 2 + q)
    have w13706 := Wc (s 2) (s 2 + q) (by ring)
    have w13707 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 g1 g2 w13656 hs13657 l13704 w13706 A13705; rcases A13705 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13708 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13709 := loc2t (s 0 + q)
  have w13710 := Wc (s 0) (s 0 + q) (by ring)
  have w13711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13712 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g6 g8 w13710 w13711 A13709; rcases A13709 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13709
  rcases hs13712 with hs13712 | hs13712 | hs13712
  ·
    have l13713 := L4 (0) (s 0 + q) (by clear * - hs13712; omega) (by clear * - m4 hs13712; omega)
    have l13714 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs13712; omega) (by clear * - hs13712; omega)
    have A13715 := loc2t (s 4 + q)
    have w13716 := Wc (s 4) (s 4 + q) (by ring)
    have w13717 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs13718 : s 4 + q = (s 7 + 0 * K) := by clear * - hq1 hA m4 m5 m6 j1 j2 j3 j5 p1 p2 p3 p4 p5 p0 g1 g2 g3 g5 w13710 w13711 hs13712 l13713 l13714 w13716 w13717 A13715; rcases A13715 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13715
    have l13719 := L7 (0) (s 4 + q) (by clear * - hs13718; omega) (by clear * - m7 hs13718; omega)
    have l13720 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs13718; omega) (by clear * - hs13718; omega)
    have A13721 := loc2t (s 1 + q)
    have w13722 := Wc (s 1) (s 1 + q) (by ring)
    have w13723 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13724 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m7 m8 hlast j1 j2 j3 j5 p1 p2 p3 p4 p5 g1 g2 g3 g5 w13710 l13713 w13717 hs13718 l13720 w13722 w13723 A13721; rcases A13721 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13721
    have l13725 := L4 (0) (s 1 + q) (by clear * - hs13724; omega) (by clear * - hs13724; omega)
    have l13726 := L4 (0) (s 1 + q - 1) (by clear * - hs13724; omega) (by clear * - hs13724; omega)
    have A13727 := loc2t (s 2 + q)
    have w13728 := Wc (s 2) (s 2 + q) (by ring)
    have w13729 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m7 m8 hlast j1 j2 j3 j5 p1 p2 p3 p4 p5 g1 g2 g3 g5 w13710 l13713 w13717 hs13718 l13720 hs13724 w13728 w13729 A13727; rcases A13727 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13730 := L5 (0) (s 0 + q) (by clear * - hs13712; omega) (by clear * - m5 hs13712; omega)
    have l13731 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs13712; omega) (by clear * - hs13712; omega)
    have A13732 := loc2u (s 0 - q)
    have w13733 := Wc (s 0 - q) (s 0) (by ring)
    have w13734 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs13735 : s 0 - q = (s 7 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 k4 k5 p1 p2 p3 p4 p5 p0 g1 g2 g3 w13710 hs13712 l13730 w13733 w13734 A13732; rcases A13732 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13732
    have l13736 := L7 (-1) (s 0 - q) (by clear * - hs13735; omega) (by clear * - m7 hs13735; omega)
    have l13737 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs13735; omega) (by clear * - hs13735; omega)
    have A13738 := loc2t (s 5 + q)
    have w13739 := Wc (s 5) (s 5 + q) (by ring)
    have w13740 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs13741 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 p0 g1 g2 g3 w13710 w13711 hs13712 l13730 l13731 hs13735 w13739 A13738; rcases A13738 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13738
    have l13742 := L7 (0) (s 5 + q) (by clear * - hs13741; omega) (by clear * - hs13741; omega)
    have l13743 := L7 (0) (s 5 + q - 1) (by clear * - hs13741; omega) (by clear * - hs13741; omega)
    have A13744 := loc2t (s 3 + q)
    have w13745 := Wc (s 3) (s 3 + q) (by ring)
    have w13746 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13747 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j1 j2 j3 p1 p2 p3 p5 g1 g2 g3 w13710 l13730 w13733 hs13735 l13736 w13740 hs13741 l13743 w13745 w13746 A13744; rcases A13744 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13744
    have l13748 := L6 (0) (s 3 + q) (by clear * - hs13747; omega) (by clear * - hs13747; omega)
    have l13749 := L6 (0) (s 3 + q - 1) (by clear * - hs13747; omega) (by clear * - hs13747; omega)
    have A13750 := loc2t (s 1 + q)
    have w13751 := Wc (s 1) (s 1 + q) (by ring)
    have w13752 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13753 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m5 m8 hlast j1 j2 j3 p2 p3 g1 g2 g3 hs13712 hs13741 w13745 hs13747 l13748 w13751 w13752 A13750; rcases A13750 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13750
    have l13754 := L5 (0) (s 1 + q) (by clear * - hs13753; omega) (by clear * - hs13753; omega)
    have l13755 := L5 (0) (s 1 + q - 1) (by clear * - hs13753; omega) (by clear * - hs13753; omega)
    have A13756 := loc2t (s 2 + q)
    have w13757 := Wc (s 2) (s 2 + q) (by ring)
    have w13758 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs13759 : s 2 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m3 j1 j2 j3 p1 p2 p3 g1 g2 g3 w13710 l13730 hs13735 hs13741 w13745 hs13747 l13748 hs13753 w13757 w13758 A13756; rcases A13756 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13756
    have l13760 := L6 (0) (s 2 + q) (by clear * - hs13759; omega) (by clear * - m2 hs13747; omega)
    have l13761 := L5 (0) (s 2 + q - 1) (by clear * - m1 hs13753; omega) (by clear * - hs13759; omega)
    have A13762 := loc2t (s 4 + q)
    have w13763 := Wc (s 4) (s 4 + q) (by ring)
    have w13764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs13765 : s 4 + q = (s 7 + 0 * K) := by clear * - m0 m3 m4 j1 j2 j3 p1 p2 p3 p4 p5 g1 g2 g3 w13733 hs13735 l13736 w13740 l13743 hs13747 hs13753 w13763 w13764 A13762; rcases A13762 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13762
    have l13766 := L7 (0) (s 4 + q) (by clear * - hs13765; omega) (by clear * - m4 hs13741; omega)
    have l13767 := L6 (0) (s 4 + q - 1) (by clear * - m3 hs13747; omega) (by clear * - hs13765; omega)
    have A13768 := loc2t (s 6 + q)
    have w13769 := Wc (s 6) (s 6 + q) (by ring)
    have w13770 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs13771 : s 6 + q = (s 8 + 0 * K) := by clear * - m0 m1 j1 j2 j3 p1 p2 p3 p6 g1 g2 g3 w13710 l13730 hs13735 hs13741 w13745 hs13747 l13748 hs13753 w13769 w13770 A13768; rcases A13768 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13768
    have l13772 := L8 (0) (s 6 + q) (by clear * - hs13771; omega) (by clear * - hs13735 hs13747; omega)
    have l13773 := L7 (0) (s 6 + q - 1) (by clear * - m5 hs13741; omega) (by clear * - hs13771; omega)
    have A13774 := loc2t (s 7 + q)
    have w13775 := Wc (s 7) (s 7 + q) (by ring)
    have w13776 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs13777 : s 7 + q = (s 0 + 1 * K) := by clear * - hs13735; omega
    clear A13774
    have l13778 := L0 (1) (s 7 + q) (by clear * - hs13735; omega) (by clear * - m0 hs13735; omega)
    have l13779 := L8 (0) (s 7 + q - 1) (by clear * - m8 hlast hs13777; omega) (by clear * - hs13735; omega)
    have A13780 := loc2t (s 8 + q)
    have w13781 := Wc (s 8) (s 8 + q) (by ring)
    have w13782 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs13783 : ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) := by clear * - hA m6 hs13712 hs13735 hs13753 hs13765 hs13771; omega
    clear A13780
    have l13784 := L4 (1) (s 8 + q) (by clear * - hs13783; omega) (by clear * - hs13783; omega)
    have l13785 := L4 (1) (s 8 + q - 1) (by clear * - hs13783; omega) (by clear * - hs13783; omega)
    have A13786 := loc2u (s 1 - q)
    have w13787 := Wc (s 1 - q) (s 1) (by ring)
    have w13788 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs13789 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by clear * - m0 m1 m2 m3 hs13735 hs13783; omega
    clear A13786
    have l13790 := L7 (-1) (s 1 - q) (by clear * - hs13789; omega) (by clear * - hs13789; omega)
    have l13791 := L7 (-1) (s 1 - q - 1) (by clear * - hs13789; omega) (by clear * - hs13789; omega)
    have A13792 := loc2u (s 2 - q)
    have w13793 := Wc (s 2 - q) (s 2) (by ring)
    have w13794 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 j1 j2 p1 p2 g1 g2 w13733 l13736 hs13747 hs13753 hs13765 hs13777 hs13783 w13793 A13792; rcases A13792 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13795 := L7 (0) (s 0 + q) (by clear * - hs13712; omega) (by clear * - m7 hs13712; omega)
    have l13796 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs13712; omega) (by clear * - hs13712; omega)
    have A13797 := loc2t (s 3 + q)
    have w13798 := Wc (s 3) (s 3 + q) (by ring)
    have w13799 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13800 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 w13710 hs13712 l13795 w13799 A13797; rcases A13797 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13797
    have l13801 := L8 (0) (s 3 + q) (by clear * - hs13800; omega) (by clear * - hs13800; omega)
    have l13802 := L8 (0) (s 3 + q - 1) (by clear * - hs13800; omega) (by clear * - hs13800; omega)
    have A13803 := loc2t (s 1 + q)
    have w13804 := Wc (s 1) (s 1 + q) (by ring)
    have w13805 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13806 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 p2 p3 g2 g3 hs13712 w13798 hs13800 l13801 w13804 A13803; rcases A13803 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13803
    have l13807 := L7 (0) (s 1 + q) (by clear * - hs13806; omega) (by clear * - hs13806; omega)
    have l13808 := L7 (0) (s 1 + q - 1) (by clear * - hs13806; omega) (by clear * - hs13806; omega)
    have A13809 := loc2t (s 2 + q)
    have w13810 := Wc (s 2) (s 2 + q) (by ring)
    have w13811 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs13812 : s 2 + q = (s 8 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 j1 j2 j3 p1 p2 p3 g1 g2 g3 w13710 hs13712 l13795 w13798 hs13800 l13801 hs13806 w13810 w13811 A13809; rcases A13809 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13809
    have l13813 := L8 (0) (s 2 + q) (by clear * - hs13812; omega) (by clear * - m2 hs13800; omega)
    have l13814 := L7 (0) (s 2 + q - 1) (by clear * - m1 hs13806; omega) (by clear * - hs13812; omega)
    have A13815 := loc2t (s 4 + q)
    have w13816 := Wc (s 4) (s 4 + q) (by ring)
    have w13817 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs13818 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 m5 m6 hs13712 hs13800; omega
    clear A13815
    have l13819 := L8 (0) (s 4 + q) (by clear * - hs13818; omega) (by clear * - hs13818; omega)
    have l13820 := L8 (0) (s 4 + q - 1) (by clear * - hs13818; omega) (by clear * - hs13818; omega)
    have A13821 := loc2t (s 5 + q)
    have w13822 := Wc (s 5) (s 5 + q) (by ring)
    have w13823 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m3 m4 m5 m6 j4 j5 p4 p5 g4 g5 hs13712 w13798 hs13800 l13801 hs13812 w13822 A13821; rcases A13821 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13824 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13825 := loc2t (s 0 + q)
  have w13826 := Wc (s 0) (s 0 + q) (by ring)
  have w13827 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13828 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g6 g7 w13826 w13827 A13825; rcases A13825 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13825
  rcases hs13828 with hs13828 | hs13828
  ·
    have l13829 := L4 (0) (s 0 + q) (by clear * - hs13828; omega) (by clear * - m4 hs13828; omega)
    have l13830 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs13828; omega) (by clear * - hs13828; omega)
    have A13831 := loc2t (s 2 + q)
    have w13832 := Wc (s 2) (s 2 + q) (by ring)
    have w13833 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs13834 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j3 j5 j8 p1 p2 p3 p5 p8 p0 g1 g2 g3 g5 g8 w13826 w13827 l13829 l13830 w13832 w13833 A13831; rcases A13831 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13831
    have l13835 := L6 (0) (s 2 + q) (by clear * - hs13834; omega) (by clear * - hs13834; omega)
    have l13836 := L6 (0) (s 2 + q - 1) (by clear * - hs13834; omega) (by clear * - hs13834; omega)
    have A13837 := loc2t (s 4 + q)
    have w13838 := Wc (s 4) (s 4 + q) (by ring)
    have w13839 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 j1 j2 j3 p1 p2 p3 p4 p0 g1 g2 g3 w13826 w13827 hs13828 l13829 l13830 w13833 hs13834 l13836 w13838 w13839 A13837; rcases A13837 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13840 := L5 (0) (s 0 + q) (by clear * - hs13828; omega) (by clear * - m5 hs13828; omega)
    have l13841 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs13828; omega) (by clear * - hs13828; omega)
    have A13842 := loc2t (s 5 + q)
    have w13843 := Wc (s 5) (s 5 + q) (by ring)
    have w13844 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs13845 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j6 j8 k4 p1 p2 p3 p4 p6 p8 p0 g1 g2 g3 g6 g8 w13826 w13827 hs13828 l13840 l13841 w13843 A13842; rcases A13842 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13842
    have l13846 := L5 (0) (s 5 + q) (by clear * - hs13845; omega) (by clear * - hs13845; omega)
    have l13847 := L5 (0) (s 5 + q - 1) (by clear * - hs13845; omega) (by clear * - hs13845; omega)
    have A13848 := loc2t (s 1 + q)
    have w13849 := Wc (s 1) (s 1 + q) (by ring)
    have w13850 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13851 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs13828 hs13845; omega
    clear A13848
    have l13852 := L5 (0) (s 1 + q) (by clear * - hs13851; omega) (by clear * - hs13851; omega)
    have l13853 := L5 (0) (s 1 + q - 1) (by clear * - hs13851; omega) (by clear * - hs13851; omega)
    have A13854 := loc2t (s 2 + q)
    have w13855 := Wc (s 2) (s 2 + q) (by ring)
    have w13856 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j2 p1 p2 g1 g2 w13826 hs13828 l13840 hs13845 w13855 A13854; rcases A13854 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13857 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13858 := loc2t (s 0 + q)
  have w13859 := Wc (s 0) (s 0 + q) (by ring)
  have w13860 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13861 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 j8 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g6 g7 g8 w13859 w13860 A13858; rcases A13858 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13858
  rcases hs13861 with hs13861 | hs13861
  ·
    have l13862 := L4 (0) (s 0 + q) (by clear * - hs13861; omega) (by clear * - m4 hs13861; omega)
    have l13863 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs13861; omega) (by clear * - hs13861; omega)
    have A13864 := loc2t (s 4 + q)
    have w13865 := Wc (s 4) (s 4 + q) (by ring)
    have w13866 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA j1 j2 j3 j5 j7 p1 p2 p3 p4 p5 p7 p0 g1 g2 g3 g5 g7 w13859 w13860 hs13861 l13862 l13863 w13865 w13866 A13864; rcases A13864 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13867 := L5 (0) (s 0 + q) (by clear * - hs13861; omega) (by clear * - m5 hs13861; omega)
    have l13868 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs13861; omega) (by clear * - hs13861; omega)
    have A13869 := loc2t (s 4 + q)
    have w13870 := Wc (s 4) (s 4 + q) (by ring)
    have w13871 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs13872 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j4 j6 j7 j8 p6 p7 p8 p0 g4 g6 g7 g8 w13860 hs13861 l13868 w13871 A13869; rcases A13869 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13869
    have l13873 := L8 (0) (s 4 + q) (by clear * - hs13872; omega) (by clear * - hs13872; omega)
    have l13874 := L8 (0) (s 4 + q - 1) (by clear * - hs13872; omega) (by clear * - hs13872; omega)
    have A13875 := loc2t (s 5 + q)
    have w13876 := Wc (s 5) (s 5 + q) (by ring)
    have w13877 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j6 j7 j8 p6 p7 p8 g6 g7 g8 hs13861 hs13872 w13876 A13875; rcases A13875 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13878 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13879 := loc2t (s 1 + q)
  have w13880 := Wc (s 1) (s 1 + q) (by ring)
  have w13881 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs13882 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 j8 k4 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g2 g3 g6 g7 g8 w13880 w13881 A13879; rcases A13879 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13879
  rcases hs13882 with hs13882 | hs13882
  ·
    have l13883 := L4 (0) (s 1 + q) (by clear * - hs13882; omega) (by clear * - hs13882; omega)
    have l13884 := L4 (0) (s 1 + q - 1) (by clear * - hs13882; omega) (by clear * - hs13882; omega)
    have A13885 := loc2t (s 0 + q)
    have w13886 := Wc (s 0) (s 0 + q) (by ring)
    have w13887 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs13888 : s 0 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k4 p2 p3 p4 g1 g2 g3 w13881 hs13882 l13884 w13886 w13887 A13885; rcases A13885 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13885
    have l13889 := L4 (0) (s 0 + q) (by clear * - hs13888; omega) (by clear * - m0 hs13882; omega)
    have l13890 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs13888; omega) (by clear * - hs13888; omega)
    have A13891 := loc2t (s 2 + q)
    have w13892 := Wc (s 2) (s 2 + q) (by ring)
    have w13893 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j1 j2 j3 j6 j7 j8 p1 p2 p3 p6 p7 p8 p0 g1 g2 g3 g6 g7 g8 w13881 hs13882 l13884 w13887 l13890 w13892 w13893 A13891; rcases A13891 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13894 := L8 (0) (s 1 + q) (by clear * - hs13882; omega) (by clear * - hs13882; omega)
    have l13895 := L8 (0) (s 1 + q - 1) (by clear * - hs13882; omega) (by clear * - hs13882; omega)
    have A13896 := loc2t (s 2 + q)
    have w13897 := Wc (s 2) (s 2 + q) (by ring)
    have w13898 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 g1 g2 w13881 hs13882 l13895 w13897 A13896; rcases A13896 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub13899 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A13900 := loc2t (s 0 + q)
  have w13901 := Wc (s 0) (s 0 + q) (by ring)
  have w13902 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs13903 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g5 g8 w13901 w13902 A13900; rcases A13900 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A13900
  rcases hs13903 with hs13903 | hs13903 | hs13903
  ·
    have l13904 := L4 (0) (s 0 + q) (by clear * - hs13903; omega) (by clear * - m4 hs13903; omega)
    have l13905 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs13903; omega) (by clear * - hs13903; omega)
    have A13906 := loc2u (s 4 - q)
    have w13907 := Wc (s 4 - q) (s 4) (by ring)
    have w13908 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs13909 : s 4 - q = (s 0 + 0 * K) := by clear * - hs13903; omega
    clear A13906
    have l13910 := L0 (0) (s 4 - q) (by clear * - hs13903; omega) (by clear * - m0 hs13903; omega)
    have l13911 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs13903; omega) (by clear * - hs13903; omega)
    have A13912 := loc2t (s 4 + q)
    have w13913 := Wc (s 4) (s 4 + q) (by ring)
    have w13914 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs13915 : s 4 + q = (s 6 + 0 * K) ∨ s 4 + q = (s 7 + 0 * K) := by clear * - hq1 hA m4 m5 m6 j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 p0 g1 g2 g3 w13901 hs13903 l13904 w13913 w13914 A13912; rcases A13912 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13912
    rcases hs13915 with hs13915 | hs13915
    ·
      have l13916 := L6 (0) (s 4 + q) (by clear * - hs13915; omega) (by clear * - m6 hs13915; omega)
      have l13917 := L5 (0) (s 4 + q - 1) (by clear * - m5 hs13915; omega) (by clear * - hs13915; omega)
      have A13918 := loc2t (s 1 + q)
      have w13919 := Wc (s 1) (s 1 + q) (by ring)
      have w13920 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs13921 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j2 j3 p2 p3 p4 g2 g3 hs13903 w13914 hs13915 l13917 w13919 A13918; rcases A13918 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13918
      have l13922 := L4 (0) (s 1 + q) (by clear * - hs13921; omega) (by clear * - hs13921; omega)
      have l13923 := L4 (0) (s 1 + q - 1) (by clear * - hs13921; omega) (by clear * - hs13921; omega)
      have A13924 := loc2t (s 2 + q)
      have w13925 := Wc (s 2) (s 2 + q) (by ring)
      have w13926 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs13927 : s 2 + q = (s 5 + 0 * K) := by clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j1 j2 j3 j7 p1 p2 p3 p4 p7 p0 g1 g2 g3 g7 w13901 w13902 l13904 l13905 w13913 w13914 l13916 l13917 hs13921 w13925 w13926 A13924; rcases A13924 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13924
      have l13928 := L5 (0) (s 2 + q) (by clear * - hs13927; omega) (by clear * - m2 m3 hs13915; omega)
      have l13929 := L4 (0) (s 2 + q - 1) (by clear * - m1 hs13921; omega) (by clear * - hs13927; omega)
      have A13930 := loc2t (s 3 + q)
      have w13931 := Wc (s 3) (s 3 + q) (by ring)
      have w13932 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs13933 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - m2 m3 hs13915 hs13927; omega
      clear A13930
      have l13934 := L5 (0) (s 3 + q) (by clear * - hs13933; omega) (by clear * - hs13933; omega)
      have l13935 := L5 (0) (s 3 + q - 1) (by clear * - hs13933; omega) (by clear * - hs13933; omega)
      have A13936 := loc2t (s 5 + q)
      have w13937 := Wc (s 5) (s 5 + q) (by ring)
      have w13938 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs13939 : s 5 + q = (s 8 + 0 * K) := by clear * - hq1 j1 j2 j3 j7 p1 p2 p3 p4 p5 p7 g1 g2 g3 g7 w13901 hs13903 l13904 w13913 w13914 hs13915 l13916 l13917 hs13921 hs13927 hs13933 w13937 w13938 A13936; rcases A13936 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13936
      have l13940 := L8 (0) (s 5 + q) (by clear * - hs13939; omega) (by clear * - m8 hlast hs13939; omega)
      have l13941 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs13939; omega) (by clear * - hs13939; omega)
      have A13942 := loc2t (s 6 + q)
      have w13943 := Wc (s 6) (s 6 + q) (by ring)
      have w13944 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (clear * - hA m8 hlast j1 j2 j3 p1 p2 p3 p4 p6 g1 g2 g3 w13901 hs13903 l13904 w13913 w13914 hs13915 l13916 l13917 hs13921 hs13939 w13943 w13944 A13942; rcases A13942 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l13945 := L7 (0) (s 4 + q) (by clear * - hs13915; omega) (by clear * - m7 hs13915; omega)
      have l13946 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs13915; omega) (by clear * - hs13915; omega)
      have A13947 := loc2t (s 1 + q)
      have w13948 := Wc (s 1) (s 1 + q) (by ring)
      have w13949 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs13950 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m7 m8 hlast j1 j2 j3 j6 p2 p3 p4 p6 g1 g2 g3 g6 hs13903 w13914 hs13915 l13946 w13948 w13949 A13947; rcases A13947 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A13947
      have l13951 := L4 (0) (s 1 + q) (by clear * - hs13950; omega) (by clear * - hs13950; omega)
      have l13952 := L4 (0) (s 1 + q - 1) (by clear * - hs13950; omega) (by clear * - hs13950; omega)
      have A13953 := loc2t (s 2 + q)
      have w13954 := Wc (s 2) (s 2 + q) (by ring)
      have w13955 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m5 m7 m8 hlast j1 j2 j3 j6 p1 p2 p3 p4 p6 g1 g2 g3 g6 w13901 l13904 w13914 hs13915 l13946 hs13950 w13954 w13955 A13953; rcases A13953 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13956 := L6 (0) (s 0 + q) (by clear * - hs13903; omega) (by clear * - m6 hs13903; omega)
    have l13957 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs13903; omega) (by clear * - hs13903; omega)
    have A13958 := loc2t (s 2 + q)
    have w13959 := Wc (s 2) (s 2 + q) (by ring)
    have w13960 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs13961 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j2 j7 p1 p2 p7 g1 g2 g7 w13901 hs13903 l13956 w13959 w13960 A13958; rcases A13958 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13958
    have l13962 := L8 (0) (s 2 + q) (by clear * - hs13961; omega) (by clear * - hs13961; omega)
    have l13963 := L8 (0) (s 2 + q - 1) (by clear * - hs13961; omega) (by clear * - hs13961; omega)
    have A13964 := loc2t (s 3 + q)
    have w13965 := Wc (s 3) (s 3 + q) (by ring)
    have w13966 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m2 m3 m4 m5 m6 m7 j1 j2 j3 p1 p2 p3 g1 g2 g3 hs13903 w13960 hs13961 l13963 w13965 A13964; rcases A13964 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l13967 := L7 (0) (s 0 + q) (by clear * - hs13903; omega) (by clear * - m7 hs13903; omega)
    have l13968 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs13903; omega) (by clear * - hs13903; omega)
    have A13969 := loc2t (s 3 + q)
    have w13970 := Wc (s 3) (s 3 + q) (by ring)
    have w13971 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs13972 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 w13901 hs13903 l13967 w13971 A13969; rcases A13969 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13969
    have l13973 := L8 (0) (s 3 + q) (by clear * - hs13972; omega) (by clear * - hs13972; omega)
    have l13974 := L8 (0) (s 3 + q - 1) (by clear * - hs13972; omega) (by clear * - hs13972; omega)
    have A13975 := loc2t (s 1 + q)
    have w13976 := Wc (s 1) (s 1 + q) (by ring)
    have w13977 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs13978 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 p2 p3 g2 g3 hs13903 w13970 l13973 w13976 A13975; rcases A13975 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13975
    have l13979 := L7 (0) (s 1 + q) (by clear * - hs13978; omega) (by clear * - hs13978; omega)
    have l13980 := L7 (0) (s 1 + q - 1) (by clear * - hs13978; omega) (by clear * - hs13978; omega)
    have A13981 := loc2t (s 2 + q)
    have w13982 := Wc (s 2) (s 2 + q) (by ring)
    have w13983 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs13984 : s 2 + q = (s 8 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j1 j2 j3 p1 p2 p3 g1 g2 g3 w13901 hs13903 l13967 w13970 l13973 hs13978 w13982 w13983 A13981; rcases A13981 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A13981
    have l13985 := L8 (0) (s 2 + q) (by clear * - hs13984; omega) (by clear * - m2 hs13972; omega)
    have l13986 := L7 (0) (s 2 + q - 1) (by clear * - m1 hs13978; omega) (by clear * - hs13984; omega)
    have A13987 := loc2t (s 4 + q)
    have w13988 := Wc (s 4) (s 4 + q) (by ring)
    have w13989 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs13990 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 m5 m6 hs13903 hs13972; omega
    clear A13987
    have l13991 := L8 (0) (s 4 + q) (by clear * - hs13990; omega) (by clear * - hs13990; omega)
    have l13992 := L8 (0) (s 4 + q - 1) (by clear * - hs13990; omega) (by clear * - hs13990; omega)
    have A13993 := loc2t (s 5 + q)
    have w13994 := Wc (s 5) (s 5 + q) (by ring)
    have w13995 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs13996 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 m5 m6 hs13903 hs13972; omega
    clear A13993
    have l13997 := L8 (0) (s 5 + q) (by clear * - hs13996; omega) (by clear * - hs13996; omega)
    have l13998 := L8 (0) (s 5 + q - 1) (by clear * - hs13996; omega) (by clear * - hs13996; omega)
    have A13999 := loc2t (s 6 + q)
    have w14000 := Wc (s 6) (s 6 + q) (by ring)
    have w14001 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs14002 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 m5 m6 hs13903 hs13972; omega
    clear A13999
    have l14003 := L8 (0) (s 6 + q) (by clear * - hs14002; omega) (by clear * - hs14002; omega)
    have l14004 := L8 (0) (s 6 + q - 1) (by clear * - hs14002; omega) (by clear * - hs14002; omega)
    have A14005 := loc2t (s 7 + q)
    have w14006 := Wc (s 7) (s 7 + q) (by ring)
    have w14007 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 j3 p1 p2 p3 p7 p0 g1 g2 g3 w13901 w13902 hs13903 l13967 l13968 w13970 l13973 w14006 w14007 A14005; rcases A14005 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14008 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14009 := loc2t (s 0 + q)
  have w14010 := Wc (s 0) (s 0 + q) (by ring)
  have w14011 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14012 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g5 g7 w14010 w14011 A14009; rcases A14009 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14009
  rcases hs14012 with hs14012 | hs14012
  ·
    have l14013 := L4 (0) (s 0 + q) (by clear * - hs14012; omega) (by clear * - m4 hs14012; omega)
    have l14014 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs14012; omega) (by clear * - hs14012; omega)
    have A14015 := loc2t (s 4 + q)
    have w14016 := Wc (s 4) (s 4 + q) (by ring)
    have w14017 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs14018 : s 4 + q = (s 6 + 0 * K) := by clear * - hq1 hA m4 m5 j1 j2 j3 j8 p1 p2 p3 p4 p8 p0 g1 g2 g3 g8 w14010 w14011 hs14012 l14013 l14014 w14016 w14017 A14015; rcases A14015 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14015
    have l14019 := L6 (0) (s 4 + q) (by clear * - hs14018; omega) (by clear * - m6 hs14018; omega)
    have l14020 := L5 (0) (s 4 + q - 1) (by clear * - m5 hs14018; omega) (by clear * - hs14018; omega)
    have A14021 := loc2t (s 1 + q)
    have w14022 := Wc (s 1) (s 1 + q) (by ring)
    have w14023 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs14024 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j2 j3 p2 p3 p4 g1 g2 g3 w14017 hs14018 l14020 w14022 w14023 A14021; rcases A14021 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14021
    have l14025 := L4 (0) (s 1 + q) (by clear * - hs14024; omega) (by clear * - hs14024; omega)
    have l14026 := L4 (0) (s 1 + q - 1) (by clear * - hs14024; omega) (by clear * - hs14024; omega)
    have A14027 := loc2t (s 2 + q)
    have w14028 := Wc (s 2) (s 2 + q) (by ring)
    have w14029 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs14030 : s 2 + q = (s 5 + 0 * K) := by clear * - m0 m1 m2 m3 m6 m7 m8 hlast j1 j2 j3 p1 p2 p3 p4 g1 g2 g3 w14010 l14013 w14017 hs14018 l14020 hs14024 w14028 w14029 A14027; rcases A14027 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14027
    have l14031 := L5 (0) (s 2 + q) (by clear * - hs14030; omega) (by clear * - m2 m3 hs14018; omega)
    have l14032 := L4 (0) (s 2 + q - 1) (by clear * - m1 hs14024; omega) (by clear * - hs14030; omega)
    have A14033 := loc2t (s 3 + q)
    have w14034 := Wc (s 3) (s 3 + q) (by ring)
    have w14035 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs14036 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - m2 m3 hs14018 hs14030; omega
    clear A14033
    have l14037 := L5 (0) (s 3 + q) (by clear * - hs14036; omega) (by clear * - hs14036; omega)
    have l14038 := L5 (0) (s 3 + q - 1) (by clear * - hs14036; omega) (by clear * - hs14036; omega)
    have A14039 := loc2t (s 5 + q)
    have w14040 := Wc (s 5) (s 5 + q) (by ring)
    have w14041 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m0 m6 m7 m8 hlast j1 j2 j3 j8 p1 p2 p3 p4 p5 p8 p0 g1 g2 g3 g8 w14010 w14011 l14013 l14014 w14017 l14020 hs14024 w14028 hs14030 l14031 hs14036 w14040 w14041 A14039; rcases A14039 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l14042 := L6 (0) (s 0 + q) (by clear * - hs14012; omega) (by clear * - m6 hs14012; omega)
    have l14043 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs14012; omega) (by clear * - hs14012; omega)
    have A14044 := loc2t (s 6 + q)
    have w14045 := Wc (s 6) (s 6 + q) (by ring)
    have w14046 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 k4 p1 p2 p3 p4 p5 p6 p0 g1 g2 g3 g5 w14010 w14011 hs14012 l14042 l14043 w14045 w14046 A14044; rcases A14044 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14047 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14048 := loc2t (s 0 + q)
  have w14049 := Wc (s 0) (s 0 + q) (by ring)
  have w14050 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14051 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g5 g7 g8 w14049 w14050 A14048; rcases A14048 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14048
  rcases hs14051 with hs14051 | hs14051
  ·
    have l14052 := L4 (0) (s 0 + q) (by clear * - hs14051; omega) (by clear * - m4 hs14051; omega)
    have l14053 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs14051; omega) (by clear * - hs14051; omega)
    have A14054 := loc2t (s 4 + q)
    have w14055 := Wc (s 4) (s 4 + q) (by ring)
    have w14056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs14057 : s 4 + q = (s 6 + 0 * K) := by clear * - hq1 hA m4 m5 j1 j2 j3 j7 p1 p2 p3 p4 p7 p0 g1 g2 g3 g7 w14049 w14050 hs14051 l14052 l14053 w14055 w14056 A14054; rcases A14054 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14054
    have l14058 := L6 (0) (s 4 + q) (by clear * - hs14057; omega) (by clear * - m6 hs14057; omega)
    have l14059 := L5 (0) (s 4 + q - 1) (by clear * - m5 hs14057; omega) (by clear * - hs14057; omega)
    have A14060 := loc2t (s 1 + q)
    have w14061 := Wc (s 1) (s 1 + q) (by ring)
    have w14062 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs14063 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j2 j3 p2 p3 p4 g1 g2 g3 w14056 hs14057 l14059 w14061 w14062 A14060; rcases A14060 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14060
    have l14064 := L4 (0) (s 1 + q) (by clear * - hs14063; omega) (by clear * - hs14063; omega)
    have l14065 := L4 (0) (s 1 + q - 1) (by clear * - hs14063; omega) (by clear * - hs14063; omega)
    have A14066 := loc2t (s 2 + q)
    have w14067 := Wc (s 2) (s 2 + q) (by ring)
    have w14068 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs14069 : s 2 + q = (s 5 + 0 * K) := by clear * - m0 m1 m2 m3 m6 m7 m8 hlast j1 j2 j3 p1 p2 p3 p4 g1 g2 g3 w14049 l14052 w14056 hs14057 l14059 hs14063 w14067 w14068 A14066; rcases A14066 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14066
    have l14070 := L5 (0) (s 2 + q) (by clear * - hs14069; omega) (by clear * - m2 m3 hs14057; omega)
    have l14071 := L4 (0) (s 2 + q - 1) (by clear * - m1 hs14063; omega) (by clear * - hs14069; omega)
    have A14072 := loc2t (s 3 + q)
    have w14073 := Wc (s 3) (s 3 + q) (by ring)
    have w14074 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs14075 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - m2 m3 hs14057 hs14069; omega
    clear A14072
    have l14076 := L5 (0) (s 3 + q) (by clear * - hs14075; omega) (by clear * - hs14075; omega)
    have l14077 := L5 (0) (s 3 + q - 1) (by clear * - hs14075; omega) (by clear * - hs14075; omega)
    have A14078 := loc2t (s 6 + q)
    have w14079 := Wc (s 6) (s 6 + q) (by ring)
    have w14080 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m6 m7 m8 hlast j1 j2 j3 p1 p2 p3 p4 p6 g1 g2 g3 w14049 hs14051 l14052 w14055 w14056 hs14057 l14058 l14059 w14079 w14080 A14078; rcases A14078 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l14081 := L6 (0) (s 0 + q) (by clear * - hs14051; omega) (by clear * - m6 hs14051; omega)
    have l14082 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs14051; omega) (by clear * - hs14051; omega)
    have A14083 := loc2t (s 6 + q)
    have w14084 := Wc (s 6) (s 6 + q) (by ring)
    have w14085 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 j7 j8 p6 p7 p8 p0 g7 g8 w14050 hs14051 l14082 w14084 w14085 A14083; rcases A14083 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14086 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14087 := loc2t (s 0 + q)
  have w14088 := Wc (s 0) (s 0 + q) (by ring)
  have w14089 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14090 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g5 g6 g8 w14088 w14089 A14087; rcases A14087 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14087
  have l14091 := L4 (0) (s 0 + q) (by clear * - hs14090; omega) (by clear * - m4 hs14090; omega)
  have l14092 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs14090; omega) (by clear * - hs14090; omega)
  have A14093 := loc2t (s 4 + q)
  have w14094 := Wc (s 4) (s 4 + q) (by ring)
  have w14095 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA j1 j2 j3 j7 j8 p1 p2 p3 p4 p7 p8 p0 g1 g2 g3 g7 g8 w14088 w14089 hs14090 l14091 l14092 w14094 w14095 A14093; rcases A14093 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14096 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14097 := loc2t (s 0 + q)
  have w14098 := Wc (s 0) (s 0 + q) (by ring)
  have w14099 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14100 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g5 g6 g8 w14098 w14099 A14097; rcases A14097 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14097
  rcases hs14100 with hs14100 | hs14100
  ·
    have l14101 := L4 (0) (s 0 + q) (by clear * - hs14100; omega) (by clear * - m4 hs14100; omega)
    have l14102 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs14100; omega) (by clear * - hs14100; omega)
    have A14103 := loc2t (s 4 + q)
    have w14104 := Wc (s 4) (s 4 + q) (by ring)
    have w14105 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs14106 : s 4 + q = (s 7 + 0 * K) := by clear * - hq1 hA m4 m5 m6 j1 j2 j3 j6 p1 p2 p3 p4 p6 p0 g1 g2 g3 g6 w14098 w14099 hs14100 l14101 l14102 w14104 w14105 A14103; rcases A14103 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14103
    have l14107 := L7 (0) (s 4 + q) (by clear * - hs14106; omega) (by clear * - m7 hs14106; omega)
    have l14108 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs14106; omega) (by clear * - hs14106; omega)
    have A14109 := loc2t (s 7 + q)
    have w14110 := Wc (s 7) (s 7 + q) (by ring)
    have w14111 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m7 m8 hlast j1 j2 j3 p1 p2 p3 p4 p7 g1 g2 g3 w14098 hs14100 l14101 w14104 w14105 hs14106 l14107 l14108 w14110 w14111 A14109; rcases A14109 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l14112 := L7 (0) (s 0 + q) (by clear * - hs14100; omega) (by clear * - m7 hs14100; omega)
    have l14113 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs14100; omega) (by clear * - hs14100; omega)
    have A14114 := loc2t (s 3 + q)
    have w14115 := Wc (s 3) (s 3 + q) (by ring)
    have w14116 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs14117 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 w14098 hs14100 l14112 w14116 A14114; rcases A14114 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14114
    have l14118 := L8 (0) (s 3 + q) (by clear * - hs14117; omega) (by clear * - hs14117; omega)
    have l14119 := L8 (0) (s 3 + q - 1) (by clear * - hs14117; omega) (by clear * - hs14117; omega)
    have A14120 := loc2t (s 1 + q)
    have w14121 := Wc (s 1) (s 1 + q) (by ring)
    have w14122 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs14123 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 p2 p3 g2 g3 hs14100 w14115 hs14117 l14118 w14121 A14120; rcases A14120 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14120
    have l14124 := L7 (0) (s 1 + q) (by clear * - hs14123; omega) (by clear * - hs14123; omega)
    have l14125 := L7 (0) (s 1 + q - 1) (by clear * - hs14123; omega) (by clear * - hs14123; omega)
    have A14126 := loc2t (s 2 + q)
    have w14127 := Wc (s 2) (s 2 + q) (by ring)
    have w14128 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs14129 : s 2 + q = (s 8 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 j1 j2 j3 p1 p2 p3 g1 g2 g3 w14098 hs14100 l14112 w14115 hs14117 l14118 hs14123 w14127 w14128 A14126; rcases A14126 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14126
    have l14130 := L8 (0) (s 2 + q) (by clear * - hs14129; omega) (by clear * - m2 hs14117; omega)
    have l14131 := L7 (0) (s 2 + q - 1) (by clear * - m1 hs14123; omega) (by clear * - hs14129; omega)
    have A14132 := loc2t (s 4 + q)
    have w14133 := Wc (s 4) (s 4 + q) (by ring)
    have w14134 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j5 j6 j7 k7 p5 p6 p7 p0 g5 g6 w14098 hs14100 l14112 hs14117 hs14123 w14133 A14132; rcases A14132 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14135 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14136 := loc2t (s 0 + q)
  have w14137 := Wc (s 0) (s 0 + q) (by ring)
  have w14138 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14139 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 j8 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g5 g6 g7 w14137 w14138 A14136; rcases A14136 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14136
  have l14140 := L4 (0) (s 0 + q) (by clear * - hs14139; omega) (by clear * - m4 hs14139; omega)
  have l14141 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs14139; omega) (by clear * - hs14139; omega)
  have A14142 := loc2t (s 4 + q)
  have w14143 := Wc (s 4) (s 4 + q) (by ring)
  have w14144 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA j1 j2 j3 j6 j8 p1 p2 p3 p4 p6 p8 p0 g1 g2 g3 g6 g8 w14137 w14138 hs14139 l14140 l14141 w14143 w14144 A14142; rcases A14142 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14145 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14146 := loc2t (s 0 + q)
  have w14147 := Wc (s 0) (s 0 + q) (by ring)
  have w14148 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14149 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 j8 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g5 g6 g7 g8 w14147 w14148 A14146; rcases A14146 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14146
  have l14150 := L4 (0) (s 0 + q) (by clear * - hs14149; omega) (by clear * - m4 hs14149; omega)
  have l14151 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs14149; omega) (by clear * - hs14149; omega)
  have A14152 := loc2t (s 4 + q)
  have w14153 := Wc (s 4) (s 4 + q) (by ring)
  have w14154 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA j2 j5 j6 j7 j8 p2 p4 p5 p6 p7 p8 p0 g2 g5 g6 g7 g8 w14147 w14148 hs14149 l14150 l14151 w14153 w14154 A14152; rcases A14152 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14155 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14156 := loc2t (s 1 + q)
  have w14157 := Wc (s 1) (s 1 + q) (by ring)
  have w14158 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs14159 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 j8 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g2 g3 g4 g6 g7 g8 w14157 w14158 A14156; rcases A14156 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14156
  have l14160 := L8 (0) (s 1 + q) (by clear * - hs14159; omega) (by clear * - hs14159; omega)
  have l14161 := L8 (0) (s 1 + q - 1) (by clear * - hs14159; omega) (by clear * - hs14159; omega)
  have A14162 := loc2t (s 2 + q)
  have w14163 := Wc (s 2) (s 2 + q) (by ring)
  have w14164 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 g1 g2 w14158 hs14159 l14161 w14163 A14162; rcases A14162 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14165 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14166 := loc2t (s 0 + q)
  have w14167 := Wc (s 0) (s 0 + q) (by ring)
  have w14168 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14169 : s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k5 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g8 w14167 w14168 A14166; rcases A14166 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14166
  rcases hs14169 with hs14169 | hs14169 | hs14169
  ·
    have l14170 := L5 (0) (s 0 + q) (by clear * - hs14169; omega) (by clear * - m5 hs14169; omega)
    have l14171 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs14169; omega) (by clear * - hs14169; omega)
    have A14172 := loc2t (s 1 + q)
    have w14173 := Wc (s 1) (s 1 + q) (by ring)
    have w14174 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs14175 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j1 j2 j3 j4 j6 j7 p1 p2 p3 p4 p6 p7 p0 g1 g2 g3 g4 g6 g7 w14167 w14168 hs14169 l14170 l14171 w14173 A14172; rcases A14172 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14172
    have l14176 := L5 (0) (s 1 + q) (by clear * - hs14175; omega) (by clear * - hs14175; omega)
    have l14177 := L5 (0) (s 1 + q - 1) (by clear * - hs14175; omega) (by clear * - hs14175; omega)
    have A14178 := loc2t (s 2 + q)
    have w14179 := Wc (s 2) (s 2 + q) (by ring)
    have w14180 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 j1 j2 j3 j4 j6 j7 p1 p2 p3 p4 p6 p7 p0 g1 g2 g3 g4 g6 g7 w14167 w14168 hs14169 l14170 l14171 hs14175 w14179 w14180 A14178; rcases A14178 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l14181 := L6 (0) (s 0 + q) (by clear * - hs14169; omega) (by clear * - m6 hs14169; omega)
    have l14182 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs14169; omega) (by clear * - hs14169; omega)
    have A14183 := loc2t (s 2 + q)
    have w14184 := Wc (s 2) (s 2 + q) (by ring)
    have w14185 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs14186 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j2 j7 p1 p2 p7 g1 g2 g7 w14167 hs14169 l14181 w14184 w14185 A14183; rcases A14183 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14183
    have l14187 := L8 (0) (s 2 + q) (by clear * - hs14186; omega) (by clear * - hs14186; omega)
    have l14188 := L8 (0) (s 2 + q - 1) (by clear * - hs14186; omega) (by clear * - hs14186; omega)
    have A14189 := loc2t (s 3 + q)
    have w14190 := Wc (s 3) (s 3 + q) (by ring)
    have w14191 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 m7 j2 j3 p2 p3 g2 g3 hs14169 w14185 hs14186 l14188 w14190 A14189; rcases A14189 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l14192 := L7 (0) (s 0 + q) (by clear * - hs14169; omega) (by clear * - m7 hs14169; omega)
    have l14193 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs14169; omega) (by clear * - hs14169; omega)
    have A14194 := loc2t (s 3 + q)
    have w14195 := Wc (s 3) (s 3 + q) (by ring)
    have w14196 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs14197 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 w14167 hs14169 l14192 w14196 A14194; rcases A14194 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14194
    have l14198 := L8 (0) (s 3 + q) (by clear * - hs14197; omega) (by clear * - hs14197; omega)
    have l14199 := L8 (0) (s 3 + q - 1) (by clear * - hs14197; omega) (by clear * - hs14197; omega)
    have A14200 := loc2t (s 1 + q)
    have w14201 := Wc (s 1) (s 1 + q) (by ring)
    have w14202 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs14203 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 p2 p3 g2 g3 hs14169 w14195 l14198 w14201 A14200; rcases A14200 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14200
    have l14204 := L7 (0) (s 1 + q) (by clear * - hs14203; omega) (by clear * - hs14203; omega)
    have l14205 := L7 (0) (s 1 + q - 1) (by clear * - hs14203; omega) (by clear * - hs14203; omega)
    have A14206 := loc2t (s 2 + q)
    have w14207 := Wc (s 2) (s 2 + q) (by ring)
    have w14208 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs14209 : s 2 + q = (s 8 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j1 j2 j3 p1 p2 p3 g1 g2 g3 w14167 hs14169 l14192 w14195 l14198 hs14203 w14207 w14208 A14206; rcases A14206 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14206
    have l14210 := L8 (0) (s 2 + q) (by clear * - hs14209; omega) (by clear * - m2 hs14197; omega)
    have l14211 := L7 (0) (s 2 + q - 1) (by clear * - m1 hs14203; omega) (by clear * - hs14209; omega)
    have A14212 := loc2t (s 4 + q)
    have w14213 := Wc (s 4) (s 4 + q) (by ring)
    have w14214 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j5 j6 p5 p6 p0 g5 g6 w14168 hs14169 l14193 hs14197 hs14203 w14213 A14212; rcases A14212 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14215 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14216 := loc2t (s 0 + q)
  have w14217 := Wc (s 0) (s 0 + q) (by ring)
  have w14218 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14219 : s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k5 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g7 w14217 w14218 A14216; rcases A14216 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14216
  rcases hs14219 with hs14219 | hs14219
  ·
    have l14220 := L5 (0) (s 0 + q) (by clear * - hs14219; omega) (by clear * - m5 hs14219; omega)
    have l14221 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs14219; omega) (by clear * - hs14219; omega)
    have A14222 := loc2t (s 1 + q)
    have w14223 := Wc (s 1) (s 1 + q) (by ring)
    have w14224 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs14225 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j3 j4 j6 j8 p1 p2 p3 p4 p6 p8 p0 g1 g2 g3 g4 g6 g8 w14217 w14218 l14220 l14221 w14223 w14224 A14222; rcases A14222 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14222
    have l14226 := L5 (0) (s 1 + q) (by clear * - hs14225; omega) (by clear * - hs14225; omega)
    have l14227 := L5 (0) (s 1 + q - 1) (by clear * - hs14225; omega) (by clear * - hs14225; omega)
    have A14228 := loc2t (s 2 + q)
    have w14229 := Wc (s 2) (s 2 + q) (by ring)
    have w14230 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 j1 j2 j3 j4 j6 j8 p1 p2 p3 p4 p6 p8 p0 g1 g2 g3 g4 g6 g8 w14217 w14218 hs14219 l14220 l14221 hs14225 w14229 w14230 A14228; rcases A14228 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l14231 := L6 (0) (s 0 + q) (by clear * - hs14219; omega) (by clear * - m6 hs14219; omega)
    have l14232 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs14219; omega) (by clear * - hs14219; omega)
    have A14233 := loc2t (s 6 + q)
    have w14234 := Wc (s 6) (s 6 + q) (by ring)
    have w14235 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m6 m7 j0 j1 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 p6 p0 g1 g2 g3 g4 w14217 w14218 hs14219 l14231 l14232 w14234 w14235 A14233; rcases A14233 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14236 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14237 := loc2t (s 0 + q)
  have w14238 := Wc (s 0) (s 0 + q) (by ring)
  have w14239 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14240 : s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g7 g8 w14238 w14239 A14237; rcases A14237 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14237
  rcases hs14240 with hs14240 | hs14240
  ·
    have l14241 := L5 (0) (s 0 + q) (by clear * - hs14240; omega) (by clear * - m5 hs14240; omega)
    have l14242 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs14240; omega) (by clear * - hs14240; omega)
    have A14243 := loc2t (s 2 + q)
    have w14244 := Wc (s 2) (s 2 + q) (by ring)
    have w14245 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs14246 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j3 j4 j6 p1 p2 p3 p4 p6 p0 g1 g2 g3 g4 g6 w14238 w14239 hs14240 l14241 l14242 w14244 w14245 A14243; rcases A14243 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14243
    have l14247 := L7 (0) (s 2 + q) (by clear * - hs14246; omega) (by clear * - hs14246; omega)
    have l14248 := L7 (0) (s 2 + q - 1) (by clear * - hs14246; omega) (by clear * - hs14246; omega)
    have A14249 := loc2t (s 3 + q)
    have w14250 := Wc (s 3) (s 3 + q) (by ring)
    have w14251 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs14252 : s 3 + q = (s 8 + 0 * K) := by clear * - m2 m3 m4 m5 m6 m8 hlast j1 j2 j3 j4 p1 p2 p3 p4 p0 g1 g2 g3 g4 w14239 hs14240 l14242 w14245 hs14246 l14248 w14250 w14251 A14249; rcases A14249 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14249
    have l14253 := L8 (0) (s 3 + q) (by clear * - hs14252; omega) (by clear * - hq1 m3 m4 hs14240; omega)
    have l14254 := L7 (0) (s 3 + q - 1) (by clear * - m2 hs14246; omega) (by clear * - hs14252; omega)
    have A14255 := loc2t (s 4 + q)
    have w14256 := Wc (s 4) (s 4 + q) (by ring)
    have w14257 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs14258 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 hs14240 hs14252; omega
    clear A14255
    have l14259 := L8 (0) (s 4 + q) (by clear * - hs14258; omega) (by clear * - hs14258; omega)
    have l14260 := L8 (0) (s 4 + q - 1) (by clear * - hs14258; omega) (by clear * - hs14258; omega)
    have A14261 := loc2t (s 5 + q)
    have w14262 := Wc (s 5) (s 5 + q) (by ring)
    have w14263 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 j1 j2 j3 j4 p1 p2 p3 p4 p5 p0 g1 g2 g3 g4 w14238 w14239 hs14240 l14241 l14242 hs14246 w14262 w14263 A14261; rcases A14261 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l14264 := L6 (0) (s 0 + q) (by clear * - hs14240; omega) (by clear * - m6 hs14240; omega)
    have l14265 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs14240; omega) (by clear * - hs14240; omega)
    have A14266 := loc2t (s 5 + q)
    have w14267 := Wc (s 5) (s 5 + q) (by ring)
    have w14268 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs14269 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j2 j3 j4 j5 j8 p1 p2 p3 p4 p5 p8 p0 g1 g2 g3 g4 g5 g8 w14238 w14239 hs14240 l14264 l14265 w14268 A14266; rcases A14266 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14266
    have l14270 := L8 (0) (s 5 + q) (by clear * - hs14269; omega) (by clear * - hs14269; omega)
    have l14271 := L8 (0) (s 5 + q - 1) (by clear * - hs14269; omega) (by clear * - hs14269; omega)
    have A14272 := loc2t (s 6 + q)
    have w14273 := Wc (s 6) (s 6 + q) (by ring)
    have w14274 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 j3 j4 p1 p2 p3 p4 p5 g1 g2 g3 g4 w14238 hs14240 l14264 w14268 hs14269 l14271 w14273 A14272; rcases A14272 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14275 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14276 := loc2t (s 0 + q)
  have w14277 := Wc (s 0) (s 0 + q) (by ring)
  have w14278 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14279 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g6 g8 w14277 w14278 A14276; rcases A14276 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14276
  have l14280 := L5 (0) (s 0 + q) (by clear * - hs14279; omega) (by clear * - m5 hs14279; omega)
  have l14281 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs14279; omega) (by clear * - hs14279; omega)
  have A14282 := loc2t (s 1 + q)
  have w14283 := Wc (s 1) (s 1 + q) (by ring)
  have w14284 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs14285 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j2 j3 j4 j7 j8 p2 p3 p4 p7 p8 p0 g2 g3 g4 g7 g8 w14278 hs14279 l14281 w14283 A14282; rcases A14282 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14282
  have l14286 := L5 (0) (s 1 + q) (by clear * - hs14285; omega) (by clear * - hs14285; omega)
  have l14287 := L5 (0) (s 1 + q - 1) (by clear * - hs14285; omega) (by clear * - hs14285; omega)
  have A14288 := loc2t (s 2 + q)
  have w14289 := Wc (s 2) (s 2 + q) (by ring)
  have w14290 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 m4 j1 j2 j3 j4 j7 j8 p1 p2 p3 p4 p7 p8 p0 g1 g2 g3 g4 g7 g8 w14277 w14278 hs14279 l14280 l14281 hs14285 w14289 w14290 A14288; rcases A14288 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14291 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14292 := loc2t (s 0 + q)
  have w14293 := Wc (s 0) (s 0 + q) (by ring)
  have w14294 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14295 : s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g6 g8 w14293 w14294 A14292; rcases A14292 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14292
  rcases hs14295 with hs14295 | hs14295
  ·
    have l14296 := L5 (0) (s 0 + q) (by clear * - hs14295; omega) (by clear * - m5 hs14295; omega)
    have l14297 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs14295; omega) (by clear * - hs14295; omega)
    have A14298 := loc2t (s 5 + q)
    have w14299 := Wc (s 5) (s 5 + q) (by ring)
    have w14300 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs14301 : s 5 + q = (s 7 + 0 * K) := by clear * - hq1 hA m5 m6 j1 j2 j3 j4 p1 p2 p3 p4 p5 p0 g1 g2 g3 g4 w14293 w14294 hs14295 l14296 l14297 w14299 w14300 A14298; rcases A14298 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14298
    have l14302 := L7 (0) (s 5 + q) (by clear * - hs14301; omega) (by clear * - m7 hs14301; omega)
    have l14303 := L6 (0) (s 5 + q - 1) (by clear * - m6 hs14301; omega) (by clear * - hs14301; omega)
    have A14304 := loc2t (s 1 + q)
    have w14305 := Wc (s 1) (s 1 + q) (by ring)
    have w14306 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs14307 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m7 m8 hlast j2 j3 j4 p2 p3 p4 p5 g2 g3 g4 hs14295 w14300 hs14301 l14303 w14305 A14304; rcases A14304 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14304
    have l14308 := L5 (0) (s 1 + q) (by clear * - hs14307; omega) (by clear * - hs14307; omega)
    have l14309 := L5 (0) (s 1 + q - 1) (by clear * - hs14307; omega) (by clear * - hs14307; omega)
    have A14310 := loc2t (s 2 + q)
    have w14311 := Wc (s 2) (s 2 + q) (by ring)
    have w14312 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m7 m8 hlast j1 j2 j3 j4 p1 p2 p3 p4 p5 g1 g2 g3 g4 w14293 hs14295 l14296 w14300 hs14301 l14303 hs14307 w14311 A14310; rcases A14310 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l14313 := L7 (0) (s 0 + q) (by clear * - hs14295; omega) (by clear * - m7 hs14295; omega)
    have l14314 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs14295; omega) (by clear * - hs14295; omega)
    have A14315 := loc2t (s 3 + q)
    have w14316 := Wc (s 3) (s 3 + q) (by ring)
    have w14317 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs14318 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 w14293 hs14295 l14313 w14317 A14315; rcases A14315 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14315
    have l14319 := L8 (0) (s 3 + q) (by clear * - hs14318; omega) (by clear * - hs14318; omega)
    have l14320 := L8 (0) (s 3 + q - 1) (by clear * - hs14318; omega) (by clear * - hs14318; omega)
    have A14321 := loc2t (s 1 + q)
    have w14322 := Wc (s 1) (s 1 + q) (by ring)
    have w14323 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs14324 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 p2 p3 g2 g3 hs14295 w14316 hs14318 l14319 w14322 A14321; rcases A14321 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14321
    have l14325 := L7 (0) (s 1 + q) (by clear * - hs14324; omega) (by clear * - hs14324; omega)
    have l14326 := L7 (0) (s 1 + q - 1) (by clear * - hs14324; omega) (by clear * - hs14324; omega)
    have A14327 := loc2t (s 2 + q)
    have w14328 := Wc (s 2) (s 2 + q) (by ring)
    have w14329 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs14330 : s 2 + q = (s 8 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 j1 j2 j3 p1 p2 p3 g1 g2 g3 w14293 hs14295 l14313 w14316 hs14318 l14319 hs14324 w14328 w14329 A14327; rcases A14327 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A14327
    have l14331 := L8 (0) (s 2 + q) (by clear * - hs14330; omega) (by clear * - m2 hs14318; omega)
    have l14332 := L7 (0) (s 2 + q - 1) (by clear * - m1 hs14324; omega) (by clear * - hs14330; omega)
    have A14333 := loc2t (s 4 + q)
    have w14334 := Wc (s 4) (s 4 + q) (by ring)
    have w14335 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 j3 j4 p3 p4 g3 g4 hs14295 w14317 hs14318 l14320 hs14324 w14334 A14333; rcases A14333 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14336 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14337 := loc2t (s 0 + q)
  have w14338 := Wc (s 0) (s 0 + q) (by ring)
  have w14339 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14340 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 j8 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g6 g7 w14338 w14339 A14337; rcases A14337 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14337
  have l14341 := L5 (0) (s 0 + q) (by clear * - hs14340; omega) (by clear * - m5 hs14340; omega)
  have l14342 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs14340; omega) (by clear * - hs14340; omega)
  have A14343 := loc2t (s 3 + q)
  have w14344 := Wc (s 3) (s 3 + q) (by ring)
  have w14345 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs14346 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j3 j4 j8 p1 p2 p3 p4 p8 p0 g1 g2 g3 g4 g8 w14338 w14339 l14341 l14342 w14344 w14345 A14343; rcases A14343 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14343
  have l14347 := L6 (0) (s 3 + q) (by clear * - hs14346; omega) (by clear * - hs14346; omega)
  have l14348 := L6 (0) (s 3 + q - 1) (by clear * - hs14346; omega) (by clear * - hs14346; omega)
  have A14349 := loc2t (s 1 + q)
  have w14350 := Wc (s 1) (s 1 + q) (by ring)
  have w14351 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs14352 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j2 j3 p2 p3 g2 g3 hs14340 w14344 hs14346 l14347 w14350 A14349; rcases A14349 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14349
  have l14353 := L5 (0) (s 1 + q) (by clear * - hs14352; omega) (by clear * - hs14352; omega)
  have l14354 := L5 (0) (s 1 + q - 1) (by clear * - hs14352; omega) (by clear * - hs14352; omega)
  have A14355 := loc2t (s 2 + q)
  have w14356 := Wc (s 2) (s 2 + q) (by ring)
  have w14357 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs14358 : s 2 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m7 m8 hlast j1 j2 j3 p1 p2 p3 g1 g2 g3 w14338 l14341 w14344 hs14346 l14347 hs14352 w14356 w14357 A14355; rcases A14355 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14355
  have l14359 := L6 (0) (s 2 + q) (by clear * - hs14358; omega) (by clear * - m2 hs14346; omega)
  have l14360 := L5 (0) (s 2 + q - 1) (by clear * - m1 hs14352; omega) (by clear * - hs14358; omega)
  have A14361 := loc2t (s 5 + q)
  have w14362 := Wc (s 5) (s 5 + q) (by ring)
  have w14363 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  exfalso; (clear * - hq1 m3 m4 j1 j2 j3 j4 j8 p1 p2 p3 p4 p5 p8 p0 g1 g2 g3 g4 g8 w14338 w14339 hs14340 l14341 l14342 hs14346 hs14352 w14362 w14363 A14361; rcases A14361 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14364 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14365 := loc2t (s 0 + q)
  have w14366 := Wc (s 0) (s 0 + q) (by ring)
  have w14367 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs14368 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 j8 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g6 g7 g8 w14366 w14367 A14365; rcases A14365 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A14365
  have l14369 := L5 (0) (s 0 + q) (by clear * - hs14368; omega) (by clear * - m5 hs14368; omega)
  have l14370 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs14368; omega) (by clear * - hs14368; omega)
  have A14371 := loc2t (s 5 + q)
  have w14372 := Wc (s 5) (s 5 + q) (by ring)
  have w14373 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA j1 j2 j3 j4 j7 j8 p1 p2 p3 p4 p5 p7 p8 g1 g2 g3 g4 g7 g8 w14366 hs14368 l14369 w14372 w14373 A14371; rcases A14371 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub14374 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A14375 := loc2t (s 0 + q)
  have w14376 := Wc (s 0) (s 0 + q) (by ring)
  have w14377 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k6 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g5 g7 g8 w14376 w14377 A14375; rcases A14375 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
