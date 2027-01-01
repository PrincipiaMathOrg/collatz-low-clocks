import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 17

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-++--++, -+-++-+--, -+-++-+-+, -+-++-++-, -+-++-+++, -+-+++---, -+-+++--+, -+-+++-+-, -+-+++-++, -+-++++--, -+-++++-+, -+-+++++- of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub10468 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs10451 : s 0 + q = (s 2 + 0 * K))
    (hs10458 : s 2 - q = (s 0 + 0 * K))
    (hs10465 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w10449 := Wc (s 0) (s 0 + q) (by ring)
  have w10450 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l10452 := L2 (0) (s 0 + q) (by clear * - hs10451; omega) (by clear * - m2 hs10451; omega)
  have l10453 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs10451; omega) (by clear * - hs10451; omega)
  have w10456 := Wc (s 2 - q) (s 2) (by ring)
  have w10457 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l10459 := L0 (0) (s 2 - q) (by clear * - hs10451; omega) (by clear * - m0 hs10451; omega)
  have l10460 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs10451; omega) (by clear * - hs10451; omega)
  have w10463 := Wc (s 7) (s 7 + q) (by ring)
  have w10464 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l10466 := L0 (1) (s 7 + q) (by clear * - hs10465; omega) (by clear * - hs10465; omega)
  have l10467 := L0 (1) (s 7 + q - 1) (by clear * - hs10465; omega) (by clear * - hs10465; omega)
  have A10469 := loc2t (s 8 + q)
  have w10470 := Wc (s 8) (s 8 + q) (by ring)
  have w10471 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs10472 : s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 g8 hs10451 hs10465 w10470 A10469; rcases A10469 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10469
  rcases hs10472 with hs10472 | hs10472
  ·
    have l10473 := L1 (1) (s 8 + q) (by clear * - hs10472; omega) (by clear * - m1 hs10472; omega)
    have l10474 := L0 (1) (s 8 + q - 1) (by clear * - m7 hs10465; omega) (by clear * - hs10472; omega)
    have A10475 := loc2u (s 1 - q)
    have w10476 := Wc (s 1 - q) (s 1) (by ring)
    have w10477 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs10478 : s 1 - q = (s 8 - 1 * K) := by clear * - hs10472; omega
    clear A10475
    have l10479 := L8 (-1) (s 1 - q) (by clear * - hs10472; omega) (by clear * - m8 hlast hs10472; omega)
    have l10480 := L7 (-1) (s 1 - q - 1) (by clear * - hs10465; omega) (by clear * - hs10472; omega)
    have A10481 := loc2u (s 0 - q)
    have w10482 := Wc (s 0 - q) (s 0) (by ring)
    have w10483 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs10484 : s 0 - q = (s 5 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m1 m2 m3 m4 m5 j3 j5 j6 j7 j8 p3 p5 p6 p7 p8 p0 g3 g5 g6 g7 g8 hs10451 w10464 hs10465 l10467 w10482 w10483 A10481; rcases A10481 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10481
    rcases hs10484 with hs10484 | hs10484
    ·
      have l10485 := L5 (-1) (s 0 - q) (by clear * - hs10484; omega) (by clear * - m5 hs10484; omega)
      have l10486 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs10484; omega) (by clear * - hs10484; omega)
      have A10487 := loc2t (s 5 + q)
      have w10488 := Wc (s 5) (s 5 + q) (by ring)
      have w10489 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs10490 : s 5 + q = (s 0 + 1 * K) := by clear * - hs10484; omega
      clear A10487
      have l10491 := L0 (1) (s 5 + q) (by clear * - hs10484; omega) (by clear * - m5 m6 hs10465; omega)
      have l10492 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs10484; omega) (by clear * - hs10484; omega)
      have A10493 := loc2t (s 6 + q)
      have w10494 := Wc (s 6) (s 6 + q) (by ring)
      have w10495 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs10496 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 hs10465 hs10490; omega
      clear A10493
      have l10497 := L0 (1) (s 6 + q) (by clear * - hs10496; omega) (by clear * - hs10496; omega)
      have l10498 := L0 (1) (s 6 + q - 1) (by clear * - hs10496; omega) (by clear * - hs10496; omega)
      have A10499 := loc2u (s 5 - q)
      have w10500 := Wc (s 5 - q) (s 5) (by ring)
      have w10501 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs10502 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m6 j7 j8 p5 p7 p8 p0 g7 g8 hs10451 w10464 hs10465 l10467 hs10472 w10483 hs10484 l10486 w10500 w10501 A10499; rcases A10499 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10499
      have l10503 := L1 (0) (s 5 - q) (by clear * - hs10502; omega) (by clear * - hs10502; omega)
      have l10504 := L1 (0) (s 5 - q - 1) (by clear * - hs10502; omega) (by clear * - hs10502; omega)
      have A10505 := loc2t (s 2 + q)
      have w10506 := Wc (s 2) (s 2 + q) (by ring)
      have w10507 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (clear * - hA m5 m6 j0 j2 j3 j4 k2 p2 p3 p4 p5 p0 g3 g4 hs10451 hs10465 w10482 hs10484 l10485 w10500 w10501 hs10502 l10503 l10504 w10506 w10507 A10505; rcases A10505 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l10508 := L6 (-1) (s 0 - q) (by clear * - hs10484; omega) (by clear * - hs10465; omega)
      have l10509 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs10484; omega) (by clear * - hs10484; omega)
      have A10510 := loc2t (s 2 + q)
      have w10511 := Wc (s 2) (s 2 + q) (by ring)
      have w10512 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs10513 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 m7 j0 j3 j4 j5 j6 j7 j8 k5 k6 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w10449 w10450 hs10451 l10452 l10453 hs10465 hs10484 w10511 w10512 A10510; rcases A10510 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10510
      have l10514 := L7 (0) (s 2 + q) (by clear * - hs10513; omega) (by clear * - hs10513; omega)
      have l10515 := L7 (0) (s 2 + q - 1) (by clear * - hs10513; omega) (by clear * - hs10513; omega)
      have A10516 := loc2t (s 5 + q)
      have w10517 := Wc (s 5) (s 5 + q) (by ring)
      have w10518 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs10519 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 j3 j4 p3 p4 p5 g3 g4 hs10465 hs10484 w10511 hs10513 l10514 w10518 A10516; rcases A10516 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10516
      have l10520 := L8 (0) (s 5 + q) (by clear * - hs10519; omega) (by clear * - hs10519; omega)
      have l10521 := L8 (0) (s 5 + q - 1) (by clear * - hs10519; omega) (by clear * - hs10519; omega)
      have A10522 := loc2t (s 6 + q)
      have w10523 := Wc (s 6) (s 6 + q) (by ring)
      have w10524 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs10525 : s 6 + q = (s 0 + 1 * K) := by clear * - hs10484; omega
      clear A10522
      have l10526 := L0 (1) (s 6 + q) (by clear * - hs10484; omega) (by clear * - m6 hs10465; omega)
      have l10527 := L8 (0) (s 6 + q - 1) (by clear * - m5 hs10519; omega) (by clear * - hs10484; omega)
      have A10528 := loc2u (s 3 - q)
      have w10529 := Wc (s 3 - q) (s 3) (by ring)
      have w10530 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (clear * - hA m1 m2 m3 m4 m5 j1 j3 p1 p2 p3 g1 g3 hs10451 hs10472 hs10484 w10511 w10512 hs10513 l10514 l10515 w10529 A10528; rcases A10528 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10531 := L1 (1) (s 8 + q) (by clear * - hs10472; omega) (by clear * - hs10472; omega)
    have l10532 := L1 (1) (s 8 + q - 1) (by clear * - hs10472; omega) (by clear * - hs10472; omega)
    have A10533 := loc2u (s 1 - q)
    have w10534 := Wc (s 1 - q) (s 1) (by ring)
    have w10535 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs10536 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by clear * - hs10465 hs10472; omega
    clear A10533
    have l10537 := L7 (-1) (s 1 - q) (by clear * - hs10465; omega) (by clear * - hs10472; omega)
    have l10538 := L7 (-1) (s 1 - q - 1) (by clear * - hs10465; omega) (by clear * - hs10472; omega)
    have A10539 := loc2u (s 0 - q)
    have w10540 := Wc (s 0 - q) (s 0) (by ring)
    have w10541 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs10542 : s 0 - q = (s 5 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m2 m3 m4 m5 j1 j4 j8 p1 p4 p0 g1 g4 g8 w10449 hs10451 l10452 hs10465 w10471 hs10472 l10532 w10540 w10541 A10539; rcases A10539 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10539
    rcases hs10542 with hs10542 | hs10542
    ·
      have l10543 := L5 (-1) (s 0 - q) (by clear * - hs10542; omega) (by clear * - m5 hs10542; omega)
      have l10544 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs10542; omega) (by clear * - hs10542; omega)
      have A10545 := loc2t (s 5 + q)
      have w10546 := Wc (s 5) (s 5 + q) (by ring)
      have w10547 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs10548 : s 5 + q = (s 0 + 1 * K) := by clear * - hs10542; omega
      clear A10545
      have l10549 := L0 (1) (s 5 + q) (by clear * - hs10542; omega) (by clear * - m5 m6 hs10465; omega)
      have l10550 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs10542; omega) (by clear * - hs10542; omega)
      have A10551 := loc2t (s 6 + q)
      have w10552 := Wc (s 6) (s 6 + q) (by ring)
      have w10553 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs10554 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 hs10465 hs10542; omega
      clear A10551
      have l10555 := L0 (1) (s 6 + q) (by clear * - hs10554; omega) (by clear * - hs10554; omega)
      have l10556 := L0 (1) (s 6 + q - 1) (by clear * - hs10554; omega) (by clear * - hs10554; omega)
      have A10557 := loc2u (s 5 - q)
      have w10558 := Wc (s 5 - q) (s 5) (by ring)
      have w10559 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs10560 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j3 j4 p3 p4 p5 g3 g4 w10449 hs10451 l10452 hs10465 hs10472 hs10542 w10559 A10557; rcases A10557 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10557
      have l10561 := L1 (0) (s 5 - q) (by clear * - hs10560; omega) (by clear * - hs10560; omega)
      have l10562 := L1 (0) (s 5 - q - 1) (by clear * - hs10560; omega) (by clear * - hs10560; omega)
      have A10563 := loc2t (s 2 + q)
      have w10564 := Wc (s 2) (s 2 + q) (by ring)
      have w10565 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (clear * - hA j0 j2 j3 j4 k2 p2 p3 p4 p5 p0 g3 g4 w10449 hs10451 l10452 hs10465 hs10472 hs10542 hs10554 w10559 hs10560 l10562 w10564 w10565 A10563; rcases A10563 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l10566 := L6 (-1) (s 0 - q) (by clear * - hs10542; omega) (by clear * - hs10465; omega)
      have l10567 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs10542; omega) (by clear * - hs10542; omega)
      have A10568 := loc2t (s 2 + q)
      have w10569 := Wc (s 2) (s 2 + q) (by ring)
      have w10570 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs10571 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 m4 m5 j0 j1 j3 j4 j5 j6 j7 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g7 w10449 hs10451 l10452 w10463 hs10465 l10466 hs10472 hs10542 w10569 w10570 A10568; rcases A10568 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10568
      have l10572 := L7 (0) (s 2 + q) (by clear * - hs10571; omega) (by clear * - hs10571; omega)
      have l10573 := L7 (0) (s 2 + q - 1) (by clear * - hs10571; omega) (by clear * - hs10571; omega)
      have A10574 := loc2t (s 5 + q)
      have w10575 := Wc (s 5) (s 5 + q) (by ring)
      have w10576 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs10577 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m2 m3 m4 m5 j3 j4 p3 p4 p5 g3 g4 hs10465 hs10472 hs10542 w10569 hs10571 l10572 w10576 A10574; rcases A10574 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10574
      have l10578 := L8 (0) (s 5 + q) (by clear * - hs10577; omega) (by clear * - hs10577; omega)
      have l10579 := L8 (0) (s 5 + q - 1) (by clear * - hs10577; omega) (by clear * - hs10577; omega)
      have A10580 := loc2t (s 6 + q)
      have w10581 := Wc (s 6) (s 6 + q) (by ring)
      have w10582 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs10583 : s 6 + q = (s 0 + 1 * K) := by clear * - hs10542; omega
      clear A10580
      have l10584 := L0 (1) (s 6 + q) (by clear * - hs10542; omega) (by clear * - m6 hs10465; omega)
      have l10585 := L8 (0) (s 6 + q - 1) (by clear * - m5 hs10577; omega) (by clear * - hs10542; omega)
      have A10586 := loc2u (s 4 - q)
      have w10587 := Wc (s 4 - q) (s 4) (by ring)
      have w10588 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (clear * - m2 m3 m4 m5 m6 j1 j3 j4 p1 p3 p4 p8 g1 g3 g4 hs10451 w10471 hs10472 l10532 w10569 hs10571 l10572 w10587 A10586; rcases A10586 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub10461 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs10451 : s 0 + q = (s 2 + 0 * K))
    (hs10458 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w10449 := Wc (s 0) (s 0 + q) (by ring)
  have w10450 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l10452 := L2 (0) (s 0 + q) (by clear * - hs10451; omega) (by clear * - m2 hs10451; omega)
  have l10453 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs10451; omega) (by clear * - hs10451; omega)
  have w10456 := Wc (s 2 - q) (s 2) (by ring)
  have w10457 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l10459 := L0 (0) (s 2 - q) (by clear * - hs10451; omega) (by clear * - m0 hs10451; omega)
  have l10460 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs10451; omega) (by clear * - hs10451; omega)
  have A10462 := loc2t (s 7 + q)
  have w10463 := Wc (s 7) (s 7 + q) (by ring)
  have w10464 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs10465 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 1 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j7 j8 p8 p0 g7 g8 w10450 hs10451 l10453 w10464 A10462; rcases A10462 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10462
  rcases hs10465 with hs10465 | hs10465
  ·
    have l10466 := L0 (1) (s 7 + q) (by clear * - hs10465; omega) (by clear * - hs10465; omega)
    have l10467 := L0 (1) (s 7 + q - 1) (by clear * - hs10465; omega) (by clear * - hs10465; omega)
    exact sub10468 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs10451 hs10458 hs10465
  ·
    have l10589 := L1 (1) (s 7 + q) (by clear * - hs10465; omega) (by clear * - m1 hs10465; omega)
    have l10590 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs10465; omega) (by clear * - hs10465; omega)
    have A10591 := loc2t (s 8 + q)
    have w10592 := Wc (s 8) (s 8 + q) (by ring)
    have w10593 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs10594 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m7 m8 hlast hs10451 hs10465; omega
    clear A10591
    have l10595 := L1 (1) (s 8 + q) (by clear * - hs10594; omega) (by clear * - hs10594; omega)
    have l10596 := L1 (1) (s 8 + q - 1) (by clear * - hs10594; omega) (by clear * - hs10594; omega)
    have A10597 := loc2u (s 1 - q)
    have w10598 := Wc (s 1 - q) (s 1) (by ring)
    have w10599 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs10600 : s 1 - q = (s 7 - 1 * K) := by clear * - hs10465; omega
    clear A10597
    have l10601 := L7 (-1) (s 1 - q) (by clear * - hs10600; omega) (by clear * - hs10594; omega)
    have l10602 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs10600; omega) (by clear * - hs10465; omega)
    have A10603 := loc2u (s 0 - q)
    have w10604 := Wc (s 0 - q) (s 0) (by ring)
    have w10605 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs10606 : s 0 - q = (s 5 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by clear * - hq1 hA m2 m3 m4 m5 j1 j4 j7 j8 p1 p4 p7 p8 p0 g1 g4 g7 g8 w10449 hs10451 l10452 w10463 l10589 w10604 w10605 A10603; rcases A10603 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10603
    rcases hs10606 with hs10606 | hs10606
    ·
      have l10607 := L5 (-1) (s 0 - q) (by clear * - hs10606; omega) (by clear * - m5 hs10606; omega)
      have l10608 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs10606; omega) (by clear * - hs10606; omega)
      have A10609 := loc2t (s 5 + q)
      have w10610 := Wc (s 5) (s 5 + q) (by ring)
      have w10611 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs10612 : s 5 + q = (s 0 + 1 * K) := by clear * - hs10606; omega
      clear A10609
      have l10613 := L0 (1) (s 5 + q) (by clear * - hs10606; omega) (by clear * - m0 hs10612; omega)
      have l10614 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs10612; omega) (by clear * - hs10612; omega)
      have A10615 := loc2t (s 6 + q)
      have w10616 := Wc (s 6) (s 6 + q) (by ring)
      have w10617 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs10618 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 hs10465 hs10606; omega
      clear A10615
      have l10619 := L0 (1) (s 6 + q) (by clear * - hs10618; omega) (by clear * - hs10618; omega)
      have l10620 := L0 (1) (s 6 + q - 1) (by clear * - hs10618; omega) (by clear * - hs10618; omega)
      have A10621 := loc2u (s 5 - q)
      have w10622 := Wc (s 5 - q) (s 5) (by ring)
      have w10623 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs10624 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j3 j4 p3 p4 p5 g3 g4 w10449 hs10451 l10452 hs10465 hs10594 hs10612 w10623 A10621; rcases A10621 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10621
      have l10625 := L1 (0) (s 5 - q) (by clear * - hs10624; omega) (by clear * - hs10624; omega)
      have l10626 := L1 (0) (s 5 - q - 1) (by clear * - hs10624; omega) (by clear * - hs10624; omega)
      have A10627 := loc2t (s 2 + q)
      have w10628 := Wc (s 2) (s 2 + q) (by ring)
      have w10629 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (clear * - hA m2 m3 m4 j3 j4 j8 p3 p4 p5 p8 g3 g4 g8 hs10451 w10463 hs10465 l10589 hs10606 hs10618 w10623 hs10624 l10626 w10628 A10627; rcases A10627 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l10630 := L6 (-1) (s 0 - q) (by clear * - hs10606; omega) (by clear * - m0 hs10600; omega)
      have l10631 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs10606; omega) (by clear * - hs10606; omega)
      have A10632 := loc2t (s 2 + q)
      have w10633 := Wc (s 2) (s 2 + q) (by ring)
      have w10634 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs10635 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j1 j7 j8 p1 p2 p7 p8 p0 g1 g7 g8 w10449 w10450 hs10451 l10452 l10453 w10463 hs10465 l10589 hs10594 hs10606 w10633 w10634 A10632; rcases A10632 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10632
      have l10636 := L7 (0) (s 2 + q) (by clear * - hs10635; omega) (by clear * - hs10635; omega)
      have l10637 := L7 (0) (s 2 + q - 1) (by clear * - hs10635; omega) (by clear * - hs10635; omega)
      have A10638 := loc2t (s 5 + q)
      have w10639 := Wc (s 5) (s 5 + q) (by ring)
      have w10640 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs10641 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m2 m3 m4 m5 m6 j5 j8 p8 p0 g5 g8 hs10465 hs10594 w10605 hs10606 l10631 hs10635 w10640 A10638; rcases A10638 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10638
      have l10642 := L8 (0) (s 5 + q) (by clear * - hs10641; omega) (by clear * - hs10641; omega)
      have l10643 := L8 (0) (s 5 + q - 1) (by clear * - hs10641; omega) (by clear * - hs10641; omega)
      have A10644 := loc2t (s 6 + q)
      have w10645 := Wc (s 6) (s 6 + q) (by ring)
      have w10646 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs10647 : s 6 + q = (s 0 + 1 * K) := by clear * - hs10606; omega
      clear A10644
      have l10648 := L0 (1) (s 6 + q) (by clear * - hs10606; omega) (by clear * - m6 hs10465; omega)
      have l10649 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs10606; omega) (by clear * - hs10606; omega)
      have A10650 := loc2u (s 4 - q)
      have w10651 := Wc (s 4 - q) (s 4) (by ring)
      have w10652 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (clear * - m2 m3 m4 m5 m6 j3 j4 p3 p4 g3 g4 w10449 hs10451 l10452 w10463 l10589 hs10594 hs10600 hs10606 w10633 l10636 w10651 A10650; rcases A10650 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub10454 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs10451 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w10449 := Wc (s 0) (s 0 + q) (by ring)
  have w10450 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l10452 := L2 (0) (s 0 + q) (by clear * - hs10451; omega) (by clear * - m2 hs10451; omega)
  have l10453 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs10451; omega) (by clear * - hs10451; omega)
  have A10455 := loc2u (s 2 - q)
  have w10456 := Wc (s 2 - q) (s 2) (by ring)
  have w10457 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs10458 : s 2 - q = (s 0 + 0 * K) := by clear * - hs10451; omega
  clear A10455
  have l10459 := L0 (0) (s 2 - q) (by clear * - hs10451; omega) (by clear * - m0 hs10451; omega)
  have l10460 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs10451; omega) (by clear * - hs10451; omega)
  exact sub10461 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs10451 hs10458

theorem sub10447 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A10448 := loc2t (s 0 + q)
  have w10449 := Wc (s 0) (s 0 + q) (by ring)
  have w10450 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs10451 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g7 g8 w10449 w10450 A10448; rcases A10448 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10448
  rcases hs10451 with hs10451 | hs10451 | hs10451
  ·
    have l10452 := L2 (0) (s 0 + q) (by clear * - hs10451; omega) (by clear * - m2 hs10451; omega)
    have l10453 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs10451; omega) (by clear * - hs10451; omega)
    exact sub10454 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs10451
  ·
    have l10653 := L5 (0) (s 0 + q) (by clear * - hs10451; omega) (by clear * - m5 hs10451; omega)
    have l10654 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs10451; omega) (by clear * - hs10451; omega)
    have A10655 := loc2u (s 0 - q)
    have w10656 := Wc (s 0 - q) (s 0) (by ring)
    have w10657 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j7 k2 p1 p2 p3 p4 p7 p0 g1 g3 g4 g7 w10449 w10450 hs10451 l10653 l10654 w10656 w10657 A10655; rcases A10655 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10658 := L6 (0) (s 0 + q) (by clear * - hs10451; omega) (by clear * - m6 hs10451; omega)
    have l10659 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs10451; omega) (by clear * - hs10451; omega)
    have A10660 := loc2t (s 5 + q)
    have w10661 := Wc (s 5) (s 5 + q) (by ring)
    have w10662 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs10663 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j5 j7 j8 p7 p8 p0 g5 g7 g8 w10450 hs10451 l10659 w10662 A10660; rcases A10660 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10660
    have l10664 := L8 (0) (s 5 + q) (by clear * - hs10663; omega) (by clear * - hs10663; omega)
    have l10665 := L8 (0) (s 5 + q - 1) (by clear * - hs10663; omega) (by clear * - hs10663; omega)
    have A10666 := loc2t (s 6 + q)
    have w10667 := Wc (s 6) (s 6 + q) (by ring)
    have w10668 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j7 j8 p7 p8 g7 g8 hs10451 hs10663 w10667 A10666; rcases A10666 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub10669 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A10670 := loc2t (s 0 + q)
  have w10671 := Wc (s 0) (s 0 + q) (by ring)
  have w10672 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs10673 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j7 j8 k2 k5 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g3 g4 g7 g8 w10671 w10672 A10670; rcases A10670 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10670
  rcases hs10673 with hs10673 | hs10673 | hs10673 | hs10673 | hs10673 | hs10673
  ·
    have l10674 := L0 (0) (s 0 + q) (by clear * - hs10673; omega) (by clear * - hs10673; omega)
    have l10675 := L0 (0) (s 0 + q - 1) (by clear * - hs10673; omega) (by clear * - hs10673; omega)
    have A10676 := loc2t (s 3 + q)
    have w10677 := Wc (s 3) (s 3 + q) (by ring)
    have w10678 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs10679 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g6 w10672 hs10673 l10675 w10677 w10678 A10676; rcases A10676 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10676
    have l10680 := L8 (0) (s 3 + q) (by clear * - hs10679; omega) (by clear * - hs10679; omega)
    have l10681 := L8 (0) (s 3 + q - 1) (by clear * - hs10679; omega) (by clear * - hs10679; omega)
    have A10682 := loc2t (s 1 + q)
    have w10683 := Wc (s 1) (s 1 + q) (by ring)
    have w10684 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs10685 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 k5 k7 p1 p4 p5 p6 p7 p0 g0 g3 g4 g6 w10672 hs10673 l10675 w10678 hs10679 l10681 w10684 A10682; rcases A10682 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10682
    have l10686 := L8 (0) (s 1 + q) (by clear * - hs10685; omega) (by clear * - hs10685; omega)
    have l10687 := L8 (0) (s 1 + q - 1) (by clear * - hs10685; omega) (by clear * - hs10685; omega)
    have A10688 := loc2t (s 2 + q)
    have w10689 := Wc (s 2) (s 2 + q) (by ring)
    have w10690 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10691 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - m1 m2 hs10679 hs10685; omega
    clear A10688
    have l10692 := L8 (0) (s 2 + q) (by clear * - hs10691; omega) (by clear * - hs10691; omega)
    have l10693 := L8 (0) (s 2 + q - 1) (by clear * - hs10691; omega) (by clear * - hs10691; omega)
    have A10694 := loc2t (s 4 + q)
    have w10695 := Wc (s 4) (s 4 + q) (by ring)
    have w10696 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w10672 hs10673 l10675 hs10679 w10695 A10694; rcases A10694 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10697 := L2 (0) (s 0 + q) (by clear * - hs10673; omega) (by clear * - m2 hs10673; omega)
    have l10698 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs10673; omega) (by clear * - hs10673; omega)
    have A10699 := loc2t (s 6 + q)
    have w10700 := Wc (s 6) (s 6 + q) (by ring)
    have w10701 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs10702 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j6 j7 j8 k2 p1 p2 p7 p8 p0 g1 g6 g7 g8 w10671 hs10673 l10697 w10700 w10701 A10699; rcases A10699 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10699
    have l10703 := L7 (0) (s 6 + q) (by clear * - hs10702; omega) (by clear * - hs10702; omega)
    have l10704 := L7 (0) (s 6 + q - 1) (by clear * - hs10702; omega) (by clear * - hs10702; omega)
    have A10705 := loc2t (s 2 + q)
    have w10706 := Wc (s 2) (s 2 + q) (by ring)
    have w10707 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j1 j2 j6 j8 k2 p1 p2 p8 p0 g1 g6 g8 w10671 hs10673 l10697 w10701 hs10702 l10704 w10706 A10705; rcases A10705 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10708 := L2 (0) (s 0 + q) (by clear * - hs10673; omega) (by clear * - hs10673; omega)
    have l10709 := L2 (0) (s 0 + q - 1) (by clear * - hs10673; omega) (by clear * - hs10673; omega)
    have A10710 := loc2t (s 6 + q)
    have w10711 := Wc (s 6) (s 6 + q) (by ring)
    have w10712 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs10713 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) := by clear * - hA m1 m3 m4 m5 m6 m7 m8 hlast j0 j2 j3 j4 j5 j6 k2 k5 p2 p3 p4 p5 p6 p0 g3 g4 g6 w10671 w10672 hs10673 l10708 l10709 w10711 w10712 A10710; rcases A10710 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10710
    have l10714 := L7 (0) (s 6 + q) (by clear * - hs10713; omega) (by clear * - hs10713; omega)
    have l10715 := L7 (0) (s 6 + q - 1) (by clear * - hs10713; omega) (by clear * - hs10713; omega)
    have A10716 := loc2t (s 2 + q)
    have w10717 := Wc (s 2) (s 2 + q) (by ring)
    have w10718 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10719 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by clear * - m0 m1 m3 m4 m5 m6 m8 hlast j0 j3 j4 j5 j6 k5 p3 p4 p5 p6 g3 g4 g6 w10671 w10672 hs10673 l10708 l10709 w10711 hs10713 l10714 w10717 A10716; rcases A10716 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10716
    have l10720 := L2 (0) (s 2 + q) (by clear * - hs10719; omega) (by clear * - hs10719; omega)
    have l10721 := L2 (0) (s 2 + q - 1) (by clear * - hs10719; omega) (by clear * - hs10719; omega)
    have A10722 := loc2t (s 1 + q)
    have w10723 := Wc (s 1) (s 1 + q) (by ring)
    have w10724 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs10725 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m4 m5 m8 hlast hs10713 hs10719; omega
    clear A10722
    have l10726 := L2 (0) (s 1 + q) (by clear * - hs10725; omega) (by clear * - hs10725; omega)
    have l10727 := L2 (0) (s 1 + q - 1) (by clear * - hs10725; omega) (by clear * - hs10725; omega)
    have A10728 := loc2t (s 3 + q)
    have w10729 := Wc (s 3) (s 3 + q) (by ring)
    have w10730 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m4 m5 m6 m8 hlast j0 j8 p3 p8 p0 g0 g8 w10671 l10708 w10711 hs10713 l10714 hs10719 w10730 A10728; rcases A10728 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10731 := L5 (0) (s 0 + q) (by clear * - hs10673; omega) (by clear * - m5 hs10673; omega)
    have l10732 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs10673; omega) (by clear * - hs10673; omega)
    have A10733 := loc2t (s 2 + q)
    have w10734 := Wc (s 2) (s 2 + q) (by ring)
    have w10735 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10736 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j3 j4 j7 j8 p3 p4 p7 p8 p0 g3 g4 g7 g8 w10672 hs10673 l10732 w10734 A10733; rcases A10733 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10733
    have l10737 := L5 (0) (s 2 + q) (by clear * - hs10736; omega) (by clear * - hs10736; omega)
    have l10738 := L5 (0) (s 2 + q - 1) (by clear * - hs10736; omega) (by clear * - hs10736; omega)
    have A10739 := loc2t (s 1 + q)
    have w10740 := Wc (s 1) (s 1 + q) (by ring)
    have w10741 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs10742 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs10673 hs10736; omega
    clear A10739
    have l10743 := L5 (0) (s 1 + q) (by clear * - hs10742; omega) (by clear * - hs10742; omega)
    have l10744 := L5 (0) (s 1 + q - 1) (by clear * - hs10742; omega) (by clear * - hs10742; omega)
    have A10745 := loc2t (s 3 + q)
    have w10746 := Wc (s 3) (s 3 + q) (by ring)
    have w10747 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs10748 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j3 j4 j7 j8 p1 p2 p3 p4 p7 p8 p0 g1 g3 g4 g7 g8 w10672 l10732 w10734 w10735 l10737 l10738 hs10742 w10746 w10747 A10745; rcases A10745 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10745
    have l10749 := L5 (0) (s 3 + q) (by clear * - hs10748; omega) (by clear * - hs10748; omega)
    have l10750 := L5 (0) (s 3 + q - 1) (by clear * - hs10748; omega) (by clear * - hs10748; omega)
    have A10751 := loc2t (s 4 + q)
    have w10752 := Wc (s 4) (s 4 + q) (by ring)
    have w10753 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs10754 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j3 j4 j7 j8 p1 p2 p3 p4 p7 p8 p0 g1 g3 g4 g7 g8 w10672 l10732 w10734 w10735 l10737 l10738 hs10748 w10752 w10753 A10751; rcases A10751 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10751
    have l10755 := L8 (0) (s 4 + q) (by clear * - hs10754; omega) (by clear * - hs10754; omega)
    have l10756 := L8 (0) (s 4 + q - 1) (by clear * - hs10754; omega) (by clear * - hs10754; omega)
    have A10757 := loc2t (s 5 + q)
    have w10758 := Wc (s 5) (s 5 + q) (by ring)
    have w10759 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m4 m6 m7 j3 j4 p3 p4 p5 g3 g4 hs10673 w10734 l10737 hs10742 hs10748 hs10754 w10758 w10759 A10757; rcases A10757 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10760 := L8 (0) (s 0 + q) (by clear * - hs10673; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast; omega)
    have l10761 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs10673; omega) (by clear * - hs10673; omega)
    have A10762 := loc2t (s 1 + q)
    have w10763 := Wc (s 1) (s 1 + q) (by ring)
    have w10764 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs10765 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hs10673; omega
    clear A10762
    have l10766 := L8 (0) (s 1 + q) (by clear * - hs10765; omega) (by clear * - hs10765; omega)
    have l10767 := L8 (0) (s 1 + q - 1) (by clear * - hs10765; omega) (by clear * - hs10765; omega)
    have A10768 := loc2t (s 2 + q)
    have w10769 := Wc (s 2) (s 2 + q) (by ring)
    have w10770 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10771 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 hs10673 hs10765; omega
    clear A10768
    have l10772 := L8 (0) (s 2 + q) (by clear * - hs10771; omega) (by clear * - hs10771; omega)
    have l10773 := L8 (0) (s 2 + q - 1) (by clear * - hs10771; omega) (by clear * - hs10771; omega)
    have A10774 := loc2t (s 3 + q)
    have w10775 := Wc (s 3) (s 3 + q) (by ring)
    have w10776 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs10777 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 hs10673 hs10765; omega
    clear A10774
    have l10778 := L8 (0) (s 3 + q) (by clear * - hs10777; omega) (by clear * - hs10777; omega)
    have l10779 := L8 (0) (s 3 + q - 1) (by clear * - hs10777; omega) (by clear * - hs10777; omega)
    have A10780 := loc2t (s 4 + q)
    have w10781 := Wc (s 4) (s 4 + q) (by ring)
    have w10782 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j3 j4 p3 p4 p0 g0 g3 g4 hs10765 w10769 l10772 w10781 A10780; rcases A10780 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10783 := L8 (0) (s 0 + q) (by clear * - hs10673; omega) (by clear * - hs10673; omega)
    have l10784 := L8 (0) (s 0 + q - 1) (by clear * - hs10673; omega) (by clear * - hs10673; omega)
    have A10785 := loc2t (s 1 + q)
    have w10786 := Wc (s 1) (s 1 + q) (by ring)
    have w10787 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs10788 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hs10673; omega
    clear A10785
    have l10789 := L8 (0) (s 1 + q) (by clear * - hs10788; omega) (by clear * - hs10788; omega)
    have l10790 := L8 (0) (s 1 + q - 1) (by clear * - hs10788; omega) (by clear * - hs10788; omega)
    have A10791 := loc2t (s 2 + q)
    have w10792 := Wc (s 2) (s 2 + q) (by ring)
    have w10793 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10794 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hs10673; omega
    clear A10791
    have l10795 := L8 (0) (s 2 + q) (by clear * - hs10794; omega) (by clear * - hs10794; omega)
    have l10796 := L8 (0) (s 2 + q - 1) (by clear * - hs10794; omega) (by clear * - hs10794; omega)
    have A10797 := loc2t (s 3 + q)
    have w10798 := Wc (s 3) (s 3 + q) (by ring)
    have w10799 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs10800 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hs10673; omega
    clear A10797
    have l10801 := L8 (0) (s 3 + q) (by clear * - hs10800; omega) (by clear * - hs10800; omega)
    have l10802 := L8 (0) (s 3 + q - 1) (by clear * - hs10800; omega) (by clear * - hs10800; omega)
    have A10803 := loc2t (s 4 + q)
    have w10804 := Wc (s 4) (s 4 + q) (by ring)
    have w10805 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j3 j4 p3 p4 g3 g4 hs10673 w10792 l10795 w10804 A10803; rcases A10803 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub10834 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs10810 : s 0 + q = (s 2 + 0 * K))
    (hs10817 : s 2 - q = (s 0 + 0 * K))
    (hs10824 : s 8 + q = (s 1 + 1 * K))
    (hs10831 : s 1 - q = (s 8 - 1 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w10808 := Wc (s 0) (s 0 + q) (by ring)
  have w10809 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l10811 := L2 (0) (s 0 + q) (by clear * - hs10810; omega) (by clear * - m2 hs10810; omega)
  have l10812 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs10810; omega) (by clear * - hs10810; omega)
  have w10815 := Wc (s 2 - q) (s 2) (by ring)
  have w10816 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l10818 := L0 (0) (s 2 - q) (by clear * - hs10810; omega) (by clear * - m0 hs10810; omega)
  have l10819 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs10810; omega) (by clear * - hs10810; omega)
  have w10822 := Wc (s 8) (s 8 + q) (by ring)
  have w10823 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l10825 := L1 (1) (s 8 + q) (by clear * - hs10824; omega) (by clear * - m1 hs10824; omega)
  have l10826 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs10824; omega) (by clear * - hs10824; omega)
  have w10829 := Wc (s 1 - q) (s 1) (by ring)
  have w10830 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l10832 := L8 (-1) (s 1 - q) (by clear * - hs10831; omega) (by clear * - m8 hlast hs10824; omega)
  have l10833 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs10824; omega) (by clear * - hs10831; omega)
  have A10835 := loc2u (s 0 - q)
  have w10836 := Wc (s 0 - q) (s 0) (by ring)
  have w10837 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs10838 : s 0 - q = (s 5 - 1 * K) ∨ s 0 - q = (s 7 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 j8 k5 k7 p3 p4 p5 p6 p7 p8 p0 g3 g4 g6 g8 w10808 hs10810 l10811 w10836 w10837 A10835; rcases A10835 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10835
  rcases hs10838 with hs10838 | hs10838
  ·
    have l10839 := L5 (-1) (s 0 - q) (by clear * - hs10838; omega) (by clear * - m5 hs10838; omega)
    have l10840 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs10838; omega) (by clear * - hs10838; omega)
    have A10841 := loc2t (s 5 + q)
    have w10842 := Wc (s 5) (s 5 + q) (by ring)
    have w10843 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs10844 : s 5 + q = (s 0 + 1 * K) := by clear * - hs10838; omega
    clear A10841
    have l10845 := L0 (1) (s 5 + q) (by clear * - hs10838; omega) (by clear * - m5 m6 m7 hs10831; omega)
    have l10846 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs10838; omega) (by clear * - hs10838; omega)
    have A10847 := loc2t (s 6 + q)
    have w10848 := Wc (s 6) (s 6 + q) (by ring)
    have w10849 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs10850 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 m7 hs10831 hs10844; omega
    clear A10847
    have l10851 := L0 (1) (s 6 + q) (by clear * - hs10850; omega) (by clear * - hs10850; omega)
    have l10852 := L0 (1) (s 6 + q - 1) (by clear * - hs10850; omega) (by clear * - hs10850; omega)
    have A10853 := loc2t (s 2 + q)
    have w10854 := Wc (s 2) (s 2 + q) (by ring)
    have w10855 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10856 : s 2 + q = (s 7 + 0 * K) := by clear * - hA m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 k5 p2 p3 p4 p5 p6 p0 g3 g4 g6 w10809 hs10810 l10812 hs10838 w10848 l10851 w10854 w10855 A10853; rcases A10853 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10853
    have l10857 := L7 (0) (s 2 + q) (by clear * - hs10856; omega) (by clear * - m7 hs10856; omega)
    have l10858 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs10856; omega) (by clear * - hs10856; omega)
    have A10859 := loc2t (s 3 + q)
    have w10860 := Wc (s 3) (s 3 + q) (by ring)
    have w10861 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs10862 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 j0 j4 j5 j6 k5 p4 p5 p6 p0 g4 g6 hs10824 hs10844 w10848 l10851 hs10856 w10860 A10859; rcases A10859 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10859
    have l10863 := L7 (0) (s 3 + q) (by clear * - hs10862; omega) (by clear * - hs10862; omega)
    have l10864 := L7 (0) (s 3 + q - 1) (by clear * - hs10862; omega) (by clear * - hs10862; omega)
    have A10865 := loc2t (s 4 + q)
    have w10866 := Wc (s 4) (s 4 + q) (by ring)
    have w10867 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs10868 : s 4 + q = (s 8 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 j0 j2 j3 j4 j5 j6 j7 k2 k5 p2 p3 p4 p5 p6 p7 p0 g3 g4 g6 g7 w10809 l10812 hs10824 hs10844 w10848 l10851 hs10862 w10866 w10867 A10865; rcases A10865 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10865
    have l10869 := L8 (0) (s 4 + q) (by clear * - hs10868; omega) (by clear * - m4 hs10838; omega)
    have l10870 := L7 (0) (s 4 + q - 1) (by clear * - m3 hs10862; omega) (by clear * - hs10868; omega)
    have A10871 := loc2t (s 7 + q)
    have w10872 := Wc (s 7) (s 7 + q) (by ring)
    have w10873 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs10874 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m6 hs10831 hs10850 hs10862; omega
    clear A10871
    have l10875 := L0 (1) (s 7 + q) (by clear * - hs10874; omega) (by clear * - hs10874; omega)
    have l10876 := L0 (1) (s 7 + q - 1) (by clear * - hs10874; omega) (by clear * - hs10874; omega)
    have A10877 := loc2u (s 3 - q)
    have w10878 := Wc (s 3 - q) (s 3) (by ring)
    have w10879 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs10880 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - hq2 m2 hs10810 hs10824 hs10862; omega
    clear A10877
    have l10881 := L0 (0) (s 3 - q) (by clear * - hs10880; omega) (by clear * - hs10880; omega)
    have l10882 := L0 (0) (s 3 - q - 1) (by clear * - hs10880; omega) (by clear * - hs10880; omega)
    have A10883 := loc2u (s 4 - q)
    have w10884 := Wc (s 4 - q) (s 4) (by ring)
    have w10885 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (clear * - m1 m5 m6 j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 hs10810 hs10824 w10837 hs10838 l10840 hs10856 hs10862 hs10868 w10884 w10885 A10883; rcases A10883 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l10886 := L7 (-1) (s 0 - q) (by clear * - hs10838; omega) (by clear * - m0 hs10824; omega)
    have l10887 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs10838; omega) (by clear * - hs10838; omega)
    have A10888 := loc2t (s 2 + q)
    have w10889 := Wc (s 2) (s 2 + q) (by ring)
    have w10890 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs10891 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j3 j4 j5 j6 k5 p3 p4 p5 p6 p0 g3 g4 g6 w10808 hs10810 l10811 w10837 hs10838 l10887 w10889 A10888; rcases A10888 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10888
    have l10892 := L7 (0) (s 2 + q) (by clear * - hs10891; omega) (by clear * - hs10891; omega)
    have l10893 := L7 (0) (s 2 + q - 1) (by clear * - hs10891; omega) (by clear * - hs10891; omega)
    have A10894 := loc2t (s 1 + q)
    have w10895 := Wc (s 1) (s 1 + q) (by ring)
    have w10896 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs10897 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j1 j8 p2 p8 p0 g1 g8 hs10810 hs10824 w10837 hs10838 l10887 w10890 hs10891 l10893 w10896 A10894; rcases A10894 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10894
    have l10898 := L7 (0) (s 1 + q) (by clear * - hs10897; omega) (by clear * - hs10897; omega)
    have l10899 := L7 (0) (s 1 + q - 1) (by clear * - hs10897; omega) (by clear * - hs10897; omega)
    have A10900 := loc2t (s 5 + q)
    have w10901 := Wc (s 5) (s 5 + q) (by ring)
    have w10902 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs10903 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m6 j3 j4 p3 p4 p5 g3 g4 hs10810 hs10838 w10889 l10892 hs10897 w10902 A10900; rcases A10900 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10900
    have l10904 := L8 (0) (s 5 + q) (by clear * - hs10903; omega) (by clear * - hs10903; omega)
    have l10905 := L8 (0) (s 5 + q - 1) (by clear * - hs10903; omega) (by clear * - hs10903; omega)
    have A10906 := loc2t (s 6 + q)
    have w10907 := Wc (s 6) (s 6 + q) (by ring)
    have w10908 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs10909 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - m5 m6 hs10838 hs10903; omega
    clear A10906
    have l10910 := L8 (0) (s 6 + q) (by clear * - hs10909; omega) (by clear * - hs10909; omega)
    have l10911 := L8 (0) (s 6 + q - 1) (by clear * - hs10909; omega) (by clear * - hs10909; omega)
    have A10912 := loc2t (s 7 + q)
    have w10913 := Wc (s 7) (s 7 + q) (by ring)
    have w10914 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs10915 : s 7 + q = (s 0 + 1 * K) := by clear * - hs10838; omega
    clear A10912
    have l10916 := L0 (1) (s 7 + q) (by clear * - hs10838; omega) (by clear * - hs10831 hs10897; omega)
    have l10917 := L8 (0) (s 7 + q - 1) (by clear * - m8 hlast hs10838; omega) (by clear * - hs10838; omega)
    have A10918 := loc2u (s 3 - q)
    have w10919 := Wc (s 3 - q) (s 3) (by ring)
    have w10920 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 j0 j3 j6 j7 k7 p3 p6 p7 p0 g3 g6 hs10810 hs10824 w10889 l10892 hs10897 w10901 l10904 w10919 A10918; rcases A10918 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub10827 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs10810 : s 0 + q = (s 2 + 0 * K))
    (hs10817 : s 2 - q = (s 0 + 0 * K))
    (hs10824 : s 8 + q = (s 1 + 1 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w10808 := Wc (s 0) (s 0 + q) (by ring)
  have w10809 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l10811 := L2 (0) (s 0 + q) (by clear * - hs10810; omega) (by clear * - m2 hs10810; omega)
  have l10812 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs10810; omega) (by clear * - hs10810; omega)
  have w10815 := Wc (s 2 - q) (s 2) (by ring)
  have w10816 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l10818 := L0 (0) (s 2 - q) (by clear * - hs10810; omega) (by clear * - m0 hs10810; omega)
  have l10819 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs10810; omega) (by clear * - hs10810; omega)
  have w10822 := Wc (s 8) (s 8 + q) (by ring)
  have w10823 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l10825 := L1 (1) (s 8 + q) (by clear * - hs10824; omega) (by clear * - m1 hs10824; omega)
  have l10826 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs10824; omega) (by clear * - hs10824; omega)
  have A10828 := loc2u (s 1 - q)
  have w10829 := Wc (s 1 - q) (s 1) (by ring)
  have w10830 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs10831 : s 1 - q = (s 8 - 1 * K) := by clear * - hs10824; omega
  clear A10828
  have l10832 := L8 (-1) (s 1 - q) (by clear * - hs10831; omega) (by clear * - m8 hlast hs10824; omega)
  have l10833 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs10824; omega) (by clear * - hs10831; omega)
  exact sub10834 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs10810 hs10817 hs10824 hs10831

theorem sub10820 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs10810 : s 0 + q = (s 2 + 0 * K))
    (hs10817 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w10808 := Wc (s 0) (s 0 + q) (by ring)
  have w10809 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l10811 := L2 (0) (s 0 + q) (by clear * - hs10810; omega) (by clear * - m2 hs10810; omega)
  have l10812 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs10810; omega) (by clear * - hs10810; omega)
  have w10815 := Wc (s 2 - q) (s 2) (by ring)
  have w10816 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l10818 := L0 (0) (s 2 - q) (by clear * - hs10810; omega) (by clear * - m0 hs10810; omega)
  have l10819 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs10810; omega) (by clear * - hs10810; omega)
  have A10821 := loc2t (s 8 + q)
  have w10822 := Wc (s 8) (s 8 + q) (by ring)
  have w10823 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs10824 : s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g6 g8 hs10810 w10822 w10823 A10821; rcases A10821 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10821
  rcases hs10824 with hs10824 | hs10824
  ·
    have l10825 := L1 (1) (s 8 + q) (by clear * - hs10824; omega) (by clear * - m1 hs10824; omega)
    have l10826 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs10824; omega) (by clear * - hs10824; omega)
    exact sub10827 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs10810 hs10817 hs10824
  ·
    have l10921 := L1 (1) (s 8 + q) (by clear * - hs10824; omega) (by clear * - hs10824; omega)
    have l10922 := L1 (1) (s 8 + q - 1) (by clear * - hs10824; omega) (by clear * - hs10824; omega)
    have A10923 := loc2u (s 0 - q)
    have w10924 := Wc (s 0 - q) (s 0) (by ring)
    have w10925 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs10926 : s 0 - q = (s 5 - 1 * K) ∨ s 0 - q = (s 7 - 1 * K) := by clear * - hq1 hA m2 m3 m4 m5 m6 j1 j3 j4 j7 j8 p1 p3 p4 p7 p8 p0 g1 g3 g4 g7 g8 hs10810 w10823 l10922 w10924 w10925 A10923; rcases A10923 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10923
    rcases hs10926 with hs10926 | hs10926
    ·
      have l10927 := L5 (-1) (s 0 - q) (by clear * - hs10926; omega) (by clear * - m5 hs10926; omega)
      have l10928 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs10926; omega) (by clear * - hs10926; omega)
      have A10929 := loc2t (s 5 + q)
      have w10930 := Wc (s 5) (s 5 + q) (by ring)
      have w10931 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs10932 : s 5 + q = (s 0 + 1 * K) := by clear * - hs10926; omega
      clear A10929
      have l10933 := L0 (1) (s 5 + q) (by clear * - hs10926; omega) (by clear * - m0 hs10932; omega)
      have l10934 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs10926; omega) (by clear * - hs10926; omega)
      have A10935 := loc2t (s 7 + q)
      have w10936 := Wc (s 7) (s 7 + q) (by ring)
      have w10937 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs10938 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m2 m3 m4 m5 m6 m7 j1 j7 p1 p8 g1 g7 hs10810 w10823 hs10824 l10922 hs10926 w10937 A10935; rcases A10935 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10935
      have l10939 := L1 (1) (s 7 + q) (by clear * - hs10938; omega) (by clear * - hs10938; omega)
      have l10940 := L1 (1) (s 7 + q - 1) (by clear * - hs10938; omega) (by clear * - hs10938; omega)
      have A10941 := loc2u (s 5 - q)
      have w10942 := Wc (s 5 - q) (s 5) (by ring)
      have w10943 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs10944 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j1 j8 p1 p5 p0 g1 g8 hs10810 w10823 hs10824 l10922 w10925 hs10926 l10928 hs10938 w10943 A10941; rcases A10941 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10941
      have l10945 := L1 (0) (s 5 - q) (by clear * - hs10944; omega) (by clear * - hs10944; omega)
      have l10946 := L1 (0) (s 5 - q - 1) (by clear * - hs10944; omega) (by clear * - hs10944; omega)
      have A10947 := loc2t (s 2 + q)
      have w10948 := Wc (s 2) (s 2 + q) (by ring)
      have w10949 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (clear * - m2 m3 m4 m5 m6 j0 j2 j3 j4 k2 p2 p3 p4 p5 p7 p8 p0 g3 g4 w10823 l10922 w10924 hs10926 l10927 w10937 hs10938 l10940 w10942 w10943 hs10944 l10945 l10946 w10948 A10947; rcases A10947 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l10950 := L7 (-1) (s 0 - q) (by clear * - hs10926; omega) (by clear * - m0 hs10824; omega)
      have l10951 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs10926; omega) (by clear * - hs10926; omega)
      have A10952 := loc2t (s 2 + q)
      have w10953 := Wc (s 2) (s 2 + q) (by ring)
      have w10954 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs10955 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m0 m2 m3 m4 m5 m6 j2 j8 p2 g2 g8 hs10810 w10823 hs10824 l10922 hs10926 w10953 A10952; rcases A10952 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10952
      have l10956 := L7 (0) (s 2 + q) (by clear * - hs10955; omega) (by clear * - hs10955; omega)
      have l10957 := L7 (0) (s 2 + q - 1) (by clear * - hs10955; omega) (by clear * - hs10955; omega)
      have A10958 := loc2t (s 5 + q)
      have w10959 := Wc (s 5) (s 5 + q) (by ring)
      have w10960 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs10961 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m2 m3 m4 m5 m6 j1 j3 j4 p1 p3 p4 p5 p8 g1 g3 g4 w10823 hs10824 l10922 hs10926 w10953 hs10955 l10956 w10960 A10958; rcases A10958 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A10958
      have l10962 := L8 (0) (s 5 + q) (by clear * - hs10961; omega) (by clear * - hs10961; omega)
      have l10963 := L8 (0) (s 5 + q - 1) (by clear * - hs10961; omega) (by clear * - hs10961; omega)
      have A10964 := loc2t (s 6 + q)
      have w10965 := Wc (s 6) (s 6 + q) (by ring)
      have w10966 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs10967 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - m5 m6 hs10926 hs10961; omega
      clear A10964
      have l10968 := L8 (0) (s 6 + q) (by clear * - hs10967; omega) (by clear * - hs10967; omega)
      have l10969 := L8 (0) (s 6 + q - 1) (by clear * - hs10967; omega) (by clear * - hs10967; omega)
      have A10970 := loc2t (s 7 + q)
      have w10971 := Wc (s 7) (s 7 + q) (by ring)
      have w10972 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs10973 : s 7 + q = (s 0 + 1 * K) := by clear * - hs10926; omega
      clear A10970
      have l10974 := L0 (1) (s 7 + q) (by clear * - hs10926; omega) (by clear * - m0 hs10973; omega)
      have l10975 := L8 (0) (s 7 + q - 1) (by clear * - m5 m6 hs10961; omega) (by clear * - hs10973; omega)
      have A10976 := loc2u (s 1 - q)
      have w10977 := Wc (s 1 - q) (s 1) (by ring)
      have w10978 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs10979 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by clear * - m0 hs10824 hs10973; omega
      clear A10976
      have l10980 := L7 (-1) (s 1 - q) (by clear * - hs10979; omega) (by clear * - hs10824; omega)
      have l10981 := L7 (-1) (s 1 - q - 1) (by clear * - hs10979; omega) (by clear * - hs10824; omega)
      have A10982 := loc2u (s 4 - q)
      have w10983 := Wc (s 4 - q) (s 4) (by ring)
      have w10984 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (clear * - m0 m2 m3 m4 m5 m6 j3 j4 p3 p4 p8 g3 g4 hs10810 w10823 hs10824 l10922 w10924 hs10926 l10950 w10953 l10956 w10983 A10982; rcases A10982 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub10813 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs10810 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w10808 := Wc (s 0) (s 0 + q) (by ring)
  have w10809 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l10811 := L2 (0) (s 0 + q) (by clear * - hs10810; omega) (by clear * - m2 hs10810; omega)
  have l10812 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs10810; omega) (by clear * - hs10810; omega)
  have A10814 := loc2u (s 2 - q)
  have w10815 := Wc (s 2 - q) (s 2) (by ring)
  have w10816 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs10817 : s 2 - q = (s 0 + 0 * K) := by clear * - hs10810; omega
  clear A10814
  have l10818 := L0 (0) (s 2 - q) (by clear * - hs10810; omega) (by clear * - m0 hs10810; omega)
  have l10819 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs10810; omega) (by clear * - hs10810; omega)
  exact sub10820 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs10810 hs10817

theorem sub10806 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A10807 := loc2t (s 0 + q)
  have w10808 := Wc (s 0) (s 0 + q) (by ring)
  have w10809 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs10810 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g6 g8 w10808 w10809 A10807; rcases A10807 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A10807
  rcases hs10810 with hs10810 | hs10810 | hs10810
  ·
    have l10811 := L2 (0) (s 0 + q) (by clear * - hs10810; omega) (by clear * - m2 hs10810; omega)
    have l10812 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs10810; omega) (by clear * - hs10810; omega)
    exact sub10813 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs10810
  ·
    have l10985 := L5 (0) (s 0 + q) (by clear * - hs10810; omega) (by clear * - m5 hs10810; omega)
    have l10986 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs10810; omega) (by clear * - hs10810; omega)
    have A10987 := loc2u (s 0 - q)
    have w10988 := Wc (s 0 - q) (s 0) (by ring)
    have w10989 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs10990 : s 0 - q = (s 7 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j6 k2 p1 p2 p3 p4 p6 p0 g1 g3 g4 g6 w10809 hs10810 l10986 w10988 w10989 A10987; rcases A10987 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10987
    have l10991 := L7 (-1) (s 0 - q) (by clear * - hs10990; omega) (by clear * - m7 hs10990; omega)
    have l10992 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs10990; omega) (by clear * - hs10990; omega)
    have A10993 := loc2t (s 5 + q)
    have w10994 := Wc (s 5) (s 5 + q) (by ring)
    have w10995 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs10996 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w10808 w10809 hs10810 l10985 l10986 hs10990 w10994 A10993; rcases A10993 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A10993
    have l10997 := L7 (0) (s 5 + q) (by clear * - hs10996; omega) (by clear * - hs10996; omega)
    have l10998 := L7 (0) (s 5 + q - 1) (by clear * - hs10996; omega) (by clear * - hs10996; omega)
    have A10999 := loc2t (s 2 + q)
    have w11000 := Wc (s 2) (s 2 + q) (by ring)
    have w11001 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m8 hlast j1 j3 j4 j7 p1 p2 p3 p4 p5 p7 g1 g3 g4 g7 hs10810 w10988 hs10990 l10991 w10995 hs10996 l10998 w11000 w11001 A10999; rcases A10999 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11002 := L7 (0) (s 0 + q) (by clear * - hs10810; omega) (by clear * - m7 hs10810; omega)
    have l11003 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs10810; omega) (by clear * - hs10810; omega)
    have A11004 := loc2t (s 7 + q)
    have w11005 := Wc (s 7) (s 7 + q) (by ring)
    have w11006 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs11007 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j8 p8 g8 hs10810 w11005 A11004; rcases A11004 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11004
    have l11008 := L7 (0) (s 7 + q) (by clear * - hs11007; omega) (by clear * - hs11007; omega)
    have l11009 := L7 (0) (s 7 + q - 1) (by clear * - hs11007; omega) (by clear * - hs11007; omega)
    have A11010 := loc2t (s 1 + q)
    have w11011 := Wc (s 1) (s 1 + q) (by ring)
    have w11012 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11013 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 hs10810 hs11007; omega
    clear A11010
    have l11014 := L7 (0) (s 1 + q) (by clear * - hs11013; omega) (by clear * - hs11013; omega)
    have l11015 := L7 (0) (s 1 + q - 1) (by clear * - hs11013; omega) (by clear * - hs11013; omega)
    have A11016 := loc2t (s 2 + q)
    have w11017 := Wc (s 2) (s 2 + q) (by ring)
    have w11018 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11019 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 hs11007 hs11013; omega
    clear A11016
    have l11020 := L7 (0) (s 2 + q) (by clear * - hs11019; omega) (by clear * - hs11019; omega)
    have l11021 := L7 (0) (s 2 + q - 1) (by clear * - hs11019; omega) (by clear * - hs11019; omega)
    have A11022 := loc2t (s 3 + q)
    have w11023 := Wc (s 3) (s 3 + q) (by ring)
    have w11024 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11025 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 hs11007 hs11013; omega
    clear A11022
    have l11026 := L7 (0) (s 3 + q) (by clear * - hs11025; omega) (by clear * - hs11025; omega)
    have l11027 := L7 (0) (s 3 + q - 1) (by clear * - hs11025; omega) (by clear * - hs11025; omega)
    have A11028 := loc2t (s 4 + q)
    have w11029 := Wc (s 4) (s 4 + q) (by ring)
    have w11030 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j3 j4 p3 p4 g3 g4 hs11007 hs11013 w11017 l11020 w11029 A11028; rcases A11028 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11031 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11032 := loc2t (s 0 + q)
  have w11033 := Wc (s 0) (s 0 + q) (by ring)
  have w11034 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs11035 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g6 g7 w11033 w11034 A11032; rcases A11032 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11032
  rcases hs11035 with hs11035 | hs11035
  ·
    have l11036 := L2 (0) (s 0 + q) (by clear * - hs11035; omega) (by clear * - m2 hs11035; omega)
    have l11037 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs11035; omega) (by clear * - hs11035; omega)
    have A11038 := loc2u (s 0 - q)
    have w11039 := Wc (s 0 - q) (s 0) (by ring)
    have w11040 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs11041 : s 0 - q = (s 5 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g6 g7 hs11035 w11039 w11040 A11038; rcases A11038 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11038
    have l11042 := L5 (-1) (s 0 - q) (by clear * - hs11041; omega) (by clear * - m5 hs11041; omega)
    have l11043 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs11041; omega) (by clear * - hs11041; omega)
    have A11044 := loc2t (s 2 + q)
    have w11045 := Wc (s 2) (s 2 + q) (by ring)
    have w11046 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11047 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j3 j4 j5 j6 j8 k5 p2 p3 p4 p5 p6 p8 p0 g3 g4 g6 g8 w11033 w11034 hs11035 l11036 l11037 w11039 hs11041 l11042 w11045 w11046 A11044; rcases A11044 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11044
    have l11048 := L5 (0) (s 2 + q) (by clear * - hs11047; omega) (by clear * - hs11047; omega)
    have l11049 := L5 (0) (s 2 + q - 1) (by clear * - hs11047; omega) (by clear * - hs11047; omega)
    have A11050 := loc2t (s 5 + q)
    have w11051 := Wc (s 5) (s 5 + q) (by ring)
    have w11052 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11053 : s 5 + q = (s 0 + 1 * K) := by clear * - hs11041; omega
    clear A11050
    have l11054 := L0 (1) (s 5 + q) (by clear * - hs11053; omega) (by clear * - m0 hs11041; omega)
    have l11055 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs11053; omega) (by clear * - hs11041; omega)
    have A11056 := loc2t (s 7 + q)
    have w11057 := Wc (s 7) (s 7 + q) (by ring)
    have w11058 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m4 m6 m7 m8 hlast j1 j6 j7 p1 p2 p6 p7 g1 g6 g7 hs11035 w11046 hs11047 l11049 w11057 A11056; rcases A11056 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11059 := L5 (0) (s 0 + q) (by clear * - hs11035; omega) (by clear * - m5 hs11035; omega)
    have l11060 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs11035; omega) (by clear * - hs11035; omega)
    have A11061 := loc2t (s 5 + q)
    have w11062 := Wc (s 5) (s 5 + q) (by ring)
    have w11063 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11064 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j6 j7 k2 p1 p2 p3 p4 p6 p7 p0 g1 g3 g4 g6 g7 w11033 w11034 hs11035 l11059 l11060 w11062 A11061; rcases A11061 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11061
    have l11065 := L5 (0) (s 5 + q) (by clear * - hs11064; omega) (by clear * - hs11064; omega)
    have l11066 := L5 (0) (s 5 + q - 1) (by clear * - hs11064; omega) (by clear * - hs11064; omega)
    have A11067 := loc2t (s 1 + q)
    have w11068 := Wc (s 1) (s 1 + q) (by ring)
    have w11069 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11070 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs11035 hs11064; omega
    clear A11067
    have l11071 := L5 (0) (s 1 + q) (by clear * - hs11070; omega) (by clear * - hs11070; omega)
    have l11072 := L5 (0) (s 1 + q - 1) (by clear * - hs11070; omega) (by clear * - hs11070; omega)
    have A11073 := loc2t (s 2 + q)
    have w11074 := Wc (s 2) (s 2 + q) (by ring)
    have w11075 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j3 j4 p3 p4 p5 g3 g4 hs11035 w11063 hs11064 l11066 w11074 A11073; rcases A11073 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11076 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11077 := loc2t (s 0 + q)
  have w11078 := Wc (s 0) (s 0 + q) (by ring)
  have w11079 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs11080 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g6 g7 g8 w11078 w11079 A11077; rcases A11077 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11077
  rcases hs11080 with hs11080 | hs11080
  ·
    have l11081 := L2 (0) (s 0 + q) (by clear * - hs11080; omega) (by clear * - m2 hs11080; omega)
    have l11082 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs11080; omega) (by clear * - hs11080; omega)
    have A11083 := loc2t (s 2 + q)
    have w11084 := Wc (s 2) (s 2 + q) (by ring)
    have w11085 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11086 : s 2 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 j0 j3 j4 j5 j6 j7 j8 k5 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g6 g7 g8 w11078 w11079 hs11080 l11081 l11082 w11084 w11085 A11083; rcases A11083 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11083
    have l11087 := L5 (0) (s 2 + q) (by clear * - hs11086; omega) (by clear * - m5 hs11086; omega)
    have l11088 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs11086; omega) (by clear * - hs11086; omega)
    have A11089 := loc2t (s 5 + q)
    have w11090 := Wc (s 5) (s 5 + q) (by ring)
    have w11091 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m5 m6 m7 m8 hlast j3 j4 p3 p4 p5 g3 g4 w11078 hs11080 l11081 w11084 hs11086 l11087 w11090 w11091 A11089; rcases A11089 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11092 := L5 (0) (s 0 + q) (by clear * - hs11080; omega) (by clear * - m5 hs11080; omega)
    have l11093 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs11080; omega) (by clear * - hs11080; omega)
    have A11094 := loc2t (s 5 + q)
    have w11095 := Wc (s 5) (s 5 + q) (by ring)
    have w11096 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 j6 j7 j8 p5 p6 p7 p8 p0 g6 g7 g8 w11079 hs11080 l11093 w11095 w11096 A11094; rcases A11094 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11097 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11098 := loc2t (s 5 + q)
  have w11099 := Wc (s 5) (s 5 + q) (by ring)
  have w11100 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs11101 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g6 g7 g8 w11099 w11100 A11098; rcases A11098 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11098
  rcases hs11101 with hs11101 | hs11101
  ·
    have l11102 := L6 (0) (s 5 + q) (by clear * - hs11101; omega) (by clear * - hs11101; omega)
    have l11103 := L6 (0) (s 5 + q - 1) (by clear * - hs11101; omega) (by clear * - hs11101; omega)
    have A11104 := loc2t (s 2 + q)
    have w11105 := Wc (s 2) (s 2 + q) (by ring)
    have w11106 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11107 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m7 m8 hlast j3 j4 j5 p3 p4 p5 g3 g4 g5 w11099 hs11101 l11102 w11105 A11104; rcases A11104 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11104
    have l11108 := L2 (0) (s 2 + q) (by clear * - hs11107; omega) (by clear * - hs11107; omega)
    have l11109 := L2 (0) (s 2 + q - 1) (by clear * - hs11107; omega) (by clear * - hs11107; omega)
    have A11110 := loc2t (s 0 + q)
    have w11111 := Wc (s 0) (s 0 + q) (by ring)
    have w11112 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs11113 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m4 m7 m8 hlast hs11101 hs11107; omega
    clear A11110
    have l11114 := L2 (0) (s 0 + q) (by clear * - hs11113; omega) (by clear * - hs11113; omega)
    have l11115 := L2 (0) (s 0 + q - 1) (by clear * - hs11113; omega) (by clear * - hs11113; omega)
    have A11116 := loc2t (s 1 + q)
    have w11117 := Wc (s 1) (s 1 + q) (by ring)
    have w11118 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11119 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m4 m7 m8 hlast hs11101 hs11107; omega
    clear A11116
    have l11120 := L2 (0) (s 1 + q) (by clear * - hs11119; omega) (by clear * - hs11119; omega)
    have l11121 := L2 (0) (s 1 + q - 1) (by clear * - hs11119; omega) (by clear * - hs11119; omega)
    have A11122 := loc2t (s 3 + q)
    have w11123 := Wc (s 3) (s 3 + q) (by ring)
    have w11124 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m3 m4 m7 m8 hlast j3 j4 j5 p4 p5 g3 g4 g5 w11099 hs11101 l11102 hs11107 w11124 A11122; rcases A11122 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11125 := L1 (1) (s 5 + q) (by clear * - hs11101; omega) (by clear * - hs11101; omega)
    have l11126 := L1 (1) (s 5 + q - 1) (by clear * - hs11101; omega) (by clear * - hs11101; omega)
    have A11127 := loc2t (s 0 + q)
    have w11128 := Wc (s 0) (s 0 + q) (by ring)
    have w11129 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m5 m6 m7 m8 hlast j0 j2 j3 j4 j5 j6 j7 j8 k2 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g6 g7 g8 w11099 hs11101 l11125 w11128 A11127; rcases A11127 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11130 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11131 := loc2t (s 0 + q)
  have w11132 := Wc (s 0) (s 0 + q) (by ring)
  have w11133 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs11134 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g8 w11132 w11133 A11131; rcases A11131 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11131
  rcases hs11134 with hs11134 | hs11134 | hs11134
  ·
    have l11135 := L2 (0) (s 0 + q) (by clear * - hs11134; omega) (by clear * - m2 hs11134; omega)
    have l11136 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs11134; omega) (by clear * - hs11134; omega)
    have A11137 := loc2u (s 2 - q)
    have w11138 := Wc (s 2 - q) (s 2) (by ring)
    have w11139 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs11140 : s 2 - q = (s 0 + 0 * K) := by clear * - hs11134; omega
    clear A11137
    have l11141 := L0 (0) (s 2 - q) (by clear * - hs11134; omega) (by clear * - m0 hs11134; omega)
    have l11142 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs11134; omega) (by clear * - hs11134; omega)
    have A11143 := loc2u (s 5 - q)
    have w11144 := Wc (s 5 - q) (s 5) (by ring)
    have w11145 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs11146 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 j5 p3 p4 p5 g3 g4 g5 w11132 hs11134 l11135 w11144 w11145 A11143; rcases A11143 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11143
    have l11147 := L1 (0) (s 5 - q) (by clear * - hs11146; omega) (by clear * - hs11146; omega)
    have l11148 := L1 (0) (s 5 - q - 1) (by clear * - hs11146; omega) (by clear * - hs11146; omega)
    have A11149 := loc2t (s 1 + q)
    have w11150 := Wc (s 1) (s 1 + q) (by ring)
    have w11151 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11152 : s 1 + q = (s 4 + 0 * K) := by clear * - m0 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 j5 p1 p3 p4 p5 g3 g4 g5 w11132 l11135 w11144 hs11146 l11147 w11150 w11151 A11149; rcases A11149 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11149
    have l11153 := L4 (0) (s 1 + q) (by clear * - hs11152; omega) (by clear * - hs11146; omega)
    have l11154 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs11152; omega) (by clear * - hs11152; omega)
    have A11155 := loc2t (s 8 + q)
    have w11156 := Wc (s 8) (s 8 + q) (by ring)
    have w11157 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs11158 : s 8 + q = (s 1 + 1 * K) := by clear * - m0 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j3 j4 j5 j6 j7 k2 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g6 g7 w11144 hs11146 l11147 w11151 l11154 w11156 w11157 A11155; rcases A11155 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11155
    have l11159 := L1 (1) (s 8 + q) (by clear * - hs11158; omega) (by clear * - hs11146 hs11158; omega)
    have l11160 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs11158; omega) (by clear * - hs11158; omega)
    have A11161 := loc2t (s 2 + q)
    have w11162 := Wc (s 2) (s 2 + q) (by ring)
    have w11163 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11164 : s 2 + q = (s 7 + 0 * K) := by clear * - m0 m5 m6 m7 j0 j2 j3 j4 j5 j7 k2 p1 p2 p3 p4 p5 p7 p8 p0 g3 g4 g5 g7 hs11134 w11144 hs11146 l11147 w11151 l11154 w11157 hs11158 l11160 w11162 w11163 A11161; rcases A11161 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11161
    have l11165 := L7 (0) (s 2 + q) (by clear * - hs11164; omega) (by clear * - m7 hs11164; omega)
    have l11166 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs11164; omega) (by clear * - hs11164; omega)
    have A11167 := loc2t (s 4 + q)
    have w11168 := Wc (s 4) (s 4 + q) (by ring)
    have w11169 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m3 m5 m6 m7 j3 j4 p3 p4 g3 g4 w11132 hs11134 l11135 hs11146 hs11152 hs11158 hs11164 w11168 A11167; rcases A11167 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11170 := L6 (0) (s 0 + q) (by clear * - hs11134; omega) (by clear * - m6 hs11134; omega)
    have l11171 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs11134; omega) (by clear * - hs11134; omega)
    have A11172 := loc2t (s 6 + q)
    have w11173 := Wc (s 6) (s 6 + q) (by ring)
    have w11174 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p6 p0 g1 g3 g4 g5 w11132 w11133 hs11134 l11170 l11171 w11173 w11174 A11172; rcases A11172 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11175 := L7 (0) (s 0 + q) (by clear * - hs11134; omega) (by clear * - m7 hs11134; omega)
    have l11176 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs11134; omega) (by clear * - hs11134; omega)
    have A11177 := loc2t (s 6 + q)
    have w11178 := Wc (s 6) (s 6 + q) (by ring)
    have w11179 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs11180 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j6 j8 p8 p0 g6 g8 w11133 hs11134 l11176 w11179 A11177; rcases A11177 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11177
    have l11181 := L8 (0) (s 6 + q) (by clear * - hs11180; omega) (by clear * - hs11180; omega)
    have l11182 := L8 (0) (s 6 + q - 1) (by clear * - hs11180; omega) (by clear * - hs11180; omega)
    have A11183 := loc2t (s 2 + q)
    have w11184 := Wc (s 2) (s 2 + q) (by ring)
    have w11185 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11186 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 hs11134 w11179 hs11180 l11182 w11184 A11183; rcases A11183 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11183
    have l11187 := L7 (0) (s 2 + q) (by clear * - hs11186; omega) (by clear * - hs11186; omega)
    have l11188 := L7 (0) (s 2 + q - 1) (by clear * - hs11186; omega) (by clear * - hs11186; omega)
    have A11189 := loc2t (s 1 + q)
    have w11190 := Wc (s 1) (s 1 + q) (by ring)
    have w11191 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11192 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 hs11134 hs11186; omega
    clear A11189
    have l11193 := L7 (0) (s 1 + q) (by clear * - hs11192; omega) (by clear * - hs11192; omega)
    have l11194 := L7 (0) (s 1 + q - 1) (by clear * - hs11192; omega) (by clear * - hs11192; omega)
    have A11195 := loc2t (s 3 + q)
    have w11196 := Wc (s 3) (s 3 + q) (by ring)
    have w11197 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11198 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 j4 j5 p4 p5 p6 g4 g5 hs11134 w11179 hs11180 l11182 hs11192 w11196 A11195; rcases A11195 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11195
    have l11199 := L7 (0) (s 3 + q) (by clear * - hs11198; omega) (by clear * - hs11198; omega)
    have l11200 := L7 (0) (s 3 + q - 1) (by clear * - hs11198; omega) (by clear * - hs11198; omega)
    have A11201 := loc2t (s 4 + q)
    have w11202 := Wc (s 4) (s 4 + q) (by ring)
    have w11203 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs11204 : s 4 + q = (s 8 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 hs11134 w11179 hs11180 l11182 w11184 l11187 hs11192 w11202 w11203 A11201; rcases A11201 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11201
    have l11205 := L8 (0) (s 4 + q) (by clear * - hs11204; omega) (by clear * - m4 m5 hs11180; omega)
    have l11206 := L7 (0) (s 4 + q - 1) (by clear * - m1 m2 m3 hs11192; omega) (by clear * - hs11204; omega)
    have A11207 := loc2t (s 5 + q)
    have w11208 := Wc (s 5) (s 5 + q) (by ring)
    have w11209 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs11210 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m4 m5 hs11180 hs11204; omega
    clear A11207
    have l11211 := L8 (0) (s 5 + q) (by clear * - hs11210; omega) (by clear * - hs11210; omega)
    have l11212 := L8 (0) (s 5 + q - 1) (by clear * - hs11210; omega) (by clear * - hs11210; omega)
    have A11213 := loc2t (s 7 + q)
    have w11214 := Wc (s 7) (s 7 + q) (by ring)
    have w11215 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 hs11134 w11179 hs11180 l11182 w11184 l11187 hs11192 w11214 A11213; rcases A11213 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11216 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11217 := loc2t (s 0 + q)
  have w11218 := Wc (s 0) (s 0 + q) (by ring)
  have w11219 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs11220 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g7 w11218 w11219 A11217; rcases A11217 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11217
  rcases hs11220 with hs11220 | hs11220
  ·
    have l11221 := L2 (0) (s 0 + q) (by clear * - hs11220; omega) (by clear * - m2 hs11220; omega)
    have l11222 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs11220; omega) (by clear * - hs11220; omega)
    have A11223 := loc2u (s 0 - q)
    have w11224 := Wc (s 0 - q) (s 0) (by ring)
    have w11225 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs11226 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j3 j4 j5 j6 j7 j8 k6 k8 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g7 w11218 hs11220 l11221 w11224 w11225 A11223; rcases A11223 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11223
    have l11227 := L6 (-1) (s 0 - q) (by clear * - hs11226; omega) (by clear * - m6 hs11226; omega)
    have l11228 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs11226; omega) (by clear * - hs11226; omega)
    have A11229 := loc2t (s 2 + q)
    have w11230 := Wc (s 2) (s 2 + q) (by ring)
    have w11231 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hA m2 m3 m4 m5 j3 j4 j5 j7 p2 p3 p4 p5 p7 p0 g3 g4 g5 g7 w11219 hs11220 l11222 w11225 hs11226 l11228 w11230 w11231 A11229; rcases A11229 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11232 := L6 (0) (s 0 + q) (by clear * - hs11220; omega) (by clear * - m6 hs11220; omega)
    have l11233 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs11220; omega) (by clear * - hs11220; omega)
    have A11234 := loc2t (s 2 + q)
    have w11235 := Wc (s 2) (s 2 + q) (by ring)
    have w11236 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11237 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j3 j4 j5 j8 p3 p4 p5 p8 p0 g3 g4 g5 g8 w11219 hs11220 l11233 w11235 A11234; rcases A11234 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11234
    have l11238 := L6 (0) (s 2 + q) (by clear * - hs11237; omega) (by clear * - hs11237; omega)
    have l11239 := L6 (0) (s 2 + q - 1) (by clear * - hs11237; omega) (by clear * - hs11237; omega)
    have A11240 := loc2t (s 1 + q)
    have w11241 := Wc (s 1) (s 1 + q) (by ring)
    have w11242 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11243 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 hs11220 hs11237; omega
    clear A11240
    have l11244 := L6 (0) (s 1 + q) (by clear * - hs11243; omega) (by clear * - hs11243; omega)
    have l11245 := L6 (0) (s 1 + q - 1) (by clear * - hs11243; omega) (by clear * - hs11243; omega)
    have A11246 := loc2t (s 3 + q)
    have w11247 := Wc (s 3) (s 3 + q) (by ring)
    have w11248 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11249 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m7 j4 j5 j8 p4 p5 p8 p0 g4 g5 g8 w11219 hs11220 l11233 hs11243 w11247 A11246; rcases A11246 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11246
    have l11250 := L6 (0) (s 3 + q) (by clear * - hs11249; omega) (by clear * - hs11249; omega)
    have l11251 := L6 (0) (s 3 + q - 1) (by clear * - hs11249; omega) (by clear * - hs11249; omega)
    have A11252 := loc2t (s 4 + q)
    have w11253 := Wc (s 4) (s 4 + q) (by ring)
    have w11254 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m7 j3 j4 j5 j8 p2 p3 p4 p5 p8 p0 g3 g4 g5 g8 w11219 hs11220 l11233 w11235 w11236 l11238 l11239 hs11249 w11253 w11254 A11252; rcases A11252 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11255 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11256 := loc2t (s 0 + q)
  have w11257 := Wc (s 0) (s 0 + q) (by ring)
  have w11258 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs11259 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g7 g8 w11257 w11258 A11256; rcases A11256 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11256
  rcases hs11259 with hs11259 | hs11259
  ·
    have l11260 := L2 (0) (s 0 + q) (by clear * - hs11259; omega) (by clear * - m2 hs11259; omega)
    have l11261 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs11259; omega) (by clear * - hs11259; omega)
    have A11262 := loc2t (s 2 + q)
    have w11263 := Wc (s 2) (s 2 + q) (by ring)
    have w11264 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11265 : s 2 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j3 j4 j5 j6 j7 j8 k6 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g7 g8 w11257 w11258 hs11259 l11260 l11261 w11263 w11264 A11262; rcases A11262 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11262
    have l11266 := L6 (0) (s 2 + q) (by clear * - hs11265; omega) (by clear * - m6 hs11265; omega)
    have l11267 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs11265; omega) (by clear * - hs11265; omega)
    have A11268 := loc2t (s 1 + q)
    have w11269 := Wc (s 1) (s 1 + q) (by ring)
    have w11270 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11271 : s 1 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m2 m3 m4 m6 m7 m8 hlast j3 j4 j5 p1 p2 p3 p4 p5 g3 g4 g5 w11257 l11260 w11264 hs11265 l11267 w11269 w11270 A11268; rcases A11268 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11268
    have l11272 := L4 (0) (s 1 + q) (by clear * - hs11271; omega) (by clear * - m4 hs11271; omega)
    have l11273 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs11271; omega) (by clear * - hs11271; omega)
    have A11274 := loc2t (s 6 + q)
    have w11275 := Wc (s 6) (s 6 + q) (by ring)
    have w11276 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m6 m7 m8 hlast j3 j4 j5 p1 p3 p4 p5 p6 g3 g4 g5 hs11259 w11263 hs11265 l11266 w11270 l11273 w11275 w11276 A11274; rcases A11274 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11277 := L6 (0) (s 0 + q) (by clear * - hs11259; omega) (by clear * - m6 hs11259; omega)
    have l11278 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs11259; omega) (by clear * - hs11259; omega)
    have A11279 := loc2t (s 6 + q)
    have w11280 := Wc (s 6) (s 6 + q) (by ring)
    have w11281 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 j7 j8 p6 p7 p8 p0 g7 g8 w11258 hs11259 l11278 w11280 w11281 A11279; rcases A11279 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11282 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11283 := loc2t (s 0 + q)
  have w11284 := Wc (s 0) (s 0 + q) (by ring)
  have w11285 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs11286 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g6 g8 w11284 w11285 A11283; rcases A11283 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11283
  have l11287 := L2 (0) (s 0 + q) (by clear * - hs11286; omega) (by clear * - m2 hs11286; omega)
  have l11288 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs11286; omega) (by clear * - hs11286; omega)
  have A11289 := loc2t (s 2 + q)
  have w11290 := Wc (s 2) (s 2 + q) (by ring)
  have w11291 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs11292 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j3 j4 j5 j6 j7 j8 k7 k8 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g6 g8 w11284 hs11286 l11287 w11290 A11289; rcases A11289 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11289
  have l11293 := L2 (0) (s 2 + q) (by clear * - hs11292; omega) (by clear * - hs11292; omega)
  have l11294 := L2 (0) (s 2 + q - 1) (by clear * - hs11292; omega) (by clear * - hs11292; omega)
  have A11295 := loc2t (s 1 + q)
  have w11296 := Wc (s 1) (s 1 + q) (by ring)
  have w11297 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs11298 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - m0 m1 hs11286 hs11292; omega
  clear A11295
  have l11299 := L2 (0) (s 1 + q) (by clear * - hs11298; omega) (by clear * - hs11298; omega)
  have l11300 := L2 (0) (s 1 + q - 1) (by clear * - hs11298; omega) (by clear * - hs11298; omega)
  have A11301 := loc2t (s 4 + q)
  have w11302 := Wc (s 4) (s 4 + q) (by ring)
  have w11303 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  exfalso; (clear * - hA m1 m3 m4 m5 m6 m7 m8 hlast j1 j3 j4 p1 p2 p3 p4 g1 g3 g4 hs11286 w11291 hs11292 l11294 w11302 A11301; rcases A11301 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11304 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11305 := loc2t (s 0 + q)
  have w11306 := Wc (s 0) (s 0 + q) (by ring)
  have w11307 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs11308 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g6 g8 w11306 w11307 A11305; rcases A11305 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11305
  rcases hs11308 with hs11308 | hs11308
  ·
    have l11309 := L2 (0) (s 0 + q) (by clear * - hs11308; omega) (by clear * - m2 hs11308; omega)
    have l11310 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs11308; omega) (by clear * - hs11308; omega)
    have A11311 := loc2t (s 2 + q)
    have w11312 := Wc (s 2) (s 2 + q) (by ring)
    have w11313 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11314 : s 2 + q = (s 7 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 j8 k7 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g6 g8 w11306 w11307 hs11308 l11309 l11310 w11312 w11313 A11311; rcases A11311 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11311
    have l11315 := L7 (0) (s 2 + q) (by clear * - hs11314; omega) (by clear * - m7 hs11314; omega)
    have l11316 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs11314; omega) (by clear * - hs11314; omega)
    have A11317 := loc2t (s 1 + q)
    have w11318 := Wc (s 1) (s 1 + q) (by ring)
    have w11319 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m7 m8 hlast j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 g3 g4 g5 g6 w11306 hs11308 l11309 w11313 hs11314 l11316 w11318 w11319 A11317; rcases A11317 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l11320 := L7 (0) (s 0 + q) (by clear * - hs11308; omega) (by clear * - m7 hs11308; omega)
    have l11321 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs11308; omega) (by clear * - hs11308; omega)
    have A11322 := loc2t (s 2 + q)
    have w11323 := Wc (s 2) (s 2 + q) (by ring)
    have w11324 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs11325 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j3 j4 j5 j6 p3 p4 p5 p6 p0 g3 g4 g5 g6 w11307 hs11308 l11321 w11323 A11322; rcases A11322 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11322
    have l11326 := L7 (0) (s 2 + q) (by clear * - hs11325; omega) (by clear * - hs11325; omega)
    have l11327 := L7 (0) (s 2 + q - 1) (by clear * - hs11325; omega) (by clear * - hs11325; omega)
    have A11328 := loc2t (s 1 + q)
    have w11329 := Wc (s 1) (s 1 + q) (by ring)
    have w11330 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs11331 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 hs11308 hs11325; omega
    clear A11328
    have l11332 := L7 (0) (s 1 + q) (by clear * - hs11331; omega) (by clear * - hs11331; omega)
    have l11333 := L7 (0) (s 1 + q - 1) (by clear * - hs11331; omega) (by clear * - hs11331; omega)
    have A11334 := loc2t (s 3 + q)
    have w11335 := Wc (s 3) (s 3 + q) (by ring)
    have w11336 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs11337 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j4 j5 j6 p4 p5 p6 p0 g4 g5 g6 w11307 hs11308 l11321 hs11331 w11335 A11334; rcases A11334 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A11334
    have l11338 := L7 (0) (s 3 + q) (by clear * - hs11337; omega) (by clear * - hs11337; omega)
    have l11339 := L7 (0) (s 3 + q - 1) (by clear * - hs11337; omega) (by clear * - hs11337; omega)
    have A11340 := loc2t (s 4 + q)
    have w11341 := Wc (s 4) (s 4 + q) (by ring)
    have w11342 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j3 j4 j5 j6 p3 p4 p5 p6 p0 g3 g4 g5 g6 w11307 hs11308 l11321 w11323 l11326 hs11331 w11341 A11340; rcases A11340 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub11343 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A11344 := loc2t (s 0 + q)
  have w11345 := Wc (s 0) (s 0 + q) (by ring)
  have w11346 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs11347 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 hA m0 m1 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g6 g7 w11345 w11346 A11344; rcases A11344 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A11344
  have l11348 := L2 (0) (s 0 + q) (by clear * - hs11347; omega) (by clear * - m2 hs11347; omega)
  have l11349 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs11347; omega) (by clear * - hs11347; omega)
  have A11350 := loc2t (s 2 + q)
  have w11351 := Wc (s 2) (s 2 + q) (by ring)
  have w11352 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 j0 j3 j4 j5 j6 j7 j8 k8 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g6 g7 w11345 w11346 hs11347 l11348 l11349 w11351 w11352 A11350; rcases A11350 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
