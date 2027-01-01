import Collatz.Community.Ledger.J10CycleWordsLoc3

/-!
# `J = 10` cycle words: generated case analysis, part 18

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-+-+--++, -+-+-+-+-- of the labels `(v 0, …, v 9)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J10CycleWords

set_option maxHeartbeats 4000000

theorem sub3006434 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 2 + 0 * K))
    (hs3006410 : s 2 - q = (s 0 + 0 * K))
    (hs3006417 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)))
    (hs3006424 : s 9 + q = (s 1 + 1 * K))
    (hs3006431 : s 1 - q = (s 9 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006404 := L2 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m2 hs3006403; omega)
  have l3006405 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006408 := Wc (s 2 - q) (s 2) (by ring)
  have w3006409 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3006411 := L0 (0) (s 2 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006412 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006415 := Wc (s 8) (s 8 + q) (by ring)
  have w3006416 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3006418 := L0 (1) (s 8 + q) (by clear * - hs3006417; omega) (by clear * - hs3006417; omega)
  have l3006419 := L0 (1) (s 8 + q - 1) (by clear * - hs3006417; omega) (by clear * - hs3006417; omega)
  have w3006422 := Wc (s 9) (s 9 + q) (by ring)
  have w3006423 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3006425 := L1 (1) (s 9 + q) (by clear * - hs3006424; omega) (by clear * - m1 hs3006424; omega)
  have l3006426 := L0 (1) (s 9 + q - 1) (by clear * - m8 hs3006417; omega) (by clear * - hs3006424; omega)
  have w3006429 := Wc (s 1 - q) (s 1) (by ring)
  have w3006430 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l3006432 := L9 (-1) (s 1 - q) (by clear * - hs3006424; omega) (by clear * - m1 hs3006403; omega)
  have l3006433 := L8 (-1) (s 1 - q - 1) (by clear * - hs3006417; omega) (by clear * - hs3006424; omega)
  have A3006435 := loc2t (s 7 + q)
  have w3006436 := Wc (s 7) (s 7 + q) (by ring)
  have w3006437 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3006438 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) ∨ s 7 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006435 (by clear * - hq1 hq2; omega) (by clear * - m7 hs3006417; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w3006436 hR; omega); (next => clear * - j8 p8 g8 w3006436 hR; omega); (next => clear * - j1 j8 p1 p8 p0 g1 g8 w3006402 l3006405 w3006415 l3006418 w3006436 hR; omega); (next => clear * - j1 j8 p1 p8 p0 g1 g8 w3006402 l3006405 w3006415 l3006418 w3006436 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3006435
  rcases hs3006438 with hs3006438 | hs3006438 | hs3006438
  ·
    have l3006439 := L7 (0) (s 7 + q) (by clear * - hs3006438; omega) (by clear * - hs3006438; omega)
    have l3006440 := L7 (0) (s 7 + q - 1) (by clear * - hs3006438; omega) (by clear * - hs3006438; omega)
    have A3006441 := loc2t (s 1 + q)
    have w3006442 := Wc (s 1) (s 1 + q) (by ring)
    have w3006443 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006441 (by clear * - hA hs3006417 hs3006438; omega) (by clear * - m1 m2 m3 m4 m5 m6 hs3006438; omega); clear * - j1 j8 p1 p8 g1 g8 w3006415 l3006418 w3006442 hR; omega)
  ·
    have l3006444 := L0 (1) (s 7 + q) (by clear * - hs3006438; omega) (by clear * - m7 hs3006417; omega)
    have l3006445 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs3006438; omega) (by clear * - hs3006438; omega)
    have A3006446 := loc2t (s 2 + q)
    have w3006447 := Wc (s 2) (s 2 + q) (by ring)
    have w3006448 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3006449 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006446 (by clear * - hA m2 m3 m4 m5 m6 hs3006403 hs3006438; omega) (by clear * - hq1 hs3006403; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3006415 l3006418 w3006448 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3006415 l3006418 w3006448 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3006401 l3006404 w3006416 l3006419 w3006447 hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3006401 l3006404 w3006416 l3006419 w3006447 hR; omega)
    clear A3006446
    have l3006450 := L8 (0) (s 2 + q) (by clear * - hs3006449; omega) (by clear * - hs3006449; omega)
    have l3006451 := L8 (0) (s 2 + q - 1) (by clear * - hs3006449; omega) (by clear * - hs3006449; omega)
    have A3006452 := loc2t (s 6 + q)
    have w3006453 := Wc (s 6) (s 6 + q) (by ring)
    have w3006454 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3006455 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006452 (by clear * - m2 m3 m4 m5 hs3006449; omega) (by clear * - m6 hs3006438; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j9 p7 p9 g6 g9 w3006437 l3006445 w3006454 hR; omega); (next => clear * - j6 j9 p7 p9 g6 g9 w3006437 l3006445 w3006454 hR; omega); (next => clear * - hR; omega)
    clear A3006452
    have l3006456 := L9 (0) (s 6 + q) (by clear * - hs3006455; omega) (by clear * - hs3006455; omega)
    have l3006457 := L9 (0) (s 6 + q - 1) (by clear * - hs3006455; omega) (by clear * - hs3006455; omega)
    have A3006458 := loc2u (s 0 - q)
    have w3006459 := Wc (s 0 - q) (s 0) (by ring)
    have w3006460 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3006461 : s 0 - q = (s 7 - 1 * K) := by clear * - hs3006438; omega
    clear A3006458
    have l3006462 := L7 (-1) (s 0 - q) (by clear * - hs3006438; omega) (by clear * - hs3006417; omega)
    have l3006463 := L6 (-1) (s 0 - q - 1) (by clear * - hs3006455; omega) (by clear * - hs3006461; omega)
    have A3006464 := loc2u (s 3 - q)
    have w3006465 := Wc (s 3 - q) (s 3) (by ring)
    have w3006466 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006464 (by clear * - m2 hs3006403; omega) (by clear * - hA m3 m4 m5 m6 hs3006403 hs3006424 hs3006438 hs3006449; omega); clear * - j1 j3 p1 p2 p3 g1 g3 w3006447 w3006448 l3006450 l3006451 w3006465 hR; omega)
  ·
    have l3006467 := L0 (1) (s 7 + q) (by clear * - hs3006438; omega) (by clear * - hs3006438; omega)
    have l3006468 := L0 (1) (s 7 + q - 1) (by clear * - hs3006438; omega) (by clear * - hs3006438; omega)
    have A3006469 := loc2u (s 0 - q)
    have w3006470 := Wc (s 0 - q) (s 0) (by ring)
    have w3006471 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3006472 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by have hR := rU_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006469 (by clear * - hq1 hs3006403; omega) (by clear * - hs3006438; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 j9 p9 p0 g8 g9 w3006401 l3006404 w3006416 l3006419 w3006471 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w3006402 l3006405 w3006470 w3006471 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3006470 w3006471 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3006416 l3006419 w3006470 w3006471 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w3006402 l3006405 w3006470 w3006471 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3006470 w3006471 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p7 p9 p0 g8 g9 w3006416 l3006419 w3006437 l3006468 w3006471 hR; omega)
    clear A3006469
    rcases hs3006472 with hs3006472 | hs3006472
    ·
      have l3006473 := L4 (-1) (s 0 - q) (by clear * - hs3006472; omega) (by clear * - m4 hs3006472; omega)
      have l3006474 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3006472; omega) (by clear * - hs3006472; omega)
      have A3006475 := loc2t (s 4 + q)
      have w3006476 := Wc (s 4) (s 4 + q) (by ring)
      have w3006477 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3006478 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3006472; omega
      clear A3006475
      have l3006479 := L0 (1) (s 4 + q) (by clear * - hs3006472; omega) (by clear * - m4 m5 m6 m7 hs3006417; omega)
      have l3006480 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs3006472; omega) (by clear * - hs3006472; omega)
      have A3006481 := loc2t (s 5 + q)
      have w3006482 := Wc (s 5) (s 5 + q) (by ring)
      have w3006483 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006481 (by clear * - m4 hs3006472; omega) (by clear * - m5 m6 m7 hs3006417; omega); clear * - j6 j7 p6 p7 p8 g6 g7 w3006416 l3006419 w3006482 hR; omega)
    ·
      have l3006484 := L6 (-1) (s 0 - q) (by clear * - hs3006472; omega) (by clear * - hs3006438; omega)
      have l3006485 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006472; omega) (by clear * - hs3006472; omega)
      have A3006486 := loc2t (s 6 + q)
      have w3006487 := Wc (s 6) (s 6 + q) (by ring)
      have w3006488 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3006489 : s 6 + q = (s 0 + 1 * K) := by clear * - hs3006472; omega
      clear A3006486
      have l3006490 := L0 (1) (s 6 + q) (by clear * - hs3006489; omega) (by clear * - m6 m7 hs3006417; omega)
      have l3006491 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006472; omega) (by clear * - hs3006472; omega)
      have A3006492 := loc2u (s 6 - q)
      have w3006493 := Wc (s 6 - q) (s 6) (by ring)
      have w3006494 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      have hs3006495 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006492 (by clear * - m2 m3 m4 m5 hs3006403; omega) (by clear * - hA m1 hs3006403 hs3006417 hs3006472; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w3006471 l3006485 w3006494 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w3006471 l3006485 w3006494 hR; omega); (next => clear * - hR; omega)
      clear A3006492
      have l3006496 := L1 (0) (s 6 - q) (by clear * - hs3006495; omega) (by clear * - hs3006495; omega)
      have l3006497 := L1 (0) (s 6 - q - 1) (by clear * - hs3006495; omega) (by clear * - hs3006495; omega)
      have A3006498 := loc2t (s 2 + q)
      have w3006499 := Wc (s 2) (s 2 + q) (by ring)
      have w3006500 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_19_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006498 (by clear * - hA hs3006403 hs3006424 hs3006472 hs3006495; omega) (by clear * - m2 m3 m4 m5 hs3006472; omega); rcases hR with hR | hR; (next => clear * - j1 j9 p1 p2 p9 g1 g9 w3006401 l3006404 w3006499 w3006500 hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3006401 l3006404 w3006416 l3006419 w3006499 hR; omega))

theorem sub3006427 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 2 + 0 * K))
    (hs3006410 : s 2 - q = (s 0 + 0 * K))
    (hs3006417 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)))
    (hs3006424 : s 9 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006404 := L2 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m2 hs3006403; omega)
  have l3006405 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006408 := Wc (s 2 - q) (s 2) (by ring)
  have w3006409 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3006411 := L0 (0) (s 2 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006412 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006415 := Wc (s 8) (s 8 + q) (by ring)
  have w3006416 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3006418 := L0 (1) (s 8 + q) (by clear * - hs3006417; omega) (by clear * - hs3006417; omega)
  have l3006419 := L0 (1) (s 8 + q - 1) (by clear * - hs3006417; omega) (by clear * - hs3006417; omega)
  have w3006422 := Wc (s 9) (s 9 + q) (by ring)
  have w3006423 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3006425 := L1 (1) (s 9 + q) (by clear * - hs3006424; omega) (by clear * - m1 hs3006424; omega)
  have l3006426 := L0 (1) (s 9 + q - 1) (by clear * - m8 hs3006417; omega) (by clear * - hs3006424; omega)
  have A3006428 := loc2u (s 1 - q)
  have w3006429 := Wc (s 1 - q) (s 1) (by ring)
  have w3006430 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs3006431 : s 1 - q = (s 9 - 1 * K) := by clear * - hs3006424; omega
  clear A3006428
  have l3006432 := L9 (-1) (s 1 - q) (by clear * - hs3006424; omega) (by clear * - m1 hs3006403; omega)
  have l3006433 := L8 (-1) (s 1 - q - 1) (by clear * - hs3006417; omega) (by clear * - hs3006424; omega)
  exact sub3006434 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006410 hs3006417 hs3006424 hs3006431

theorem sub3006510 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 2 + 0 * K))
    (hs3006410 : s 2 - q = (s 0 + 0 * K))
    (hs3006417 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)))
    (hs3006424 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    (hs3006507 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006404 := L2 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m2 hs3006403; omega)
  have l3006405 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006408 := Wc (s 2 - q) (s 2) (by ring)
  have w3006409 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3006411 := L0 (0) (s 2 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006412 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006415 := Wc (s 8) (s 8 + q) (by ring)
  have w3006416 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3006418 := L0 (1) (s 8 + q) (by clear * - hs3006417; omega) (by clear * - hs3006417; omega)
  have l3006419 := L0 (1) (s 8 + q - 1) (by clear * - hs3006417; omega) (by clear * - hs3006417; omega)
  have w3006422 := Wc (s 9) (s 9 + q) (by ring)
  have w3006423 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3006501 := L1 (1) (s 9 + q) (by clear * - hs3006424; omega) (by clear * - hs3006424; omega)
  have l3006502 := L1 (1) (s 9 + q - 1) (by clear * - hs3006424; omega) (by clear * - hs3006424; omega)
  have w3006505 := Wc (s 1 - q) (s 1) (by ring)
  have w3006506 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l3006508 := L8 (-1) (s 1 - q) (by clear * - hs3006417; omega) (by clear * - hs3006424; omega)
  have l3006509 := L8 (-1) (s 1 - q - 1) (by clear * - hs3006417; omega) (by clear * - hs3006424; omega)
  have A3006511 := loc2t (s 7 + q)
  have w3006512 := Wc (s 7) (s 7 + q) (by ring)
  have w3006513 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3006514 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) ∨ s 7 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006511 (by clear * - hq1 hq2; omega) (by clear * - m7 hs3006417; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w3006512 hR; omega); (next => clear * - j8 p8 g8 w3006512 hR; omega); (next => clear * - j1 j8 p1 p8 p0 g1 g8 w3006402 l3006405 w3006415 l3006418 w3006512 hR; omega); (next => clear * - j1 j8 p1 p8 p0 g1 g8 w3006402 l3006405 w3006415 l3006418 w3006512 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3006511
  rcases hs3006514 with hs3006514 | hs3006514 | hs3006514
  ·
    have l3006515 := L7 (0) (s 7 + q) (by clear * - hs3006514; omega) (by clear * - hs3006514; omega)
    have l3006516 := L7 (0) (s 7 + q - 1) (by clear * - hs3006514; omega) (by clear * - hs3006514; omega)
    have A3006517 := loc2t (s 1 + q)
    have w3006518 := Wc (s 1) (s 1 + q) (by ring)
    have w3006519 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006517 (by clear * - hA hs3006417 hs3006514; omega) (by clear * - m2 m3 m4 m5 m6 hs3006424 hs3006514; omega); clear * - j1 j8 p1 p8 g1 g8 w3006415 l3006418 w3006518 hR; omega)
  ·
    have l3006520 := L0 (1) (s 7 + q) (by clear * - hs3006514; omega) (by clear * - m7 hs3006417; omega)
    have l3006521 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs3006514; omega) (by clear * - hs3006514; omega)
    have A3006522 := loc2t (s 2 + q)
    have w3006523 := Wc (s 2) (s 2 + q) (by ring)
    have w3006524 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3006525 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006522 (by clear * - hA hs3006403 hs3006417 hs3006424 hs3006514; omega) (by clear * - hq1 hs3006403; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3006415 l3006418 w3006524 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3006415 l3006418 w3006524 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3006401 l3006404 w3006416 l3006419 w3006523 hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3006401 l3006404 w3006416 l3006419 w3006523 hR; omega)
    clear A3006522
    have l3006526 := L8 (0) (s 2 + q) (by clear * - hs3006525; omega) (by clear * - hs3006525; omega)
    have l3006527 := L8 (0) (s 2 + q - 1) (by clear * - hs3006525; omega) (by clear * - hs3006525; omega)
    have A3006528 := loc2t (s 6 + q)
    have w3006529 := Wc (s 6) (s 6 + q) (by ring)
    have w3006530 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3006531 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006528 (by clear * - m2 m3 m4 m5 hs3006525; omega) (by clear * - m6 hs3006514; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j9 p7 p9 g6 g9 w3006513 l3006521 w3006530 hR; omega); (next => clear * - j6 j9 p7 p9 g6 g9 w3006513 l3006521 w3006530 hR; omega); (next => clear * - hR; omega)
    clear A3006528
    have l3006532 := L9 (0) (s 6 + q) (by clear * - hs3006531; omega) (by clear * - hs3006531; omega)
    have l3006533 := L9 (0) (s 6 + q - 1) (by clear * - hs3006531; omega) (by clear * - hs3006531; omega)
    have A3006534 := loc2u (s 0 - q)
    have w3006535 := Wc (s 0 - q) (s 0) (by ring)
    have w3006536 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3006537 : s 0 - q = (s 7 - 1 * K) := by clear * - hs3006514; omega
    clear A3006534
    have l3006538 := L7 (-1) (s 0 - q) (by clear * - hs3006514; omega) (by clear * - hs3006417; omega)
    have l3006539 := L6 (-1) (s 0 - q - 1) (by clear * - hs3006531; omega) (by clear * - hs3006514; omega)
    have A3006540 := loc2u (s 4 - q)
    have w3006541 := Wc (s 4 - q) (s 4) (by ring)
    have w3006542 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs3006543 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006540 (by clear * - m2 m3 hs3006403; omega) (by clear * - m4 m5 m6 m7 hs3006525; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 p3 p4 p9 g1 g3 w3006423 l3006502 w3006523 l3006526 w3006542 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p9 g1 g3 w3006423 l3006502 w3006523 l3006526 w3006542 hR; omega); (next => clear * - hR; omega)
    clear A3006540
    have l3006544 := L1 (0) (s 4 - q) (by clear * - hs3006543; omega) (by clear * - hs3006543; omega)
    have l3006545 := L1 (0) (s 4 - q - 1) (by clear * - hs3006543; omega) (by clear * - hs3006543; omega)
    have A3006546 := loc2t (s 4 + q)
    have w3006547 := Wc (s 4) (s 4 + q) (by ring)
    have w3006548 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3006549 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006546 (by clear * - hA m4 m5 m6 m7 hs3006417 hs3006543; omega) (by clear * - m4 m5 m6 hs3006514; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j9 g4 g9 w3006423 l3006502 w3006542 l3006545 w3006547 hR; omega); (next => clear * - j4 j9 g4 g9 w3006423 l3006502 w3006542 l3006545 w3006547 hR; omega)
    clear A3006546
    have l3006550 := L8 (0) (s 4 + q) (by clear * - hs3006549; omega) (by clear * - hs3006549; omega)
    have l3006551 := L8 (0) (s 4 + q - 1) (by clear * - hs3006549; omega) (by clear * - hs3006549; omega)
    have A3006552 := loc2t (s 3 + q)
    have w3006553 := Wc (s 3) (s 3 + q) (by ring)
    have w3006554 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3006555 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - hA m2 m3 hs3006417 hs3006424 hs3006543 hs3006549; omega
    clear A3006552
    have l3006556 := L8 (0) (s 3 + q) (by clear * - hs3006555; omega) (by clear * - hs3006555; omega)
    have l3006557 := L8 (0) (s 3 + q - 1) (by clear * - hs3006555; omega) (by clear * - hs3006555; omega)
    have A3006558 := loc2t (s 5 + q)
    have w3006559 := Wc (s 5) (s 5 + q) (by ring)
    have w3006560 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3006561 : s 5 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006558 (by clear * - hA m4 m5 m6 m7 hs3006417 hs3006543; omega) (by clear * - m5 hs3006531; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j9 p6 p7 p9 g6 g9 w3006513 l3006521 w3006559 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j9 p5 g4 g9 w3006423 l3006502 w3006542 l3006545 w3006560 hR; omega)
    clear A3006558
    have l3006562 := L9 (0) (s 5 + q) (by clear * - hs3006561; omega) (by clear * - m5 hs3006531; omega)
    have l3006563 := L8 (0) (s 5 + q - 1) (by clear * - hA m4 m5 m6 m7 hs3006417 hs3006543; omega) (by clear * - hs3006561; omega)
    have A3006564 := loc2u (s 5 - q)
    have w3006565 := Wc (s 5 - q) (s 5) (by ring)
    have w3006566 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006564 (by clear * - m4 hs3006543; omega) (by clear * - hA m5 m6 m7 hs3006417 hs3006424 hs3006543 hs3006549; omega); clear * - j6 j9 p6 p7 g6 g9 w3006423 l3006502 w3006513 l3006521 w3006565 hR; omega)
  ·
    have l3006567 := L0 (1) (s 7 + q) (by clear * - hs3006514; omega) (by clear * - hs3006514; omega)
    have l3006568 := L0 (1) (s 7 + q - 1) (by clear * - hs3006514; omega) (by clear * - hs3006514; omega)
    have A3006569 := loc2u (s 0 - q)
    have w3006570 := Wc (s 0 - q) (s 0) (by ring)
    have w3006571 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3006572 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by have hR := rU_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006569 (by clear * - hq1 hs3006403; omega) (by clear * - hs3006514; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j9 p1 p0 g1 g9 w3006401 l3006404 w3006423 l3006502 w3006571 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w3006402 l3006405 w3006570 w3006571 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3006570 w3006571 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p0 g1 g9 w3006423 l3006502 w3006570 w3006571 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w3006402 l3006405 w3006570 w3006571 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3006570 w3006571 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p7 p0 g1 g9 w3006423 l3006502 w3006513 l3006568 w3006571 hR; omega)
    clear A3006569
    rcases hs3006572 with hs3006572 | hs3006572
    ·
      have l3006573 := L4 (-1) (s 0 - q) (by clear * - hs3006572; omega) (by clear * - m4 hs3006572; omega)
      have l3006574 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3006572; omega) (by clear * - hs3006572; omega)
      have A3006575 := loc2t (s 4 + q)
      have w3006576 := Wc (s 4) (s 4 + q) (by ring)
      have w3006577 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3006578 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3006572; omega
      clear A3006575
      have l3006579 := L0 (1) (s 4 + q) (by clear * - hs3006572; omega) (by clear * - m4 m5 m6 m7 hs3006417; omega)
      have l3006580 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs3006572; omega) (by clear * - hs3006578; omega)
      have A3006581 := loc2t (s 5 + q)
      have w3006582 := Wc (s 5) (s 5 + q) (by ring)
      have w3006583 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006581 (by clear * - m4 hs3006578; omega) (by clear * - m5 m6 m7 hs3006417; omega); clear * - j6 j7 p6 p7 p8 g6 g7 w3006416 l3006419 w3006582 hR; omega)
    ·
      have l3006584 := L6 (-1) (s 0 - q) (by clear * - hs3006572; omega) (by clear * - hs3006514; omega)
      have l3006585 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006572; omega) (by clear * - hs3006572; omega)
      have A3006586 := loc2t (s 6 + q)
      have w3006587 := Wc (s 6) (s 6 + q) (by ring)
      have w3006588 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3006589 : s 6 + q = (s 0 + 1 * K) := by clear * - hs3006572; omega
      clear A3006586
      have l3006590 := L0 (1) (s 6 + q) (by clear * - hs3006572; omega) (by clear * - m6 m7 hs3006417; omega)
      have l3006591 := L9 (0) (s 6 + q - 1) (by clear * - hs3006403 hs3006424 hs3006572; omega) (by clear * - hs3006572; omega)
      have A3006592 := loc2u (s 6 - q)
      have w3006593 := Wc (s 6 - q) (s 6) (by ring)
      have w3006594 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      have hs3006595 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006592 (by clear * - hq1 hs3006572; omega) (by clear * - hA hs3006403 hs3006417 hs3006424 hs3006572; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w3006571 l3006585 w3006594 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w3006571 l3006585 w3006594 hR; omega); (next => clear * - hR; omega)
      clear A3006592
      have l3006596 := L1 (0) (s 6 - q) (by clear * - hs3006595; omega) (by clear * - hs3006595; omega)
      have l3006597 := L1 (0) (s 6 - q - 1) (by clear * - hs3006595; omega) (by clear * - hs3006595; omega)
      have A3006598 := loc2t (s 2 + q)
      have w3006599 := Wc (s 2) (s 2 + q) (by ring)
      have w3006600 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3006601 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006598 (by clear * - hA hs3006403 hs3006417 hs3006572 hs3006595; omega) (by clear * - m2 m3 m4 m5 hs3006572; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j9 p1 g1 g9 w3006401 l3006404 w3006423 l3006502 w3006599 hR; omega); (next => clear * - j1 j9 p1 g1 g9 w3006401 l3006404 w3006423 l3006502 w3006599 hR; omega)
      clear A3006598
      have l3006602 := L8 (0) (s 2 + q) (by clear * - hs3006601; omega) (by clear * - hs3006601; omega)
      have l3006603 := L8 (0) (s 2 + q - 1) (by clear * - hs3006601; omega) (by clear * - hs3006601; omega)
      have A3006604 := loc2t (s 3 + q)
      have w3006605 := Wc (s 3) (s 3 + q) (by ring)
      have w3006606 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3006607 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) ∨ s 3 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006604 (by clear * - m2 hs3006601; omega) (by clear * - m3 m4 m5 hs3006572; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p3 g1 g9 w3006401 l3006404 w3006423 l3006502 w3006606 hR; omega)
      clear A3006604
      rcases hs3006607 with hs3006607 | hs3006607
      ·
        have l3006608 := L8 (0) (s 3 + q) (by clear * - hs3006607; omega) (by clear * - hs3006607; omega)
        have l3006609 := L8 (0) (s 3 + q - 1) (by clear * - hs3006607; omega) (by clear * - hs3006607; omega)
        rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - j0 k4 p9 g4 w3006402 l3006405 w3006415 l3006418 w3006423 l3006502; omega) with h3006610 | h3006610
        ·
          have e0 : v 0 = -2 := by clear * - j0 k4 p9 w3006402 l3006405 w3006415 l3006418 w3006423 l3006502 h3006610; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p9 g1 w3006415 l3006418 w3006423 l3006502; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w3006423 l3006502 w3006599 l3006602; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w3006599 l3006602 w3006605 l3006608; omega
          have e4 : v 4 = -2 := by clear * - h3006610; omega
          have e5 : v 5 = 2 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 p9 g3 w3006415 l3006418 w3006423 l3006502 w3006571 l3006585 w3006594 l3006597 w3006599 l3006602 w3006605 l3006608 h3006610; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w3006593 w3006594 l3006596 l3006597; omega
          have e7 : v 7 = -1 := by clear * - j7 p8 g7 w3006416 l3006419 w3006513 l3006568; omega
          have e8 : v 8 = 1 := by clear * - j8 g8 w3006415 w3006416 l3006418 l3006419; omega
          have e9 : v 9 = 1 := by clear * - j9 p0 g9 w3006402 l3006405 w3006423 l3006502; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T4
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p9 p0 g1 g9 w3006402 l3006405 w3006415 l3006418 w3006423 l3006502; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p9 g1 w3006415 l3006418 w3006423 l3006502; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w3006423 l3006502 w3006599 l3006602; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w3006599 l3006602 w3006605 l3006608; omega
          have e4 : v 4 = -1 := by clear * - h3006610; omega
          have e5 : v 5 = 1 := by clear * - j3 j4 j5 p3 p4 p5 p6 p9 g3 g5 w3006423 l3006502 w3006594 l3006597 w3006599 l3006602 h3006610; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w3006593 w3006594 l3006596 l3006597; omega
          have e7 : v 7 = -1 := by clear * - j7 p8 g7 w3006416 l3006419 w3006513 l3006568; omega
          have e8 : v 8 = 1 := by clear * - j8 g8 w3006415 w3006416 l3006418 l3006419; omega
          have e9 : v 9 = 1 := by clear * - j9 p0 g9 w3006402 l3006405 w3006423 l3006502; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3006611 := L9 (0) (s 3 + q) (by clear * - hs3006607; omega) (by clear * - m3 m4 m5 hs3006572; omega)
        have l3006612 := L8 (0) (s 3 + q - 1) (by clear * - m2 hs3006601; omega) (by clear * - hs3006607; omega)
        have A3006613 := loc2t (s 4 + q)
        have w3006614 := Wc (s 4) (s 4 + q) (by ring)
        have w3006615 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
        exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006613 (by clear * - m3 hs3006607; omega) (by clear * - m4 m5 hs3006572; omega); clear * - j5 j9 p5 p6 g5 g9 w3006423 l3006502 w3006594 l3006597 w3006614 hR; omega)

theorem sub3006503 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 2 + 0 * K))
    (hs3006410 : s 2 - q = (s 0 + 0 * K))
    (hs3006417 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)))
    (hs3006424 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006404 := L2 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m2 hs3006403; omega)
  have l3006405 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006408 := Wc (s 2 - q) (s 2) (by ring)
  have w3006409 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3006411 := L0 (0) (s 2 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006412 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006415 := Wc (s 8) (s 8 + q) (by ring)
  have w3006416 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3006418 := L0 (1) (s 8 + q) (by clear * - hs3006417; omega) (by clear * - hs3006417; omega)
  have l3006419 := L0 (1) (s 8 + q - 1) (by clear * - hs3006417; omega) (by clear * - hs3006417; omega)
  have w3006422 := Wc (s 9) (s 9 + q) (by ring)
  have w3006423 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3006501 := L1 (1) (s 9 + q) (by clear * - hs3006424; omega) (by clear * - hs3006424; omega)
  have l3006502 := L1 (1) (s 9 + q - 1) (by clear * - hs3006424; omega) (by clear * - hs3006424; omega)
  have A3006504 := loc2u (s 1 - q)
  have w3006505 := Wc (s 1 - q) (s 1) (by ring)
  have w3006506 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs3006507 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)) := by clear * - hs3006417 hs3006424; omega
  clear A3006504
  have l3006508 := L8 (-1) (s 1 - q) (by clear * - hs3006417; omega) (by clear * - hs3006424; omega)
  have l3006509 := L8 (-1) (s 1 - q - 1) (by clear * - hs3006417; omega) (by clear * - hs3006424; omega)
  exact sub3006510 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006410 hs3006417 hs3006424 hs3006507

theorem sub3006420 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 2 + 0 * K))
    (hs3006410 : s 2 - q = (s 0 + 0 * K))
    (hs3006417 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006404 := L2 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m2 hs3006403; omega)
  have l3006405 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006408 := Wc (s 2 - q) (s 2) (by ring)
  have w3006409 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3006411 := L0 (0) (s 2 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006412 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006415 := Wc (s 8) (s 8 + q) (by ring)
  have w3006416 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3006418 := L0 (1) (s 8 + q) (by clear * - hs3006417; omega) (by clear * - hs3006417; omega)
  have l3006419 := L0 (1) (s 8 + q - 1) (by clear * - hs3006417; omega) (by clear * - hs3006417; omega)
  have A3006421 := loc2t (s 9 + q)
  have w3006422 := Wc (s 9) (s 9 + q) (by ring)
  have w3006423 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs3006424 : s 9 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006421 (by clear * - m8 hs3006417; omega) (by clear * - m9 hlast hs3006403; omega); rcases hR with hR | hR | hR; (next => clear * - j8 j9 p9 g8 g9 w3006416 l3006419 w3006422 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3006421
  rcases hs3006424 with hs3006424 | hs3006424
  ·
    have l3006425 := L1 (1) (s 9 + q) (by clear * - hs3006424; omega) (by clear * - m1 hs3006424; omega)
    have l3006426 := L0 (1) (s 9 + q - 1) (by clear * - m8 hs3006417; omega) (by clear * - hs3006424; omega)
    exact sub3006427 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006410 hs3006417 hs3006424
  ·
    have l3006501 := L1 (1) (s 9 + q) (by clear * - hs3006424; omega) (by clear * - hs3006424; omega)
    have l3006502 := L1 (1) (s 9 + q - 1) (by clear * - hs3006424; omega) (by clear * - hs3006424; omega)
    exact sub3006503 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006410 hs3006417 hs3006424

theorem sub3006632 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 2 + 0 * K))
    (hs3006410 : s 2 - q = (s 0 + 0 * K))
    (hs3006417 : s 8 + q = (s 1 + 1 * K))
    (hs3006622 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    (hs3006629 : s 1 - q = (s 8 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006404 := L2 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m2 hs3006403; omega)
  have l3006405 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006408 := Wc (s 2 - q) (s 2) (by ring)
  have w3006409 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3006411 := L0 (0) (s 2 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006412 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006415 := Wc (s 8) (s 8 + q) (by ring)
  have w3006416 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3006616 := L1 (1) (s 8 + q) (by clear * - hs3006417; omega) (by clear * - m8 m9 hlast hs3006403; omega)
  have l3006617 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs3006417; omega) (by clear * - hs3006417; omega)
  have w3006620 := Wc (s 9) (s 9 + q) (by ring)
  have w3006621 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3006623 := L1 (1) (s 9 + q) (by clear * - hs3006622; omega) (by clear * - hs3006622; omega)
  have l3006624 := L1 (1) (s 9 + q - 1) (by clear * - hs3006622; omega) (by clear * - hs3006622; omega)
  have w3006627 := Wc (s 1 - q) (s 1) (by ring)
  have w3006628 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l3006630 := L8 (-1) (s 1 - q) (by clear * - hs3006629; omega) (by clear * - hs3006622; omega)
  have l3006631 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs3006417; omega) (by clear * - hs3006417; omega)
  have A3006633 := loc2t (s 7 + q)
  have w3006634 := Wc (s 7) (s 7 + q) (by ring)
  have w3006635 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3006636 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) ∨ s 7 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006633 (by clear * - hq1 hq2; omega) (by clear * - m7 hs3006417; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w3006634 hR; omega); (next => clear * - j8 p8 g8 w3006634 hR; omega); (next => clear * - j1 j9 p1 p8 p9 g1 g9 w3006415 w3006416 l3006616 l3006617 w3006634 hR; omega); (next => clear * - j1 j9 p1 p8 p9 g1 g9 w3006415 w3006416 l3006616 l3006617 w3006634 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3006633
  rcases hs3006636 with hs3006636 | hs3006636 | hs3006636
  ·
    have l3006637 := L7 (0) (s 7 + q) (by clear * - hs3006636; omega) (by clear * - hs3006636; omega)
    have l3006638 := L7 (0) (s 7 + q - 1) (by clear * - hs3006636; omega) (by clear * - hs3006636; omega)
    have A3006639 := loc2t (s 1 + q)
    have w3006640 := Wc (s 1) (s 1 + q) (by ring)
    have w3006641 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006639 (by clear * - hA hs3006417 hs3006636; omega) (by clear * - m2 m3 m4 m5 m6 hs3006622 hs3006636; omega); clear * - j8 j9 p8 p9 p0 g8 g9 w3006402 l3006405 w3006640 hR; omega)
  ·
    have l3006642 := L0 (1) (s 7 + q) (by clear * - hs3006636; omega) (by clear * - m7 hs3006629; omega)
    have l3006643 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs3006636; omega) (by clear * - hs3006636; omega)
    have A3006644 := loc2t (s 2 + q)
    have w3006645 := Wc (s 2) (s 2 + q) (by ring)
    have w3006646 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3006647 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006644 (by clear * - hA m2 m3 m4 m5 m6 hs3006403 hs3006636; omega) (by clear * - hq1 hs3006403; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p2 p8 p9 p0 g8 g9 w3006402 l3006405 w3006646 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3006401 l3006404 w3006645 w3006646 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p9 g1 g9 w3006401 l3006404 w3006415 l3006616 w3006645 hR; omega); (next => clear * - j1 j9 p1 p9 g1 g9 w3006401 l3006404 w3006415 l3006616 w3006645 hR; omega)
    clear A3006644
    have l3006648 := L8 (0) (s 2 + q) (by clear * - hs3006647; omega) (by clear * - hs3006647; omega)
    have l3006649 := L8 (0) (s 2 + q - 1) (by clear * - hs3006647; omega) (by clear * - hs3006647; omega)
    have A3006650 := loc2t (s 6 + q)
    have w3006651 := Wc (s 6) (s 6 + q) (by ring)
    have w3006652 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3006653 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006650 (by clear * - m2 m3 m4 m5 hs3006647; omega) (by clear * - m6 hs3006636; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j9 p7 p9 g6 g9 w3006635 l3006643 w3006652 hR; omega); (next => clear * - j6 j9 p7 p9 g6 g9 w3006635 l3006643 w3006652 hR; omega); (next => clear * - hR; omega)
    clear A3006650
    have l3006654 := L9 (0) (s 6 + q) (by clear * - hs3006653; omega) (by clear * - hs3006653; omega)
    have l3006655 := L9 (0) (s 6 + q - 1) (by clear * - hs3006653; omega) (by clear * - hs3006653; omega)
    have A3006656 := loc2u (s 0 - q)
    have w3006657 := Wc (s 0 - q) (s 0) (by ring)
    have w3006658 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3006659 : s 0 - q = (s 7 - 1 * K) := by clear * - hs3006636; omega
    clear A3006656
    have l3006660 := L7 (-1) (s 0 - q) (by clear * - hs3006636; omega) (by clear * - m0 hs3006417; omega)
    have l3006661 := L6 (-1) (s 0 - q - 1) (by clear * - hs3006653; omega) (by clear * - hs3006636; omega)
    have A3006662 := loc2u (s 4 - q)
    have w3006663 := Wc (s 4 - q) (s 4) (by ring)
    have w3006664 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs3006665 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006662 (by clear * - m2 m3 hs3006403; omega) (by clear * - m4 m5 m6 m7 hs3006647; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 p3 p4 g1 g3 w3006415 l3006616 w3006645 l3006648 w3006664 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w3006415 l3006616 w3006645 l3006648 w3006664 hR; omega); (next => clear * - hR; omega)
    clear A3006662
    have l3006666 := L1 (0) (s 4 - q) (by clear * - hs3006665; omega) (by clear * - hs3006665; omega)
    have l3006667 := L1 (0) (s 4 - q - 1) (by clear * - hs3006665; omega) (by clear * - hs3006665; omega)
    have A3006668 := loc2t (s 4 + q)
    have w3006669 := Wc (s 4) (s 4 + q) (by ring)
    have w3006670 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3006671 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006668 (by clear * - hA m4 m5 m6 m7 hs3006417 hs3006665; omega) (by clear * - m4 m5 hs3006653; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j9 p9 g4 g9 w3006415 l3006616 w3006664 l3006667 w3006669 hR; omega); (next => clear * - j4 j9 p9 g4 g9 w3006415 l3006616 w3006664 l3006667 w3006669 hR; omega)
    clear A3006668
    have l3006672 := L8 (0) (s 4 + q) (by clear * - hs3006671; omega) (by clear * - hs3006671; omega)
    have l3006673 := L8 (0) (s 4 + q - 1) (by clear * - hs3006671; omega) (by clear * - hs3006671; omega)
    have A3006674 := loc2t (s 3 + q)
    have w3006675 := Wc (s 3) (s 3 + q) (by ring)
    have w3006676 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3006677 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - hA m2 m3 hs3006417 hs3006622 hs3006665 hs3006671; omega
    clear A3006674
    have l3006678 := L8 (0) (s 3 + q) (by clear * - hs3006677; omega) (by clear * - hs3006677; omega)
    have l3006679 := L8 (0) (s 3 + q - 1) (by clear * - hs3006677; omega) (by clear * - hs3006677; omega)
    have A3006680 := loc2t (s 5 + q)
    have w3006681 := Wc (s 5) (s 5 + q) (by ring)
    have w3006682 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3006683 : s 5 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006680 (by clear * - hA m4 m5 m6 m7 hs3006417 hs3006665; omega) (by clear * - m5 hs3006653; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j9 p6 p7 p9 g6 g9 w3006635 l3006643 w3006681 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j9 p5 p9 g4 g9 w3006415 l3006616 w3006664 l3006667 w3006682 hR; omega)
    clear A3006680
    have l3006684 := L9 (0) (s 5 + q) (by clear * - hs3006683; omega) (by clear * - m5 m6 hs3006636; omega)
    have l3006685 := L8 (0) (s 5 + q - 1) (by clear * - hA m4 m5 m6 m7 hs3006629 hs3006665; omega) (by clear * - hs3006683; omega)
    have A3006686 := loc2u (s 5 - q)
    have w3006687 := Wc (s 5 - q) (s 5) (by ring)
    have w3006688 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006686 (by clear * - m4 hs3006665; omega) (by clear * - m5 m6 m7 hs3006647; omega); clear * - j6 j9 p6 p7 p9 g6 g9 w3006415 l3006616 w3006635 l3006643 w3006687 hR; omega)
  ·
    have l3006689 := L0 (1) (s 7 + q) (by clear * - hs3006636; omega) (by clear * - hs3006636; omega)
    have l3006690 := L0 (1) (s 7 + q - 1) (by clear * - hs3006636; omega) (by clear * - hs3006636; omega)
    have A3006691 := loc2u (s 0 - q)
    have w3006692 := Wc (s 0 - q) (s 0) (by ring)
    have w3006693 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3006694 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by have hR := rU_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006691 (by clear * - hq1 hs3006403; omega) (by clear * - hs3006636; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j9 p1 p9 p0 g1 g9 w3006401 l3006404 w3006415 l3006616 w3006693 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w3006402 l3006405 w3006692 w3006693 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3006692 w3006693 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p9 p0 g1 g9 w3006415 l3006616 w3006692 w3006693 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3006692 w3006693 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3006692 w3006693 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p7 p9 p0 g1 g9 w3006415 l3006616 w3006635 l3006690 w3006693 hR; omega)
    clear A3006691
    rcases hs3006694 with hs3006694 | hs3006694
    ·
      have l3006695 := L4 (-1) (s 0 - q) (by clear * - hs3006694; omega) (by clear * - m4 hs3006694; omega)
      have l3006696 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3006694; omega) (by clear * - hs3006694; omega)
      have A3006697 := loc2t (s 4 + q)
      have w3006698 := Wc (s 4) (s 4 + q) (by ring)
      have w3006699 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3006700 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3006694; omega
      clear A3006697
      have l3006701 := L0 (1) (s 4 + q) (by clear * - hs3006694; omega) (by clear * - m4 m5 m6 m7 hs3006417; omega)
      have l3006702 := L9 (0) (s 4 + q - 1) (by clear * - hs3006403 hs3006622 hs3006694; omega) (by clear * - hs3006694; omega)
      have A3006703 := loc2t (s 5 + q)
      have w3006704 := Wc (s 5) (s 5 + q) (by ring)
      have w3006705 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006703 (by clear * - m4 hs3006700; omega) (by clear * - m5 m6 m7 hs3006417; omega); clear * - j6 j7 p6 p7 p8 g6 g7 w3006416 l3006617 w3006704 hR; omega)
    ·
      have l3006706 := L6 (-1) (s 0 - q) (by clear * - hs3006694; omega) (by clear * - hs3006636; omega)
      have l3006707 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006694; omega) (by clear * - hs3006694; omega)
      have A3006708 := loc2t (s 6 + q)
      have w3006709 := Wc (s 6) (s 6 + q) (by ring)
      have w3006710 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3006711 : s 6 + q = (s 0 + 1 * K) := by clear * - hs3006694; omega
      clear A3006708
      have l3006712 := L0 (1) (s 6 + q) (by clear * - hs3006694; omega) (by clear * - m6 hs3006636; omega)
      have l3006713 := L9 (0) (s 6 + q - 1) (by clear * - hs3006403 hs3006622 hs3006694; omega) (by clear * - hs3006694; omega)
      have A3006714 := loc2u (s 6 - q)
      have w3006715 := Wc (s 6 - q) (s 6) (by ring)
      have w3006716 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      have hs3006717 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006714 (by clear * - hq1 hs3006694; omega) (by clear * - hA m6 m7 m8 hs3006403 hs3006622 hs3006694; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w3006693 l3006707 w3006716 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w3006693 l3006707 w3006716 hR; omega); (next => clear * - hR; omega)
      clear A3006714
      have l3006718 := L1 (0) (s 6 - q) (by clear * - hs3006717; omega) (by clear * - hs3006717; omega)
      have l3006719 := L1 (0) (s 6 - q - 1) (by clear * - hs3006717; omega) (by clear * - hs3006717; omega)
      have A3006720 := loc2t (s 2 + q)
      have w3006721 := Wc (s 2) (s 2 + q) (by ring)
      have w3006722 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3006723 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_17_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006720 (by clear * - hA hs3006403 hs3006417 hs3006694 hs3006717; omega) (by clear * - m6 hs3006403 hs3006636 hs3006717; omega); rcases hR with hR | hR | hR | hR; (next => clear * - j1 j7 p1 p2 g1 g7 w3006635 l3006690 w3006722 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p9 g1 g9 w3006401 l3006404 w3006415 l3006616 w3006721 hR; omega); (next => clear * - j1 j9 p1 p9 g1 g9 w3006401 l3006404 w3006415 l3006616 w3006721 hR; omega)
      clear A3006720
      have l3006724 := L8 (0) (s 2 + q) (by clear * - hs3006723; omega) (by clear * - hs3006723; omega)
      have l3006725 := L8 (0) (s 2 + q - 1) (by clear * - hs3006723; omega) (by clear * - hs3006723; omega)
      have A3006726 := loc2t (s 3 + q)
      have w3006727 := Wc (s 3) (s 3 + q) (by ring)
      have w3006728 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3006729 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) ∨ s 3 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006726 (by clear * - m2 hs3006723; omega) (by clear * - m3 m4 m5 hs3006694; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p3 p9 g1 g9 w3006401 l3006404 w3006415 l3006616 w3006728 hR; omega)
      clear A3006726
      rcases hs3006729 with hs3006729 | hs3006729
      ·
        have l3006730 := L8 (0) (s 3 + q) (by clear * - hs3006729; omega) (by clear * - hs3006729; omega)
        have l3006731 := L8 (0) (s 3 + q - 1) (by clear * - hs3006729; omega) (by clear * - hs3006729; omega)
        rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - j0 k4 p7 g4 w3006402 l3006405 w3006635 l3006690 w3006715 l3006718; omega) with h3006732 | h3006732
        ·
          have e0 : v 0 = -2 := by clear * - j0 k4 p7 w3006402 l3006405 w3006635 l3006690 w3006715 l3006718 h3006732; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w3006635 l3006690 w3006715 l3006718; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w3006415 l3006616 w3006721 l3006724; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w3006721 l3006724 w3006727 l3006730; omega
          have e4 : v 4 = -2 := by clear * - h3006732; omega
          have e5 : v 5 = 2 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 w3006401 l3006404 w3006415 l3006616 w3006693 l3006707 w3006716 l3006719 w3006721 l3006724 w3006727 l3006730 h3006732; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w3006715 w3006716 l3006718 l3006719; omega
          have e7 : v 7 = -1 := by clear * - j7 p8 g7 w3006416 l3006617 w3006635 l3006690; omega
          have e8 : v 8 = 1 := by clear * - j8 g8 w3006401 l3006404 w3006416 l3006617 w3006721 l3006724; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006402 l3006405 w3006415 l3006616; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T4
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p7 p9 p0 g1 g9 w3006402 l3006405 w3006415 l3006616 w3006635 l3006690 w3006715 l3006718; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w3006635 l3006690 w3006715 l3006718; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w3006415 l3006616 w3006721 l3006724; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w3006721 l3006724 w3006727 l3006730; omega
          have e4 : v 4 = -1 := by clear * - h3006732; omega
          have e5 : v 5 = 1 := by clear * - j3 j4 j5 p3 p4 p5 p6 g3 g5 w3006415 l3006616 w3006716 l3006719 w3006721 l3006724 h3006732; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w3006715 w3006716 l3006718 l3006719; omega
          have e7 : v 7 = -1 := by clear * - j7 p8 g7 w3006416 l3006617 w3006635 l3006690; omega
          have e8 : v 8 = 1 := by clear * - j8 g8 w3006401 l3006404 w3006416 l3006617 w3006721 l3006724; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006402 l3006405 w3006415 l3006616; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3006733 := L9 (0) (s 3 + q) (by clear * - hs3006729; omega) (by clear * - m3 m4 m5 hs3006694; omega)
        have l3006734 := L8 (0) (s 3 + q - 1) (by clear * - m2 hs3006723; omega) (by clear * - hs3006729; omega)
        have A3006735 := loc2t (s 4 + q)
        have w3006736 := Wc (s 4) (s 4 + q) (by ring)
        have w3006737 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
        exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006735 (by clear * - m3 hs3006729; omega) (by clear * - m4 m5 hs3006694; omega); clear * - j5 j9 p5 p6 p9 g5 g9 w3006415 l3006616 w3006716 l3006719 w3006736 hR; omega)

theorem sub3006625 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 2 + 0 * K))
    (hs3006410 : s 2 - q = (s 0 + 0 * K))
    (hs3006417 : s 8 + q = (s 1 + 1 * K))
    (hs3006622 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006404 := L2 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m2 hs3006403; omega)
  have l3006405 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006408 := Wc (s 2 - q) (s 2) (by ring)
  have w3006409 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3006411 := L0 (0) (s 2 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006412 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006415 := Wc (s 8) (s 8 + q) (by ring)
  have w3006416 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3006616 := L1 (1) (s 8 + q) (by clear * - hs3006417; omega) (by clear * - m8 m9 hlast hs3006403; omega)
  have l3006617 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs3006417; omega) (by clear * - hs3006417; omega)
  have w3006620 := Wc (s 9) (s 9 + q) (by ring)
  have w3006621 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l3006623 := L1 (1) (s 9 + q) (by clear * - hs3006622; omega) (by clear * - hs3006622; omega)
  have l3006624 := L1 (1) (s 9 + q - 1) (by clear * - hs3006622; omega) (by clear * - hs3006622; omega)
  have A3006626 := loc2u (s 1 - q)
  have w3006627 := Wc (s 1 - q) (s 1) (by ring)
  have w3006628 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs3006629 : s 1 - q = (s 8 - 1 * K) := by clear * - hs3006417; omega
  clear A3006626
  have l3006630 := L8 (-1) (s 1 - q) (by clear * - hs3006629; omega) (by clear * - hs3006622; omega)
  have l3006631 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs3006417; omega) (by clear * - hs3006417; omega)
  exact sub3006632 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006410 hs3006417 hs3006622 hs3006629

theorem sub3006618 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 2 + 0 * K))
    (hs3006410 : s 2 - q = (s 0 + 0 * K))
    (hs3006417 : s 8 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006404 := L2 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m2 hs3006403; omega)
  have l3006405 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006408 := Wc (s 2 - q) (s 2) (by ring)
  have w3006409 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3006411 := L0 (0) (s 2 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006412 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006415 := Wc (s 8) (s 8 + q) (by ring)
  have w3006416 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3006616 := L1 (1) (s 8 + q) (by clear * - hs3006417; omega) (by clear * - m8 m9 hlast hs3006403; omega)
  have l3006617 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs3006417; omega) (by clear * - hs3006417; omega)
  have A3006619 := loc2t (s 9 + q)
  have w3006620 := Wc (s 9) (s 9 + q) (by ring)
  have w3006621 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs3006622 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by clear * - m8 m9 hlast hs3006403 hs3006417; omega
  clear A3006619
  have l3006623 := L1 (1) (s 9 + q) (by clear * - hs3006622; omega) (by clear * - hs3006622; omega)
  have l3006624 := L1 (1) (s 9 + q - 1) (by clear * - hs3006622; omega) (by clear * - hs3006622; omega)
  exact sub3006625 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006410 hs3006417 hs3006622

theorem sub3006413 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 2 + 0 * K))
    (hs3006410 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006404 := L2 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m2 hs3006403; omega)
  have l3006405 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006408 := Wc (s 2 - q) (s 2) (by ring)
  have w3006409 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3006411 := L0 (0) (s 2 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006412 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have A3006414 := loc2t (s 8 + q)
  have w3006415 := Wc (s 8) (s 8 + q) (by ring)
  have w3006416 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs3006417 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006414 (by clear * - hq1 hq2; omega) (by clear * - m8 m9 hlast hs3006403; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w3006416 hR; omega); (next => clear * - j8 g8 w3006416 hR; omega); (next => clear * - j8 j9 p9 g8 g9 w3006416 hR; omega); (next => clear * - j1 j8 p1 p0 g1 g8 w3006402 l3006405 w3006415 w3006416 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3006402 l3006405 w3006416 hR; omega)
  clear A3006414
  rcases hs3006417 with hs3006417 | hs3006417
  ·
    have l3006418 := L0 (1) (s 8 + q) (by clear * - hs3006417; omega) (by clear * - hs3006417; omega)
    have l3006419 := L0 (1) (s 8 + q - 1) (by clear * - hs3006417; omega) (by clear * - hs3006417; omega)
    exact sub3006420 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006410 hs3006417
  ·
    have l3006616 := L1 (1) (s 8 + q) (by clear * - hs3006417; omega) (by clear * - m8 m9 hlast hs3006403; omega)
    have l3006617 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs3006417; omega) (by clear * - hs3006417; omega)
    exact sub3006618 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006410 hs3006417

theorem sub3006406 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006404 := L2 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m2 hs3006403; omega)
  have l3006405 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3006403; omega) (by clear * - hs3006403; omega)
  have A3006407 := loc2u (s 2 - q)
  have w3006408 := Wc (s 2 - q) (s 2) (by ring)
  have w3006409 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs3006410 : s 2 - q = (s 0 + 0 * K) := by clear * - hs3006403; omega
  clear A3006407
  have l3006411 := L0 (0) (s 2 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006412 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  exact sub3006413 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006410

theorem sub3006836 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    (hs3006751 : s 0 - q = (s 6 - 1 * K))
    (hs3006758 : s 6 + q = (s 0 + 1 * K))
    (hs3006765 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)))
    (hs3006772 : ((s 4 + 0 * K) < s 7 - q ∧ s 7 - q < (s 5 + 0 * K)))
    (hs3006779 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)))
    (hs3006786 : s 5 + q = (s 9 + 0 * K))
    (hs3006833 : s 9 - q = (s 5 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
  have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006756 := Wc (s 6) (s 6 + q) (by ring)
  have w3006757 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3006759 := L0 (1) (s 6 + q) (by clear * - hs3006751; omega) (by clear * - m0 hs3006751; omega)
  have l3006760 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006763 := Wc (s 4) (s 4 + q) (by ring)
  have w3006764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l3006766 := L6 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
  have l3006767 := L6 (0) (s 4 + q - 1) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
  have w3006770 := Wc (s 7 - q) (s 7) (by ring)
  have w3006771 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l3006773 := L4 (0) (s 7 - q) (by clear * - hs3006765; omega) (by clear * - hs3006772; omega)
  have l3006774 := L4 (0) (s 7 - q - 1) (by clear * - hs3006765; omega) (by clear * - hs3006772; omega)
  have w3006777 := Wc (s 8 - q) (s 8) (by ring)
  have w3006778 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l3006780 := L4 (0) (s 8 - q) (by clear * - hs3006779; omega) (by clear * - hs3006779; omega)
  have l3006781 := L4 (0) (s 8 - q - 1) (by clear * - hs3006779; omega) (by clear * - hs3006779; omega)
  have w3006784 := Wc (s 5) (s 5 + q) (by ring)
  have w3006785 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l3006827 := L9 (0) (s 5 + q) (by clear * - hs3006786; omega) (by clear * - m5 hs3006751; omega)
  have l3006828 := L8 (0) (s 5 + q - 1) (by clear * - hs3006779; omega) (by clear * - hs3006786; omega)
  have w3006831 := Wc (s 9 - q) (s 9) (by ring)
  have w3006832 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l3006834 := L5 (0) (s 9 - q) (by clear * - hs3006786; omega) (by clear * - m9 hlast hs3006751; omega)
  have l3006835 := L4 (0) (s 9 - q - 1) (by clear * - m7 m8 hs3006765; omega) (by clear * - hs3006786; omega)
  have A3006837 := loc2t (s 1 + q)
  have w3006838 := Wc (s 1) (s 1 + q) (by ring)
  have w3006839 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs3006840 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006837 (by clear * - m0 hs3006403; omega) (by clear * - m1 m2 m3 hs3006765; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006839 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w3006763 l3006766 w3006838 w3006839 hR; omega); (next => clear * - hR; omega)
  clear A3006837
  rcases hs3006840 with hs3006840 | hs3006840 | hs3006840
  ·
    have l3006841 := L4 (0) (s 1 + q) (by clear * - hs3006840; omega) (by clear * - hs3006840; omega)
    have l3006842 := L4 (0) (s 1 + q - 1) (by clear * - hs3006840; omega) (by clear * - hs3006840; omega)
    have A3006843 := loc2u (s 1 - q)
    have w3006844 := Wc (s 1 - q) (s 1) (by ring)
    have w3006845 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3006846 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - hA m5 hs3006403 hs3006751 hs3006765 hs3006840; omega
    clear A3006843
    have l3006847 := L6 (-1) (s 1 - q) (by clear * - hs3006846; omega) (by clear * - hs3006846; omega)
    have l3006848 := L6 (-1) (s 1 - q - 1) (by clear * - hs3006846; omega) (by clear * - hs3006846; omega)
    have A3006849 := loc2t (s 2 + q)
    have w3006850 := Wc (s 2) (s 2 + q) (by ring)
    have w3006851 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3006852 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006849 (by clear * - m1 hs3006840; omega) (by clear * - m2 m3 hs3006765; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w3006838 l3006841 w3006850 hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w3006838 l3006841 w3006850 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A3006849
    rcases hs3006852 with hs3006852 | hs3006852 | hs3006852
    ·
      have l3006853 := L4 (0) (s 2 + q) (by clear * - hs3006852; omega) (by clear * - hs3006852; omega)
      have l3006854 := L4 (0) (s 2 + q - 1) (by clear * - hs3006852; omega) (by clear * - hs3006852; omega)
      have A3006855 := loc2t (s 7 + q)
      have w3006856 := Wc (s 7) (s 7 + q) (by ring)
      have w3006857 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs3006858 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006855 (by clear * - hA m5 hs3006403 hs3006758 hs3006765 hs3006852; omega) (by clear * - m7 m8 m9 hlast hs3006403; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w3006763 l3006766 w3006850 l3006853 w3006856 hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w3006763 l3006766 w3006850 l3006853 w3006856 hR; omega)
      clear A3006855
      have l3006859 := L2 (1) (s 7 + q) (by clear * - hs3006858; omega) (by clear * - hs3006858; omega)
      have l3006860 := L2 (1) (s 7 + q - 1) (by clear * - hs3006858; omega) (by clear * - hs3006858; omega)
      have A3006861 := loc2t (s 3 + q)
      have w3006862 := Wc (s 3) (s 3 + q) (by ring)
      have w3006863 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3006864 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hA m3 hs3006403 hs3006758 hs3006765 hs3006858; omega
      clear A3006861
      have l3006865 := L6 (0) (s 3 + q) (by clear * - hs3006864; omega) (by clear * - hs3006864; omega)
      have l3006866 := L6 (0) (s 3 + q - 1) (by clear * - hs3006864; omega) (by clear * - hs3006864; omega)
      have A3006867 := loc2u (s 2 - q)
      have w3006868 := Wc (s 2 - q) (s 2) (by ring)
      have w3006869 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs3006870 : ((s 6 - 1 * K) < s 2 - q ∧ s 2 - q < (s 7 - 1 * K)) := by clear * - m0 m1 hs3006751 hs3006858; omega
      clear A3006867
      have l3006871 := L6 (-1) (s 2 - q) (by clear * - hs3006870; omega) (by clear * - hs3006858; omega)
      have l3006872 := L6 (-1) (s 2 - q - 1) (by clear * - hs3006870; omega) (by clear * - hs3006858; omega)
      have A3006873 := loc2u (s 5 - q)
      have w3006874 := Wc (s 5 - q) (s 5) (by ring)
      have w3006875 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      exfalso; (have hR := rU_26_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006873 (by clear * - hs3006852; omega) (by clear * - m5 hs3006864; omega); clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3006766 l3006767 w3006874 hR; omega)
    ·
      have l3006876 := L6 (0) (s 2 + q) (by clear * - hs3006852; omega) (by clear * - m2 m3 hs3006765; omega)
      have l3006877 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs3006852; omega) (by clear * - hs3006852; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p4 p8 p9 p0 g1 g8 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773 w3006838 l3006841; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006401 l3006738 w3006838 l3006841; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 g2 w3006401 w3006402 l3006738 l3006739 w3006764 l3006767 w3006838 l3006841 w3006850 l3006876; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006767 w3006850 l3006876; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3006766 l3006767; omega
      have e5 : v 5 = 1 := by clear * - j5 p2 p5 g5 w3006838 l3006841 w3006851 l3006877; omega
      have e6 : v 6 = -1 := by clear * - j0 j6 k6 p2 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006767 w3006838 l3006841 w3006851 l3006877; omega
      have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006763 l3006766 w3006770 l3006773; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006770 l3006773 w3006777 l3006780; omega
      have e9 : v 9 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3006878 := L6 (0) (s 2 + q) (by clear * - hs3006852; omega) (by clear * - hs3006852; omega)
      have l3006879 := L6 (0) (s 2 + q - 1) (by clear * - hs3006852; omega) (by clear * - hs3006852; omega)
      have A3006880 := loc2t (s 3 + q)
      have w3006881 := Wc (s 3) (s 3 + q) (by ring)
      have w3006882 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3006883 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m2 m3 hs3006765 hs3006852; omega
      clear A3006880
      have l3006884 := L6 (0) (s 3 + q) (by clear * - hs3006883; omega) (by clear * - hs3006883; omega)
      have l3006885 := L6 (0) (s 3 + q - 1) (by clear * - hs3006883; omega) (by clear * - hs3006883; omega)
      have A3006886 := loc2u (s 5 - q)
      have w3006887 := Wc (s 5 - q) (s 5) (by ring)
      have w3006888 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs3006889 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - m5 hs3006840 hs3006852; omega
      clear A3006886
      have l3006890 := L1 (0) (s 5 - q) (by clear * - hs3006840; omega) (by clear * - hs3006889; omega)
      have l3006891 := L1 (0) (s 5 - q - 1) (by clear * - hs3006840; omega) (by clear * - hs3006889; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006767 w3006770 l3006773 w3006838 l3006841; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006401 l3006738 w3006838 l3006841; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 g2 w3006401 w3006402 l3006738 l3006739 w3006764 l3006767 w3006838 l3006841 w3006850 l3006878; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006767 w3006850 l3006878; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3006766 l3006767; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006838 l3006841 w3006887 l3006890; omega
      have e6 : v 6 = -1 := by clear * - j0 j6 k6 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006767 w3006838 l3006841 w3006887 l3006890; omega
      have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006763 l3006766 w3006770 l3006773; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006770 l3006773 w3006777 l3006780; omega
      have e9 : v 9 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
  ·
    have l3006892 := L5 (0) (s 1 + q) (by clear * - hs3006840; omega) (by clear * - m5 hs3006840; omega)
    have l3006893 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs3006403; omega) (by clear * - hs3006840; omega)
    have A3006894 := loc2t (s 2 + q)
    have w3006895 := Wc (s 2) (s 2 + q) (by ring)
    have w3006896 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3006897 : s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006894 (by clear * - m1 hs3006840; omega) (by clear * - m2 m3 hs3006765; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3006766 l3006767 w3006895 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A3006894
    rcases hs3006897 with hs3006897 | hs3006897
    ·
      have l3006898 := L6 (0) (s 2 + q) (by clear * - hs3006897; omega) (by clear * - m2 m3 hs3006765; omega)
      have l3006899 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs3006897; omega) (by clear * - hs3006897; omega)
      have A3006900 := loc2t (s 3 + q)
      have w3006901 := Wc (s 3) (s 3 + q) (by ring)
      have w3006902 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3006903 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m2 m3 hs3006765 hs3006897; omega
      clear A3006900
      have l3006904 := L6 (0) (s 3 + q) (by clear * - hs3006903; omega) (by clear * - hs3006903; omega)
      have l3006905 := L6 (0) (s 3 + q - 1) (by clear * - hs3006903; omega) (by clear * - hs3006903; omega)
      have A3006906 := loc2t (s 7 + q)
      have w3006907 := Wc (s 7) (s 7 + q) (by ring)
      have w3006908 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs3006909 : s 7 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_25_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006906 (by clear * - hA hs3006403 hs3006751 hs3006765 hs3006897; omega) (by clear * - m7 m8 m9 hlast hs3006403; omega); rcases hR with hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w3006895 l3006898 w3006907 hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w3006895 l3006898 w3006907 hR; omega)
      clear A3006906
      rcases hs3006909 with hs3006909 | hs3006909
      ·
        have l3006910 := L2 (1) (s 7 + q) (by clear * - hs3006909; omega) (by clear * - m2 hs3006909; omega)
        have l3006911 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs3006909; omega) (by clear * - hs3006909; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p4 p7 p8 p9 p0 g1 g8 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773 w3006908 l3006911; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w3006749 l3006752 w3006908 l3006911; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3006895 l3006898 w3006908 l3006911; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006767 w3006895 l3006898; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3006766 l3006767; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p7 g5 w3006763 l3006766 w3006838 l3006892 w3006908 l3006911; omega
        have e6 : v 6 = -1 := by clear * - j6 p6 p7 g6 w3006838 l3006892 w3006908 l3006911; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006763 l3006766 w3006770 l3006773; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006770 l3006773 w3006777 l3006780; omega
        have e9 : v 9 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3006912 := L2 (1) (s 7 + q) (by clear * - hs3006909; omega) (by clear * - hs3006909; omega)
        have l3006913 := L2 (1) (s 7 + q - 1) (by clear * - hs3006909; omega) (by clear * - hs3006909; omega)
        have A3006914 := loc2u (s 1 - q)
        have w3006915 := Wc (s 1 - q) (s 1) (by ring)
        have w3006916 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs3006917 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m1 hs3006403 hs3006751 hs3006779 hs3006840 hs3006909; omega
        clear A3006914
        have l3006918 := L6 (-1) (s 1 - q) (by clear * - hs3006917; omega) (by clear * - hs3006917; omega)
        have l3006919 := L6 (-1) (s 1 - q - 1) (by clear * - hs3006917; omega) (by clear * - hs3006917; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p4 p8 p9 p0 g1 g8 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773 w3006915 l3006918; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006749 l3006752 w3006915 l3006918; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w3006895 l3006898 w3006915 l3006918; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006767 w3006895 l3006898; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3006766 l3006767; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006763 l3006766 w3006838 l3006892 w3006915 l3006918; omega
        have e6 : v 6 = -1 := by clear * - j6 p6 g6 w3006838 l3006892 w3006915 l3006918; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006763 l3006766 w3006770 l3006773; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006770 l3006773 w3006777 l3006780; omega
        have e9 : v 9 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3006920 := L6 (0) (s 2 + q) (by clear * - hs3006897; omega) (by clear * - hs3006897; omega)
      have l3006921 := L6 (0) (s 2 + q - 1) (by clear * - hs3006897; omega) (by clear * - hs3006897; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p2 p4 p9 p0 g1 g8 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3006766 l3006767 w3006778 l3006781 w3006896 l3006921; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006749 l3006752 w3006896 l3006921; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w3006895 w3006896 l3006920 l3006921; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006767 w3006895 l3006920; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3006766 l3006767; omega
      have e5 : v 5 = 1 := by clear * - j5 p2 p5 g5 w3006763 l3006766 w3006838 l3006892 w3006896 l3006921; omega
      have e6 : v 6 = -1 := by clear * - j6 p2 p6 g6 w3006838 l3006892 w3006896 l3006921; omega
      have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006763 l3006766 w3006770 l3006773; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006770 l3006773 w3006777 l3006780; omega
      have e9 : v 9 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
  ·
    have l3006922 := L6 (0) (s 1 + q) (by clear * - hs3006840; omega) (by clear * - hs3006840; omega)
    have l3006923 := L6 (0) (s 1 + q - 1) (by clear * - hs3006840; omega) (by clear * - hs3006840; omega)
    have A3006924 := loc2t (s 2 + q)
    have w3006925 := Wc (s 2) (s 2 + q) (by ring)
    have w3006926 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3006927 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 hs3006765 hs3006840; omega
    clear A3006924
    have l3006928 := L6 (0) (s 2 + q) (by clear * - hs3006927; omega) (by clear * - hs3006927; omega)
    have l3006929 := L6 (0) (s 2 + q - 1) (by clear * - hs3006927; omega) (by clear * - hs3006927; omega)
    have A3006930 := loc2t (s 3 + q)
    have w3006931 := Wc (s 3) (s 3 + q) (by ring)
    have w3006932 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3006933 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 hs3006765 hs3006840; omega
    clear A3006930
    have l3006934 := L6 (0) (s 3 + q) (by clear * - hs3006933; omega) (by clear * - hs3006933; omega)
    have l3006935 := L6 (0) (s 3 + q - 1) (by clear * - hs3006933; omega) (by clear * - hs3006933; omega)
    have A3006936 := loc2u (s 5 - q)
    have w3006937 := Wc (s 5 - q) (s 5) (by ring)
    have w3006938 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006936 (by clear * - hs3006403 hs3006779; omega) (by clear * - m5 hs3006840; omega); clear * - j1 j5 p1 p5 g1 g5 w3006763 l3006766 w3006838 l3006922 w3006937 hR; omega)

theorem sub3006829 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    (hs3006751 : s 0 - q = (s 6 - 1 * K))
    (hs3006758 : s 6 + q = (s 0 + 1 * K))
    (hs3006765 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)))
    (hs3006772 : ((s 4 + 0 * K) < s 7 - q ∧ s 7 - q < (s 5 + 0 * K)))
    (hs3006779 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)))
    (hs3006786 : s 5 + q = (s 9 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
  have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006756 := Wc (s 6) (s 6 + q) (by ring)
  have w3006757 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3006759 := L0 (1) (s 6 + q) (by clear * - hs3006751; omega) (by clear * - m0 hs3006751; omega)
  have l3006760 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006763 := Wc (s 4) (s 4 + q) (by ring)
  have w3006764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l3006766 := L6 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
  have l3006767 := L6 (0) (s 4 + q - 1) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
  have w3006770 := Wc (s 7 - q) (s 7) (by ring)
  have w3006771 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l3006773 := L4 (0) (s 7 - q) (by clear * - hs3006765; omega) (by clear * - hs3006772; omega)
  have l3006774 := L4 (0) (s 7 - q - 1) (by clear * - hs3006765; omega) (by clear * - hs3006772; omega)
  have w3006777 := Wc (s 8 - q) (s 8) (by ring)
  have w3006778 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l3006780 := L4 (0) (s 8 - q) (by clear * - hs3006779; omega) (by clear * - hs3006779; omega)
  have l3006781 := L4 (0) (s 8 - q - 1) (by clear * - hs3006779; omega) (by clear * - hs3006779; omega)
  have w3006784 := Wc (s 5) (s 5 + q) (by ring)
  have w3006785 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l3006827 := L9 (0) (s 5 + q) (by clear * - hs3006786; omega) (by clear * - m5 hs3006751; omega)
  have l3006828 := L8 (0) (s 5 + q - 1) (by clear * - hs3006779; omega) (by clear * - hs3006786; omega)
  have A3006830 := loc2u (s 9 - q)
  have w3006831 := Wc (s 9 - q) (s 9) (by ring)
  have w3006832 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have hs3006833 : s 9 - q = (s 5 + 0 * K) := by clear * - hs3006786; omega
  clear A3006830
  have l3006834 := L5 (0) (s 9 - q) (by clear * - hs3006786; omega) (by clear * - m9 hlast hs3006751; omega)
  have l3006835 := L4 (0) (s 9 - q - 1) (by clear * - m7 m8 hs3006765; omega) (by clear * - hs3006786; omega)
  exact sub3006836 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744 hs3006751 hs3006758 hs3006765 hs3006772 hs3006779 hs3006786 hs3006833

theorem sub3006782 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    (hs3006751 : s 0 - q = (s 6 - 1 * K))
    (hs3006758 : s 6 + q = (s 0 + 1 * K))
    (hs3006765 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)))
    (hs3006772 : ((s 4 + 0 * K) < s 7 - q ∧ s 7 - q < (s 5 + 0 * K)))
    (hs3006779 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
  have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006756 := Wc (s 6) (s 6 + q) (by ring)
  have w3006757 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3006759 := L0 (1) (s 6 + q) (by clear * - hs3006751; omega) (by clear * - m0 hs3006751; omega)
  have l3006760 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006763 := Wc (s 4) (s 4 + q) (by ring)
  have w3006764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l3006766 := L6 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
  have l3006767 := L6 (0) (s 4 + q - 1) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
  have w3006770 := Wc (s 7 - q) (s 7) (by ring)
  have w3006771 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l3006773 := L4 (0) (s 7 - q) (by clear * - hs3006765; omega) (by clear * - hs3006772; omega)
  have l3006774 := L4 (0) (s 7 - q - 1) (by clear * - hs3006765; omega) (by clear * - hs3006772; omega)
  have w3006777 := Wc (s 8 - q) (s 8) (by ring)
  have w3006778 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l3006780 := L4 (0) (s 8 - q) (by clear * - hs3006779; omega) (by clear * - hs3006779; omega)
  have l3006781 := L4 (0) (s 8 - q - 1) (by clear * - hs3006779; omega) (by clear * - hs3006779; omega)
  have A3006783 := loc2t (s 5 + q)
  have w3006784 := Wc (s 5) (s 5 + q) (by ring)
  have w3006785 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs3006786 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006783 (by clear * - hs3006779; omega) (by clear * - m5 hs3006751; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p5 p8 p9 g8 g9 w3006770 l3006773 w3006785 hR; omega)
  clear A3006783
  rcases hs3006786 with hs3006786 | hs3006786
  ·
    have l3006787 := L8 (0) (s 5 + q) (by clear * - hs3006779; omega) (by clear * - hs3006786; omega)
    have l3006788 := L8 (0) (s 5 + q - 1) (by clear * - hs3006779; omega) (by clear * - hs3006786; omega)
    have A3006789 := loc2t (s 2 + q)
    have w3006790 := Wc (s 2) (s 2 + q) (by ring)
    have w3006791 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3006792 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006789 (by clear * - m0 m1 hs3006403; omega) (by clear * - m2 m3 hs3006765; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 p5 g2 g5 w3006790 w3006791 hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3006766 l3006767 w3006790 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A3006789
    rcases hs3006792 with hs3006792 | hs3006792 | hs3006792
    ·
      have l3006793 := L4 (0) (s 2 + q) (by clear * - hs3006792; omega) (by clear * - hs3006792; omega)
      have l3006794 := L4 (0) (s 2 + q - 1) (by clear * - hs3006792; omega) (by clear * - hs3006792; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p2 p4 p5 p9 p0 g1 g5 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006767 w3006784 l3006787 w3006791 l3006794; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006401 l3006738 w3006791 l3006794; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w3006790 w3006791 l3006793 l3006794; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006763 w3006764 l3006766 l3006767 w3006790 l3006793; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3006766 l3006767; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006777 l3006780 w3006784 l3006787; omega
      have e6 : v 6 = -1 := by clear * - j0 j6 k6 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006767 w3006777 l3006780 w3006784 l3006787; omega
      have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006763 l3006766 w3006770 l3006773; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006770 l3006773 w3006777 l3006780; omega
      have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3006784 l3006787; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3006795 := L6 (0) (s 2 + q) (by clear * - hs3006792; omega) (by clear * - m2 m3 hs3006765; omega)
      have l3006796 := L5 (0) (s 2 + q - 1) (by clear * - m9 hlast hs3006751 hs3006786 hs3006792; omega) (by clear * - hs3006792; omega)
      have A3006797 := loc2t (s 1 + q)
      have w3006798 := Wc (s 1) (s 1 + q) (by ring)
      have w3006799 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3006800 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006797 (by clear * - m0 hs3006403; omega) (by clear * - m1 hs3006792; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006799 hR; omega)
      clear A3006797
      rcases hs3006800 with hs3006800 | hs3006800
      ·
        have l3006801 := L4 (0) (s 1 + q) (by clear * - hs3006800; omega) (by clear * - hs3006800; omega)
        have l3006802 := L4 (0) (s 1 + q - 1) (by clear * - hs3006800; omega) (by clear * - hs3006800; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p4 p5 p9 p0 g1 g5 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3006766 l3006767 w3006784 l3006787 w3006798 l3006801; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006401 l3006738 w3006798 l3006801; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 g2 w3006401 w3006402 l3006738 l3006739 w3006764 l3006767 w3006790 l3006795 w3006798 l3006801; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006767 w3006790 l3006795; omega
        have e4 : v 4 = -1 := by clear * - j0 j4 k4 g4 w3006749 w3006750 l3006752 l3006753 w3006764 l3006767 w3006777 l3006780 w3006784 l3006787; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006777 l3006780 w3006784 l3006787; omega
        have e6 : v 6 = -1 := by clear * - j0 j6 k6 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006767 w3006777 l3006780 w3006784 l3006787; omega
        have e7 : v 7 = -1 := by clear * - j0 j7 k7 p7 g7 w3006749 w3006750 l3006752 l3006753 w3006770 l3006773 w3006777 l3006780 w3006784 l3006787; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006770 l3006773 w3006777 l3006780; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3006784 l3006787; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3006803 := L5 (0) (s 1 + q) (by clear * - hs3006800; omega) (by clear * - m1 hs3006792; omega)
        have l3006804 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs3006403; omega) (by clear * - hs3006800; omega)
        have A3006805 := loc2t (s 3 + q)
        have w3006806 := Wc (s 3) (s 3 + q) (by ring)
        have w3006807 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs3006808 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m2 m3 hs3006765 hs3006792; omega
        clear A3006805
        have l3006809 := L6 (0) (s 3 + q) (by clear * - hs3006808; omega) (by clear * - hs3006808; omega)
        have l3006810 := L6 (0) (s 3 + q - 1) (by clear * - hs3006808; omega) (by clear * - hs3006808; omega)
        have A3006811 := loc2t (s 7 + q)
        have w3006812 := Wc (s 7) (s 7 + q) (by ring)
        have w3006813 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs3006814 : s 7 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_25_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006811 (by clear * - hA hs3006403 hs3006758 hs3006765 hs3006792; omega) (by clear * - m7 m9 hlast hs3006403 hs3006786; omega); rcases hR with hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3006812 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3006812 hR; omega)
        clear A3006811
        rcases hs3006814 with hs3006814 | hs3006814
        ·
          have l3006815 := L2 (1) (s 7 + q) (by clear * - hs3006814; omega) (by clear * - m2 hs3006814; omega)
          have l3006816 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs3006814; omega) (by clear * - hs3006814; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p4 p5 p7 p9 p0 g1 g5 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3006766 l3006767 w3006784 l3006787 w3006813 l3006816; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w3006749 l3006752 w3006813 l3006816; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3006790 l3006795 w3006813 l3006816; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006767 w3006790 l3006795; omega
          have e4 : v 4 = -1 := by clear * - j0 j4 k4 g4 w3006749 w3006750 l3006752 l3006753 w3006764 l3006767 w3006777 l3006780 w3006784 l3006787; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006777 l3006780 w3006784 l3006787; omega
          have e6 : v 6 = -1 := by clear * - j0 j6 k6 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006767 w3006777 l3006780 w3006784 l3006787; omega
          have e7 : v 7 = -1 := by clear * - j0 j7 k7 p7 g7 w3006749 w3006750 l3006752 l3006753 w3006770 l3006773 w3006777 l3006780 w3006784 l3006787; omega
          have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006770 l3006773 w3006777 l3006780; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3006784 l3006787; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
        ·
          have l3006817 := L2 (1) (s 7 + q) (by clear * - hs3006814; omega) (by clear * - hs3006814; omega)
          have l3006818 := L2 (1) (s 7 + q - 1) (by clear * - hs3006814; omega) (by clear * - hs3006814; omega)
          have A3006819 := loc2u (s 1 - q)
          have w3006820 := Wc (s 1 - q) (s 1) (by ring)
          have w3006821 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
          have hs3006822 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 m9 hlast hs3006751 hs3006786 hs3006792 hs3006800 hs3006814; omega
          clear A3006819
          have l3006823 := L6 (-1) (s 1 - q) (by clear * - hs3006822; omega) (by clear * - hs3006822; omega)
          have l3006824 := L6 (-1) (s 1 - q - 1) (by clear * - hs3006822; omega) (by clear * - hs3006822; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p4 p5 p9 p0 g1 g5 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3006766 l3006767 w3006784 l3006787 w3006820 l3006823; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006749 l3006752 w3006820 l3006823; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w3006790 l3006795 w3006820 l3006823; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006767 w3006790 l3006795; omega
          have e4 : v 4 = -1 := by clear * - j0 j4 k4 g4 w3006749 w3006750 l3006752 l3006753 w3006764 l3006767 w3006777 l3006780 w3006784 l3006787; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006777 l3006780 w3006784 l3006787; omega
          have e6 : v 6 = -1 := by clear * - j0 j6 k6 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006767 w3006777 l3006780 w3006784 l3006787; omega
          have e7 : v 7 = -1 := by clear * - j0 j7 k7 p7 g7 w3006749 w3006750 l3006752 l3006753 w3006770 l3006773 w3006777 l3006780 w3006784 l3006787; omega
          have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006770 l3006773 w3006777 l3006780; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3006784 l3006787; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3006825 := L6 (0) (s 2 + q) (by clear * - hs3006792; omega) (by clear * - hs3006792; omega)
      have l3006826 := L6 (0) (s 2 + q - 1) (by clear * - hs3006792; omega) (by clear * - hs3006792; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p2 p4 p5 p9 p0 g1 g5 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3006766 l3006767 w3006784 l3006787 w3006791 l3006826; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006749 l3006752 w3006791 l3006826; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w3006790 w3006791 l3006825 l3006826; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006767 w3006790 l3006825; omega
      have e4 : v 4 = -1 := by clear * - j0 j4 k4 g4 w3006749 w3006750 l3006752 l3006753 w3006764 l3006767 w3006777 l3006780 w3006784 l3006787; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006777 l3006780 w3006784 l3006787; omega
      have e6 : v 6 = -1 := by clear * - j0 j6 k6 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006767 w3006777 l3006780 w3006784 l3006787; omega
      have e7 : v 7 = -1 := by clear * - j0 j7 k7 p7 g7 w3006749 w3006750 l3006752 l3006753 w3006770 l3006773 w3006777 l3006780 w3006784 l3006787; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006770 l3006773 w3006777 l3006780; omega
      have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3006784 l3006787; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
  ·
    have l3006827 := L9 (0) (s 5 + q) (by clear * - hs3006786; omega) (by clear * - m5 hs3006751; omega)
    have l3006828 := L8 (0) (s 5 + q - 1) (by clear * - hs3006779; omega) (by clear * - hs3006786; omega)
    exact sub3006829 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744 hs3006751 hs3006758 hs3006765 hs3006772 hs3006779 hs3006786

theorem sub3006775 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    (hs3006751 : s 0 - q = (s 6 - 1 * K))
    (hs3006758 : s 6 + q = (s 0 + 1 * K))
    (hs3006765 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)))
    (hs3006772 : ((s 4 + 0 * K) < s 7 - q ∧ s 7 - q < (s 5 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
  have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006756 := Wc (s 6) (s 6 + q) (by ring)
  have w3006757 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3006759 := L0 (1) (s 6 + q) (by clear * - hs3006751; omega) (by clear * - m0 hs3006751; omega)
  have l3006760 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006763 := Wc (s 4) (s 4 + q) (by ring)
  have w3006764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l3006766 := L6 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
  have l3006767 := L6 (0) (s 4 + q - 1) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
  have w3006770 := Wc (s 7 - q) (s 7) (by ring)
  have w3006771 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l3006773 := L4 (0) (s 7 - q) (by clear * - hs3006765; omega) (by clear * - hs3006772; omega)
  have l3006774 := L4 (0) (s 7 - q - 1) (by clear * - hs3006765; omega) (by clear * - hs3006772; omega)
  have A3006776 := loc2u (s 8 - q)
  have w3006777 := Wc (s 8 - q) (s 8) (by ring)
  have w3006778 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have hs3006779 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)) ∨ s 8 - q = (s 5 + 0 * K) := by have hR := rU_30_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006776 (by clear * - m7 hs3006765; omega) (by clear * - m8 m9 hlast hs3006751; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j7 p5 p7 p8 g5 g7 w3006763 l3006766 w3006778 hR; omega)
  clear A3006776
  rcases hs3006779 with hs3006779 | hs3006779
  ·
    have l3006780 := L4 (0) (s 8 - q) (by clear * - hs3006779; omega) (by clear * - hs3006779; omega)
    have l3006781 := L4 (0) (s 8 - q - 1) (by clear * - hs3006779; omega) (by clear * - hs3006779; omega)
    exact sub3006782 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744 hs3006751 hs3006758 hs3006765 hs3006772 hs3006779
  ·
    have l3006939 := L5 (0) (s 8 - q) (by clear * - hs3006779; omega) (by clear * - m8 m9 hlast hs3006751; omega)
    have l3006940 := L4 (0) (s 8 - q - 1) (by clear * - m7 hs3006765; omega) (by clear * - hs3006779; omega)
    have A3006941 := loc2t (s 2 + q)
    have w3006942 := Wc (s 2) (s 2 + q) (by ring)
    have w3006943 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3006944 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006941 (by clear * - m0 m1 hs3006403; omega) (by clear * - m2 m3 hs3006765; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 p5 g2 g5 w3006942 w3006943 hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3006766 l3006767 w3006942 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A3006941
    rcases hs3006944 with hs3006944 | hs3006944 | hs3006944
    ·
      have l3006945 := L4 (0) (s 2 + q) (by clear * - hs3006944; omega) (by clear * - hs3006944; omega)
      have l3006946 := L4 (0) (s 2 + q - 1) (by clear * - hs3006944; omega) (by clear * - hs3006944; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p2 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006767 w3006770 l3006773 w3006943 l3006946; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006401 l3006738 w3006943 l3006946; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w3006942 w3006943 l3006945 l3006946; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006763 w3006764 l3006766 l3006767 w3006942 l3006945; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3006766 l3006767; omega
      have e5 : v 5 = 1 := by clear * - j5 j9 p4 p5 p9 p0 g5 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006777 l3006939; omega
      have e6 : v 6 = -1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w3006402 l3006739 w3006764 l3006767 w3006777 l3006939; omega
      have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006763 l3006766 w3006770 l3006773; omega
      have e8 : v 8 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
      have e9 : v 9 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3006947 := L6 (0) (s 2 + q) (by clear * - hs3006944; omega) (by clear * - m2 m3 hs3006765; omega)
      have l3006948 := L5 (0) (s 2 + q - 1) (by clear * - m8 m9 hlast hs3006758 hs3006779 hs3006944; omega) (by clear * - hs3006944; omega)
      have A3006949 := loc2t (s 1 + q)
      have w3006950 := Wc (s 1) (s 1 + q) (by ring)
      have w3006951 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3006952 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006949 (by clear * - m0 hs3006403; omega) (by clear * - m1 hs3006944; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006951 hR; omega)
      clear A3006949
      rcases hs3006952 with hs3006952 | hs3006952
      ·
        have l3006953 := L4 (0) (s 1 + q) (by clear * - hs3006952; omega) (by clear * - hs3006952; omega)
        have l3006954 := L4 (0) (s 1 + q - 1) (by clear * - hs3006952; omega) (by clear * - hs3006952; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006767 w3006770 l3006773 w3006950 l3006953; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006401 l3006738 w3006950 l3006953; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 g2 w3006401 w3006402 l3006738 l3006739 w3006764 l3006767 w3006942 l3006947 w3006950 l3006953; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006767 w3006942 l3006947; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3006766 l3006767; omega
        have e5 : v 5 = 1 := by clear * - j5 p2 p5 g5 w3006943 l3006948 w3006950 l3006953; omega
        have e6 : v 6 = -1 := by clear * - j0 j6 k6 p2 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006767 w3006943 l3006948 w3006950 l3006953; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006763 l3006766 w3006770 l3006773; omega
        have e8 : v 8 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
        have e9 : v 9 = 1 := by clear * - j1 j8 j9 p1 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006767 w3006770 l3006773 w3006950 l3006953; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3006955 := L5 (0) (s 1 + q) (by clear * - hs3006952; omega) (by clear * - m1 hs3006944; omega)
        have l3006956 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs3006403; omega) (by clear * - hs3006952; omega)
        have A3006957 := loc2t (s 3 + q)
        have w3006958 := Wc (s 3) (s 3 + q) (by ring)
        have w3006959 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs3006960 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m2 m3 hs3006765 hs3006944; omega
        clear A3006957
        have l3006961 := L6 (0) (s 3 + q) (by clear * - hs3006960; omega) (by clear * - hs3006960; omega)
        have l3006962 := L6 (0) (s 3 + q - 1) (by clear * - hs3006960; omega) (by clear * - hs3006960; omega)
        have A3006963 := loc2t (s 5 + q)
        have w3006964 := Wc (s 5) (s 5 + q) (by ring)
        have w3006965 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        have hs3006966 : s 5 + q = (s 8 + 0 * K) := by clear * - hs3006779; omega
        clear A3006963
        have l3006967 := L8 (0) (s 5 + q) (by clear * - hs3006779; omega) (by clear * - m8 hs3006779; omega)
        have l3006968 := L7 (0) (s 5 + q - 1) (by clear * - hs3006772; omega) (by clear * - hs3006779; omega)
        have A3006969 := loc2t (s 7 + q)
        have w3006970 := Wc (s 7) (s 7 + q) (by ring)
        have w3006971 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs3006972 : s 7 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_25_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006969 (by clear * - hA hs3006403 hs3006751 hs3006765 hs3006944; omega) (by clear * - m7 m8 m9 hlast hs3006403; omega); rcases hR with hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3006970 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3006970 hR; omega)
        clear A3006969
        rcases hs3006972 with hs3006972 | hs3006972
        ·
          have l3006973 := L2 (1) (s 7 + q) (by clear * - hs3006972; omega) (by clear * - m2 hs3006972; omega)
          have l3006974 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs3006972; omega) (by clear * - hs3006972; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p4 p7 p8 p9 p0 g1 g8 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773 w3006971 l3006974; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w3006749 l3006752 w3006971 l3006974; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3006942 l3006947 w3006971 l3006974; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006767 w3006942 l3006947; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3006766 l3006767; omega
          have e5 : v 5 = 1 := by clear * - j5 p2 p5 p7 g5 w3006763 l3006766 w3006943 l3006948 w3006971 l3006974; omega
          have e6 : v 6 = -1 := by clear * - j6 p2 p6 p7 g6 w3006943 l3006948 w3006971 l3006974; omega
          have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006763 l3006766 w3006770 l3006773; omega
          have e8 : v 8 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
          have e9 : v 9 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
        ·
          have l3006975 := L2 (1) (s 7 + q) (by clear * - hs3006972; omega) (by clear * - hs3006972; omega)
          have l3006976 := L2 (1) (s 7 + q - 1) (by clear * - hs3006972; omega) (by clear * - hs3006972; omega)
          have A3006977 := loc2u (s 1 - q)
          have w3006978 := Wc (s 1 - q) (s 1) (by ring)
          have w3006979 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
          have hs3006980 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 m1 hs3006758 hs3006972; omega
          clear A3006977
          have l3006981 := L6 (-1) (s 1 - q) (by clear * - hs3006980; omega) (by clear * - hs3006980; omega)
          have l3006982 := L6 (-1) (s 1 - q - 1) (by clear * - hs3006980; omega) (by clear * - hs3006980; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p4 p8 p9 p0 g1 g8 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773 w3006978 l3006981; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006749 l3006752 w3006978 l3006981; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w3006942 l3006947 w3006978 l3006981; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006767 w3006942 l3006947; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3006766 l3006767; omega
          have e5 : v 5 = 1 := by clear * - j5 p2 p5 g5 w3006763 l3006766 w3006943 l3006948 w3006978 l3006981; omega
          have e6 : v 6 = -1 := by clear * - j6 p2 p6 g6 w3006943 l3006948 w3006978 l3006981; omega
          have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006763 l3006766 w3006770 l3006773; omega
          have e8 : v 8 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
          have e9 : v 9 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3006983 := L6 (0) (s 2 + q) (by clear * - hs3006944; omega) (by clear * - hs3006944; omega)
      have l3006984 := L6 (0) (s 2 + q - 1) (by clear * - hs3006944; omega) (by clear * - hs3006944; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p2 p4 p8 p9 p0 g1 g8 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773 w3006943 l3006984; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006749 l3006752 w3006943 l3006984; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w3006942 w3006943 l3006983 l3006984; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006767 w3006942 l3006983; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3006766 l3006767; omega
      have e5 : v 5 = 1 := by clear * - j5 j9 p4 p5 p9 p0 g5 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006777 l3006939; omega
      have e6 : v 6 = -1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w3006402 l3006739 w3006764 l3006767 w3006777 l3006939; omega
      have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006763 l3006766 w3006770 l3006773; omega
      have e8 : v 8 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
      have e9 : v 9 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006766 l3006767 w3006770 l3006773; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9

theorem sub3006768 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    (hs3006751 : s 0 - q = (s 6 - 1 * K))
    (hs3006758 : s 6 + q = (s 0 + 1 * K))
    (hs3006765 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
  have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006756 := Wc (s 6) (s 6 + q) (by ring)
  have w3006757 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3006759 := L0 (1) (s 6 + q) (by clear * - hs3006751; omega) (by clear * - m0 hs3006751; omega)
  have l3006760 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006763 := Wc (s 4) (s 4 + q) (by ring)
  have w3006764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l3006766 := L6 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
  have l3006767 := L6 (0) (s 4 + q - 1) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
  have A3006769 := loc2u (s 7 - q)
  have w3006770 := Wc (s 7 - q) (s 7) (by ring)
  have w3006771 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have hs3006772 : ((s 4 + 0 * K) < s 7 - q ∧ s 7 - q < (s 5 + 0 * K)) := by have hR := rU_30_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006769 (by clear * - hs3006765; omega) (by clear * - m7 m8 m9 hlast hs3006751; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 j7 p5 p7 g5 g7 w3006763 l3006766 w3006770 hR; omega); (next => clear * - j5 j7 p5 p7 g5 g7 w3006763 l3006766 w3006770 hR; omega)
  clear A3006769
  have l3006773 := L4 (0) (s 7 - q) (by clear * - hs3006765; omega) (by clear * - hs3006772; omega)
  have l3006774 := L4 (0) (s 7 - q - 1) (by clear * - hs3006765; omega) (by clear * - hs3006772; omega)
  exact sub3006775 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744 hs3006751 hs3006758 hs3006765 hs3006772

theorem sub3007053 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    (hs3006751 : s 0 - q = (s 6 - 1 * K))
    (hs3006758 : s 6 + q = (s 0 + 1 * K))
    (hs3006765 : s 4 + q = (s 7 + 0 * K))
    (hs3006991 : s 7 - q = (s 4 + 0 * K))
    (hs3006998 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)))
    (hs3007005 : s 5 + q = (s 9 + 0 * K))
    (hs3007050 : s 9 - q = (s 5 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
  have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006756 := Wc (s 6) (s 6 + q) (by ring)
  have w3006757 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3006759 := L0 (1) (s 6 + q) (by clear * - hs3006751; omega) (by clear * - m0 hs3006751; omega)
  have l3006760 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006763 := Wc (s 4) (s 4 + q) (by ring)
  have w3006764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l3006985 := L7 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - m7 hs3006765; omega)
  have l3006986 := L6 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs3006403 hs3006751; omega) (by clear * - hs3006765; omega)
  have w3006989 := Wc (s 7 - q) (s 7) (by ring)
  have w3006990 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l3006992 := L4 (0) (s 7 - q) (by clear * - hs3006765; omega) (by clear * - m4 hs3006765; omega)
  have l3006993 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs3006765; omega) (by clear * - hs3006765; omega)
  have w3006996 := Wc (s 8 - q) (s 8) (by ring)
  have w3006997 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l3006999 := L4 (0) (s 8 - q) (by clear * - hs3006998; omega) (by clear * - hs3006998; omega)
  have l3007000 := L4 (0) (s 8 - q - 1) (by clear * - hs3006998; omega) (by clear * - hs3006998; omega)
  have w3007003 := Wc (s 5) (s 5 + q) (by ring)
  have w3007004 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l3007044 := L9 (0) (s 5 + q) (by clear * - hs3007005; omega) (by clear * - m5 hs3006751; omega)
  have l3007045 := L8 (0) (s 5 + q - 1) (by clear * - hs3006998; omega) (by clear * - hs3007005; omega)
  have w3007048 := Wc (s 9 - q) (s 9) (by ring)
  have w3007049 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l3007051 := L5 (0) (s 9 - q) (by clear * - hs3007005; omega) (by clear * - m9 hlast hs3006758; omega)
  have l3007052 := L4 (0) (s 9 - q - 1) (by clear * - m8 hs3006998; omega) (by clear * - hs3007005; omega)
  have A3007054 := loc2t (s 1 + q)
  have w3007055 := Wc (s 1) (s 1 + q) (by ring)
  have w3007056 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs3007057 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007054 (by clear * - m0 hs3006403; omega) (by clear * - m1 m2 m3 hs3006765; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3006750 l3006753 w3007056 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3006750 l3006753 w3007056 hR; omega); (next => clear * - hR; omega)
  clear A3007054
  rcases hs3007057 with hs3007057 | hs3007057 | hs3007057
  ·
    have l3007058 := L4 (0) (s 1 + q) (by clear * - hs3007057; omega) (by clear * - hs3007057; omega)
    have l3007059 := L4 (0) (s 1 + q - 1) (by clear * - hs3007057; omega) (by clear * - hs3007057; omega)
    have A3007060 := loc2u (s 1 - q)
    have w3007061 := Wc (s 1 - q) (s 1) (by ring)
    have w3007062 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3007063 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - hA m5 hs3006403 hs3006758 hs3006765 hs3007057; omega
    clear A3007060
    have l3007064 := L6 (-1) (s 1 - q) (by clear * - hs3007063; omega) (by clear * - hs3007063; omega)
    have l3007065 := L6 (-1) (s 1 - q - 1) (by clear * - hs3007063; omega) (by clear * - hs3007063; omega)
    have A3007066 := loc2t (s 2 + q)
    have w3007067 := Wc (s 2) (s 2 + q) (by ring)
    have w3007068 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3007069 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007066 (by clear * - m1 hs3007057; omega) (by clear * - m2 m3 hs3006765; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j3 j5 p1 p3 p4 p5 g1 g3 g5 w3006749 l3006752 w3006764 l3006986 w3007055 l3007058 w3007067 hR; omega); (next => clear * - j1 j3 j5 p1 p3 p4 p5 g1 g3 g5 w3006749 l3006752 w3006764 l3006986 w3007055 l3007058 w3007067 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A3007066
    rcases hs3007069 with hs3007069 | hs3007069 | hs3007069
    ·
      have l3007070 := L4 (0) (s 2 + q) (by clear * - hs3007069; omega) (by clear * - hs3007069; omega)
      have l3007071 := L4 (0) (s 2 + q - 1) (by clear * - hs3007069; omega) (by clear * - hs3007069; omega)
      have A3007072 := loc2t (s 7 + q)
      have w3007073 := Wc (s 7) (s 7 + q) (by ring)
      have w3007074 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs3007075 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007072 (by clear * - hA m5 hs3006403 hs3006758 hs3006765 hs3007069; omega) (by clear * - m0 m1 m5 hs3006758 hs3006765 hs3007069; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j3 j7 p1 p3 p7 g1 g3 g7 w3006749 l3006752 w3007055 l3007058 w3007067 l3007070 w3007073 hR; omega); (next => clear * - j1 j3 j7 p1 p3 p7 g1 g3 g7 w3006749 l3006752 w3007055 l3007058 w3007067 l3007070 w3007073 hR; omega)
      clear A3007072
      have l3007076 := L2 (1) (s 7 + q) (by clear * - hs3007075; omega) (by clear * - hs3007075; omega)
      have l3007077 := L2 (1) (s 7 + q - 1) (by clear * - hs3007075; omega) (by clear * - hs3007075; omega)
      have A3007078 := loc2t (s 3 + q)
      have w3007079 := Wc (s 3) (s 3 + q) (by ring)
      have w3007080 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3007081 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_13_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007078 (by clear * - hA hs3006403 hs3006758 hs3006765 hs3007075; omega) (by clear * - m3 hs3006765; omega); rcases hR with hR | hR; (next => clear * - j1 j3 j5 p1 p4 p5 g1 g3 g5 w3006749 l3006752 w3006764 l3006986 w3007055 l3007058 w3007080 hR; omega); (next => clear * - hR; omega)
      clear A3007078
      have l3007082 := L6 (0) (s 3 + q) (by clear * - hs3007081; omega) (by clear * - hs3007081; omega)
      have l3007083 := L6 (0) (s 3 + q - 1) (by clear * - hs3007081; omega) (by clear * - hs3007081; omega)
      have A3007084 := loc2u (s 2 - q)
      have w3007085 := Wc (s 2 - q) (s 2) (by ring)
      have w3007086 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs3007087 : ((s 6 - 1 * K) < s 2 - q ∧ s 2 - q < (s 7 - 1 * K)) := by clear * - m0 m1 hs3006758 hs3007075; omega
      clear A3007084
      have l3007088 := L6 (-1) (s 2 - q) (by clear * - hs3007087; omega) (by clear * - hs3007075; omega)
      have l3007089 := L6 (-1) (s 2 - q - 1) (by clear * - hs3007087; omega) (by clear * - hs3007075; omega)
      have A3007090 := loc2u (s 5 - q)
      have w3007091 := Wc (s 5 - q) (s 5) (by ring)
      have w3007092 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      exfalso; (have hR := rU_26_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007090 (by clear * - hs3007069; omega) (by clear * - m5 hs3007081; omega); clear * - j1 j3 j5 p1 p3 p4 p5 g1 g3 g5 w3006749 l3006752 w3006764 l3006986 w3007055 l3007058 w3007091 hR; omega)
    ·
      have l3007093 := L6 (0) (s 2 + q) (by clear * - hs3007069; omega) (by clear * - m2 m3 hs3006765; omega)
      have l3007094 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs3007069; omega) (by clear * - hs3007069; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006763 w3006764 l3006985 l3006986 w3007055 l3007058; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006401 l3006738 w3007055 l3007058; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 g2 w3006401 w3006402 l3006738 l3006739 w3006764 l3006986 w3007055 l3007058 w3007067 l3007093; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007067 l3007093; omega
      have e4 : v 4 = -1 := by clear * - j2 j4 p2 g2 g4 w3006764 l3006986 w3007055 l3007058 w3007067 l3007093; omega
      have e5 : v 5 = 1 := by clear * - j5 p2 p5 g5 w3007055 l3007058 w3007068 l3007094; omega
      have e6 : v 6 = -1 := by clear * - j0 j6 k6 p2 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006986 w3007055 l3007058 w3007068 l3007094; omega
      have e7 : v 7 = -1 := by clear * - j2 j7 p2 p7 g2 g7 w3006763 l3006985 w3007055 l3007058 w3007067 l3007093; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006763 l3006985 w3006996 l3006999; omega
      have e9 : v 9 = 1 := by clear * - j1 j8 j9 p1 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006763 w3006764 l3006985 l3006986 w3007055 l3007058; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3007095 := L6 (0) (s 2 + q) (by clear * - hs3007069; omega) (by clear * - hs3007069; omega)
      have l3007096 := L6 (0) (s 2 + q - 1) (by clear * - hs3007069; omega) (by clear * - hs3007069; omega)
      have A3007097 := loc2t (s 3 + q)
      have w3007098 := Wc (s 3) (s 3 + q) (by ring)
      have w3007099 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3007100 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m2 m3 hs3006765 hs3007069; omega
      clear A3007097
      have l3007101 := L6 (0) (s 3 + q) (by clear * - hs3007100; omega) (by clear * - hs3007100; omega)
      have l3007102 := L6 (0) (s 3 + q - 1) (by clear * - hs3007100; omega) (by clear * - hs3007100; omega)
      have A3007103 := loc2u (s 5 - q)
      have w3007104 := Wc (s 5 - q) (s 5) (by ring)
      have w3007105 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs3007106 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - m5 hs3007057 hs3007069; omega
      clear A3007103
      have l3007107 := L1 (0) (s 5 - q) (by clear * - hs3007057; omega) (by clear * - hs3007106; omega)
      have l3007108 := L1 (0) (s 5 - q - 1) (by clear * - hs3007057; omega) (by clear * - hs3007106; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006763 w3006764 l3006985 l3006986 w3007055 l3007058; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006401 l3006738 w3007055 l3007058; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 g2 w3006401 w3006402 l3006738 l3006739 w3006764 l3006986 w3007055 l3007058 w3007067 l3007095; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007067 l3007095; omega
      have e4 : v 4 = -1 := by clear * - j2 j4 p2 g2 g4 w3006764 l3006986 w3007055 l3007058 w3007067 l3007095; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3007055 l3007058 w3007104 l3007107; omega
      have e6 : v 6 = -1 := by clear * - j0 j6 k6 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006986 w3007055 l3007058 w3007104 l3007107; omega
      have e7 : v 7 = -1 := by clear * - j0 j7 k7 p7 g7 w3006749 w3006750 l3006752 l3006753 w3006763 l3006985 w3007055 l3007058 w3007104 l3007107; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006763 l3006985 w3006996 l3006999; omega
      have e9 : v 9 = 1 := by clear * - j2 j8 j9 p2 p4 p8 p9 p0 g2 g8 g9 w3006402 l3006739 w3006763 w3006764 l3006985 l3006986 w3007055 l3007058 w3007067 l3007095; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
  ·
    have l3007109 := L5 (0) (s 1 + q) (by clear * - hs3007057; omega) (by clear * - m5 hs3007057; omega)
    have l3007110 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs3006403; omega) (by clear * - hs3007057; omega)
    have A3007111 := loc2t (s 3 + q)
    have w3007112 := Wc (s 3) (s 3 + q) (by ring)
    have w3007113 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3007114 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007111 (by clear * - m1 m2 hs3007057; omega) (by clear * - m3 hs3006765; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j5 k4 p4 p5 g3 g5 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3007113 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p4 p5 g3 g5 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3007113 hR; omega); (next => clear * - hR; omega)
    clear A3007111
    have l3007115 := L6 (0) (s 3 + q) (by clear * - hs3007114; omega) (by clear * - hs3007114; omega)
    have l3007116 := L6 (0) (s 3 + q - 1) (by clear * - hs3007114; omega) (by clear * - hs3007114; omega)
    have A3007117 := loc2t (s 7 + q)
    have w3007118 := Wc (s 7) (s 7 + q) (by ring)
    have w3007119 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3007120 : s 7 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_23_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007117 (by clear * - hA m5 hs3006403 hs3006751 hs3006765 hs3007057; omega) (by clear * - m7 m8 m9 hlast hs3006403; omega); rcases hR with hR | hR | hR | hR | hR | hR; (next => clear * - j1 j7 p1 p7 g1 g7 w3006749 l3006752 w3007118 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3006749 l3006752 w3007118 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 p7 g3 g7 w3007113 l3007116 w3007118 hR; omega); (next => clear * - j3 j7 p7 g3 g7 w3007113 l3007116 w3007118 hR; omega)
    clear A3007117
    rcases hs3007120 with hs3007120 | hs3007120
    ·
      have l3007121 := L2 (1) (s 7 + q) (by clear * - hs3007120; omega) (by clear * - m2 hs3007120; omega)
      have l3007122 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs3007120; omega) (by clear * - hs3007120; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p3 p4 p7 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 w3007113 l3007116 w3007118 w3007119 l3007121 l3007122; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w3006749 l3006752 w3007119 l3007122; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p3 p7 g2 w3007113 l3007116 w3007119 l3007122; omega
      have e3 : v 3 = 1 := by clear * - j3 p4 g3 w3006764 l3006986 w3007113 l3007116; omega
      have e4 : v 4 = -1 := by clear * - j4 j8 p3 p8 g4 g8 w3006764 l3006986 w3006996 l3006999 w3007113 l3007116 w3007118 l3007121; omega
      have e5 : v 5 = 1 := by clear * - j5 j8 p3 p5 p7 p8 g5 g8 w3006996 l3006999 w3007055 l3007109 w3007113 l3007116 w3007118 w3007119 l3007121 l3007122; omega
      have e6 : v 6 = -1 := by clear * - j6 p6 p7 g6 w3007055 l3007109 w3007119 l3007122; omega
      have e7 : v 7 = -1 := by clear * - j7 p3 p7 g7 w3007113 l3007116 w3007118 l3007121; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006763 l3006985 w3006996 l3006999; omega
      have e9 : v 9 = 1 := by clear * - j8 j9 p3 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006764 l3006986 w3007113 l3007116 w3007118 l3007121; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3007123 := L2 (1) (s 7 + q) (by clear * - hs3007120; omega) (by clear * - hs3007120; omega)
      have l3007124 := L2 (1) (s 7 + q - 1) (by clear * - hs3007120; omega) (by clear * - hs3007120; omega)
      have A3007125 := loc2t (s 2 + q)
      have w3007126 := Wc (s 2) (s 2 + q) (by ring)
      have w3007127 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3007128 : s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007125 (by clear * - m1 hs3007057; omega) (by clear * - hq1 hs3007120; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3007126 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A3007125
      rcases hs3007128 with hs3007128 | hs3007128
      ·
        have l3007129 := L6 (0) (s 2 + q) (by clear * - hs3007128; omega) (by clear * - hq1 hs3007120; omega)
        have l3007130 := L5 (0) (s 2 + q - 1) (by clear * - m1 hs3007057; omega) (by clear * - hs3007128; omega)
        have A3007131 := loc2u (s 1 - q)
        have w3007132 := Wc (s 1 - q) (s 1) (by ring)
        have w3007133 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs3007134 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 m1 hs3006751 hs3007120; omega
        clear A3007131
        have l3007135 := L6 (-1) (s 1 - q) (by clear * - hs3007134; omega) (by clear * - hs3007134; omega)
        have l3007136 := L6 (-1) (s 1 - q - 1) (by clear * - hs3007134; omega) (by clear * - hs3007134; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p3 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 w3007113 l3007116 w3007118 l3007123 w3007132 l3007135; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006749 l3006752 w3007132 l3007135; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w3007113 l3007116 w3007132 l3007135; omega
        have e3 : v 3 = 1 := by clear * - j3 p4 g3 w3006764 l3006986 w3007113 l3007116; omega
        have e4 : v 4 = -1 := by clear * - j4 j8 p3 p8 g4 g8 w3006764 l3006986 w3006996 l3006999 w3007113 l3007116 w3007118 l3007123; omega
        have e5 : v 5 = 1 := by clear * - j5 j8 p3 p5 p8 g5 g8 w3006996 l3006999 w3007055 l3007109 w3007113 l3007116 w3007118 l3007123 w3007132 l3007135; omega
        have e6 : v 6 = -1 := by clear * - j6 p6 g6 w3007055 l3007109 w3007132 l3007135; omega
        have e7 : v 7 = -1 := by clear * - j7 p3 p7 g7 w3007113 l3007116 w3007118 l3007123; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006763 l3006985 w3006996 l3006999; omega
        have e9 : v 9 = 1 := by clear * - j8 j9 p3 p8 p9 p0 g8 g9 w3006750 l3006753 w3007055 l3007109 w3007113 l3007116 w3007118 l3007123 w3007132 l3007135; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007137 := L6 (0) (s 2 + q) (by clear * - hs3007128; omega) (by clear * - hs3007128; omega)
        have l3007138 := L6 (0) (s 2 + q - 1) (by clear * - hs3007128; omega) (by clear * - hs3007128; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p2 p3 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 w3007113 l3007116 w3007118 l3007123 w3007127 l3007138; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006749 l3006752 w3007127 l3007138; omega
        have e2 : v 2 = -1 := by clear * - j2 p3 g2 w3007113 l3007116 w3007127 l3007138; omega
        have e3 : v 3 = 1 := by clear * - j3 p4 g3 w3006764 l3006986 w3007113 l3007116; omega
        have e4 : v 4 = -1 := by clear * - j4 j8 p3 p8 g4 g8 w3006764 l3006986 w3006996 l3006999 w3007113 l3007116 w3007118 l3007123; omega
        have e5 : v 5 = 1 := by clear * - j5 j8 p2 p3 p5 p8 g5 g8 w3006996 l3006999 w3007055 l3007109 w3007113 l3007116 w3007118 l3007123 w3007127 l3007138; omega
        have e6 : v 6 = -1 := by clear * - j6 p2 p6 g6 w3007055 l3007109 w3007127 l3007138; omega
        have e7 : v 7 = -1 := by clear * - j7 p3 p7 g7 w3007113 l3007116 w3007118 l3007123; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006763 l3006985 w3006996 l3006999; omega
        have e9 : v 9 = 1 := by clear * - j8 j9 p3 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006764 l3006986 w3007113 l3007116 w3007118 l3007123; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
  ·
    have l3007139 := L6 (0) (s 1 + q) (by clear * - hs3007057; omega) (by clear * - hs3007057; omega)
    have l3007140 := L6 (0) (s 1 + q - 1) (by clear * - hs3007057; omega) (by clear * - hs3007057; omega)
    have A3007141 := loc2t (s 2 + q)
    have w3007142 := Wc (s 2) (s 2 + q) (by ring)
    have w3007143 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3007144 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 hs3006765 hs3007057; omega
    clear A3007141
    have l3007145 := L6 (0) (s 2 + q) (by clear * - hs3007144; omega) (by clear * - hs3007144; omega)
    have l3007146 := L6 (0) (s 2 + q - 1) (by clear * - hs3007144; omega) (by clear * - hs3007144; omega)
    have A3007147 := loc2t (s 3 + q)
    have w3007148 := Wc (s 3) (s 3 + q) (by ring)
    have w3007149 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3007150 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 hs3006765 hs3007057; omega
    clear A3007147
    have l3007151 := L6 (0) (s 3 + q) (by clear * - hs3007150; omega) (by clear * - hs3007150; omega)
    have l3007152 := L6 (0) (s 3 + q - 1) (by clear * - hs3007150; omega) (by clear * - hs3007150; omega)
    have A3007153 := loc2u (s 5 - q)
    have w3007154 := Wc (s 5 - q) (s 5) (by ring)
    have w3007155 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007153 (by clear * - hs3006403 hs3006998; omega) (by clear * - m5 hs3007057; omega); clear * - j0 j1 j3 j4 j5 k4 p1 p3 p4 p5 g1 g3 g5 w3006750 l3006753 w3007055 l3007139 w3007142 l3007145 w3007154 hR; omega)

theorem sub3007046 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    (hs3006751 : s 0 - q = (s 6 - 1 * K))
    (hs3006758 : s 6 + q = (s 0 + 1 * K))
    (hs3006765 : s 4 + q = (s 7 + 0 * K))
    (hs3006991 : s 7 - q = (s 4 + 0 * K))
    (hs3006998 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)))
    (hs3007005 : s 5 + q = (s 9 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
  have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006756 := Wc (s 6) (s 6 + q) (by ring)
  have w3006757 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3006759 := L0 (1) (s 6 + q) (by clear * - hs3006751; omega) (by clear * - m0 hs3006751; omega)
  have l3006760 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006763 := Wc (s 4) (s 4 + q) (by ring)
  have w3006764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l3006985 := L7 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - m7 hs3006765; omega)
  have l3006986 := L6 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs3006403 hs3006751; omega) (by clear * - hs3006765; omega)
  have w3006989 := Wc (s 7 - q) (s 7) (by ring)
  have w3006990 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l3006992 := L4 (0) (s 7 - q) (by clear * - hs3006765; omega) (by clear * - m4 hs3006765; omega)
  have l3006993 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs3006765; omega) (by clear * - hs3006765; omega)
  have w3006996 := Wc (s 8 - q) (s 8) (by ring)
  have w3006997 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l3006999 := L4 (0) (s 8 - q) (by clear * - hs3006998; omega) (by clear * - hs3006998; omega)
  have l3007000 := L4 (0) (s 8 - q - 1) (by clear * - hs3006998; omega) (by clear * - hs3006998; omega)
  have w3007003 := Wc (s 5) (s 5 + q) (by ring)
  have w3007004 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l3007044 := L9 (0) (s 5 + q) (by clear * - hs3007005; omega) (by clear * - m5 hs3006751; omega)
  have l3007045 := L8 (0) (s 5 + q - 1) (by clear * - hs3006998; omega) (by clear * - hs3007005; omega)
  have A3007047 := loc2u (s 9 - q)
  have w3007048 := Wc (s 9 - q) (s 9) (by ring)
  have w3007049 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have hs3007050 : s 9 - q = (s 5 + 0 * K) := by clear * - hs3007005; omega
  clear A3007047
  have l3007051 := L5 (0) (s 9 - q) (by clear * - hs3007005; omega) (by clear * - m9 hlast hs3006758; omega)
  have l3007052 := L4 (0) (s 9 - q - 1) (by clear * - m8 hs3006998; omega) (by clear * - hs3007005; omega)
  exact sub3007053 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744 hs3006751 hs3006758 hs3006765 hs3006991 hs3006998 hs3007005 hs3007050

theorem sub3007001 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    (hs3006751 : s 0 - q = (s 6 - 1 * K))
    (hs3006758 : s 6 + q = (s 0 + 1 * K))
    (hs3006765 : s 4 + q = (s 7 + 0 * K))
    (hs3006991 : s 7 - q = (s 4 + 0 * K))
    (hs3006998 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
  have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006756 := Wc (s 6) (s 6 + q) (by ring)
  have w3006757 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3006759 := L0 (1) (s 6 + q) (by clear * - hs3006751; omega) (by clear * - m0 hs3006751; omega)
  have l3006760 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006763 := Wc (s 4) (s 4 + q) (by ring)
  have w3006764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l3006985 := L7 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - m7 hs3006765; omega)
  have l3006986 := L6 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs3006403 hs3006751; omega) (by clear * - hs3006765; omega)
  have w3006989 := Wc (s 7 - q) (s 7) (by ring)
  have w3006990 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l3006992 := L4 (0) (s 7 - q) (by clear * - hs3006765; omega) (by clear * - m4 hs3006765; omega)
  have l3006993 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs3006765; omega) (by clear * - hs3006765; omega)
  have w3006996 := Wc (s 8 - q) (s 8) (by ring)
  have w3006997 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l3006999 := L4 (0) (s 8 - q) (by clear * - hs3006998; omega) (by clear * - hs3006998; omega)
  have l3007000 := L4 (0) (s 8 - q - 1) (by clear * - hs3006998; omega) (by clear * - hs3006998; omega)
  have A3007002 := loc2t (s 5 + q)
  have w3007003 := Wc (s 5) (s 5 + q) (by ring)
  have w3007004 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs3007005 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007002 (by clear * - hs3006998; omega) (by clear * - m5 hs3006751; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p5 p8 p9 g8 g9 w3006763 l3006985 w3007004 hR; omega)
  clear A3007002
  rcases hs3007005 with hs3007005 | hs3007005
  ·
    have l3007006 := L8 (0) (s 5 + q) (by clear * - hs3006998; omega) (by clear * - hs3007005; omega)
    have l3007007 := L8 (0) (s 5 + q - 1) (by clear * - hs3006998; omega) (by clear * - hs3007005; omega)
    have A3007008 := loc2t (s 2 + q)
    have w3007009 := Wc (s 2) (s 2 + q) (by ring)
    have w3007010 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3007011 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007008 (by clear * - m0 m1 hs3006403; omega) (by clear * - m2 m3 hs3006765; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 p5 g2 g5 w3007009 w3007010 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3007009 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A3007008
    rcases hs3007011 with hs3007011 | hs3007011 | hs3007011
    ·
      have l3007012 := L4 (0) (s 2 + q) (by clear * - hs3007011; omega) (by clear * - hs3007011; omega)
      have l3007013 := L4 (0) (s 2 + q - 1) (by clear * - hs3007011; omega) (by clear * - hs3007011; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p2 p4 p5 p9 p0 g1 g5 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 w3007003 l3007006 w3007010 l3007013; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006401 l3006738 w3007010 l3007013; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w3007009 w3007010 l3007012 l3007013; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3006996 l3006999 w3007003 l3007006 w3007009 l3007012; omega
      have e4 : v 4 = -1 := by clear * - j0 j4 k4 g4 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3006996 l3006999 w3007003 l3007006; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006996 l3006999 w3007003 l3007006; omega
      have e6 : v 6 = -1 := by clear * - j0 j6 k6 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006986 w3006996 l3006999 w3007003 l3007006; omega
      have e7 : v 7 = -1 := by clear * - j0 j7 k7 p7 g7 w3006749 w3006750 l3006752 l3006753 w3006763 l3006985 w3006996 l3006999 w3007003 l3007006; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006763 l3006985 w3006996 l3006999; omega
      have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3007003 l3007006; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3007014 := L6 (0) (s 2 + q) (by clear * - hs3007011; omega) (by clear * - m2 m3 hs3006765; omega)
      have l3007015 := L5 (0) (s 2 + q - 1) (by clear * - m9 hlast hs3006751 hs3007005 hs3007011; omega) (by clear * - hs3007011; omega)
      have A3007016 := loc2t (s 1 + q)
      have w3007017 := Wc (s 1) (s 1 + q) (by ring)
      have w3007018 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3007019 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007016 (by clear * - m0 hs3006403; omega) (by clear * - m1 hs3007011; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3006750 l3006753 w3007018 hR; omega)
      clear A3007016
      rcases hs3007019 with hs3007019 | hs3007019
      ·
        have l3007020 := L4 (0) (s 1 + q) (by clear * - hs3007019; omega) (by clear * - hs3007019; omega)
        have l3007021 := L4 (0) (s 1 + q - 1) (by clear * - hs3007019; omega) (by clear * - hs3007019; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j9 p1 p2 p4 p5 p9 p0 g1 g2 g5 g9 w3006401 w3006402 l3006738 l3006739 w3006764 l3006986 w3007003 l3007006 w3007009 l3007014 w3007017 l3007020; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006401 l3006738 w3007017 l3007020; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 g2 w3006401 w3006402 l3006738 l3006739 w3006764 l3006986 w3007009 l3007014 w3007017 l3007020; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007009 l3007014; omega
        have e4 : v 4 = -1 := by clear * - j0 j4 k4 g4 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3006996 l3006999 w3007003 l3007006; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006996 l3006999 w3007003 l3007006; omega
        have e6 : v 6 = -1 := by clear * - j0 j6 k6 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006986 w3006996 l3006999 w3007003 l3007006; omega
        have e7 : v 7 = -1 := by clear * - j0 j7 k7 p7 g7 w3006749 w3006750 l3006752 l3006753 w3006763 l3006985 w3006996 l3006999 w3007003 l3007006; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006763 l3006985 w3006996 l3006999; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3007003 l3007006; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007022 := L5 (0) (s 1 + q) (by clear * - hs3007019; omega) (by clear * - m1 hs3007011; omega)
        have l3007023 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs3006403; omega) (by clear * - hs3007019; omega)
        have A3007024 := loc2t (s 3 + q)
        have w3007025 := Wc (s 3) (s 3 + q) (by ring)
        have w3007026 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs3007027 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m2 m3 hs3006765 hs3007011; omega
        clear A3007024
        have l3007028 := L6 (0) (s 3 + q) (by clear * - hs3007027; omega) (by clear * - hs3007027; omega)
        have l3007029 := L6 (0) (s 3 + q - 1) (by clear * - hs3007027; omega) (by clear * - hs3007027; omega)
        have A3007030 := loc2t (s 7 + q)
        have w3007031 := Wc (s 7) (s 7 + q) (by ring)
        have w3007032 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs3007033 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007030 (by clear * - hA m9 hlast hs3006403 hs3006765 hs3007005 hs3007019; omega) (by clear * - m7 m9 hlast hs3006403 hs3007005; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j7 p2 p7 g2 g7 w3007009 l3007014 w3007031 hR; omega); (next => clear * - hB hs3006403 hs3006751 hs3006765 hs3007011 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3007031 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3007031 hR; omega)
        clear A3007030
        have l3007034 := L2 (1) (s 7 + q) (by clear * - hs3007033; omega) (by clear * - hs3007033; omega)
        have l3007035 := L2 (1) (s 7 + q - 1) (by clear * - hs3007033; omega) (by clear * - hs3007033; omega)
        have A3007036 := loc2u (s 1 - q)
        have w3007037 := Wc (s 1 - q) (s 1) (by ring)
        have w3007038 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs3007039 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 m1 hs3006758 hs3007033; omega
        clear A3007036
        have l3007040 := L6 (-1) (s 1 - q) (by clear * - hs3007039; omega) (by clear * - hs3007039; omega)
        have l3007041 := L6 (-1) (s 1 - q - 1) (by clear * - hs3007039; omega) (by clear * - hs3007039; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j6 j9 p1 p4 p6 p9 p0 g1 g6 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 w3007003 l3007006 w3007037 l3007040; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006749 l3006752 w3007037 l3007040; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w3007009 l3007014 w3007037 l3007040; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007009 l3007014; omega
        have e4 : v 4 = -1 := by clear * - j0 j4 k4 g4 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3006996 l3006999 w3007003 l3007006; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006996 l3006999 w3007003 l3007006; omega
        have e6 : v 6 = -1 := by clear * - j0 j6 k6 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006986 w3006996 l3006999 w3007003 l3007006; omega
        have e7 : v 7 = -1 := by clear * - j0 j7 k7 p7 g7 w3006749 w3006750 l3006752 l3006753 w3006763 l3006985 w3006996 l3006999 w3007003 l3007006; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006763 l3006985 w3006996 l3006999; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3007003 l3007006; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3007042 := L6 (0) (s 2 + q) (by clear * - hs3007011; omega) (by clear * - hs3007011; omega)
      have l3007043 := L6 (0) (s 2 + q - 1) (by clear * - hs3007011; omega) (by clear * - hs3007011; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j6 j9 p1 p2 p4 p6 p9 p0 g1 g6 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 w3007003 l3007006 w3007010 l3007043; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006749 l3006752 w3007010 l3007043; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w3007009 w3007010 l3007042 l3007043; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007009 l3007042; omega
      have e4 : v 4 = -1 := by clear * - j0 j4 k4 g4 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3006996 l3006999 w3007003 l3007006; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006996 l3006999 w3007003 l3007006; omega
      have e6 : v 6 = -1 := by clear * - j0 j6 k6 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006986 w3006996 l3006999 w3007003 l3007006; omega
      have e7 : v 7 = -1 := by clear * - j0 j7 k7 p7 g7 w3006749 w3006750 l3006752 l3006753 w3006763 l3006985 w3006996 l3006999 w3007003 l3007006; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006763 l3006985 w3006996 l3006999; omega
      have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3007003 l3007006; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
  ·
    have l3007044 := L9 (0) (s 5 + q) (by clear * - hs3007005; omega) (by clear * - m5 hs3006751; omega)
    have l3007045 := L8 (0) (s 5 + q - 1) (by clear * - hs3006998; omega) (by clear * - hs3007005; omega)
    exact sub3007046 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744 hs3006751 hs3006758 hs3006765 hs3006991 hs3006998 hs3007005

theorem sub3006994 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    (hs3006751 : s 0 - q = (s 6 - 1 * K))
    (hs3006758 : s 6 + q = (s 0 + 1 * K))
    (hs3006765 : s 4 + q = (s 7 + 0 * K))
    (hs3006991 : s 7 - q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
  have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006756 := Wc (s 6) (s 6 + q) (by ring)
  have w3006757 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3006759 := L0 (1) (s 6 + q) (by clear * - hs3006751; omega) (by clear * - m0 hs3006751; omega)
  have l3006760 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006763 := Wc (s 4) (s 4 + q) (by ring)
  have w3006764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l3006985 := L7 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - m7 hs3006765; omega)
  have l3006986 := L6 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs3006403 hs3006751; omega) (by clear * - hs3006765; omega)
  have w3006989 := Wc (s 7 - q) (s 7) (by ring)
  have w3006990 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l3006992 := L4 (0) (s 7 - q) (by clear * - hs3006765; omega) (by clear * - m4 hs3006765; omega)
  have l3006993 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs3006765; omega) (by clear * - hs3006765; omega)
  have A3006995 := loc2u (s 8 - q)
  have w3006996 := Wc (s 8 - q) (s 8) (by ring)
  have w3006997 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have hs3006998 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)) ∨ s 8 - q = (s 5 + 0 * K) := by have hR := rU_30_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006995 (by clear * - m7 hs3006765; omega) (by clear * - m8 m9 hlast hs3006758; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j7 k2 k4 p1 p2 p3 p4 p5 p7 p8 g1 g3 g5 g7 w3006749 w3006750 l3006752 l3006753 w3006997 hR; omega)
  clear A3006995
  rcases hs3006998 with hs3006998 | hs3006998
  ·
    have l3006999 := L4 (0) (s 8 - q) (by clear * - hs3006998; omega) (by clear * - hs3006998; omega)
    have l3007000 := L4 (0) (s 8 - q - 1) (by clear * - hs3006998; omega) (by clear * - hs3006998; omega)
    exact sub3007001 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744 hs3006751 hs3006758 hs3006765 hs3006991 hs3006998
  ·
    have l3007156 := L5 (0) (s 8 - q) (by clear * - hs3006998; omega) (by clear * - m8 m9 hlast hs3006758; omega)
    have l3007157 := L4 (0) (s 8 - q - 1) (by clear * - m7 hs3006765; omega) (by clear * - hs3006998; omega)
    have A3007158 := loc2t (s 5 + q)
    have w3007159 := Wc (s 5) (s 5 + q) (by ring)
    have w3007160 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3007161 : s 5 + q = (s 8 + 0 * K) := by clear * - hs3006998; omega
    clear A3007158
    have l3007162 := L8 (0) (s 5 + q) (by clear * - hs3006998; omega) (by clear * - m8 hs3006998; omega)
    have l3007163 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs3006765; omega) (by clear * - hs3006998; omega)
    have A3007164 := loc2u (s 9 - q)
    have w3007165 := Wc (s 9 - q) (s 9) (by ring)
    have w3007166 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs3007167 : ((s 5 + 0 * K) < s 9 - q ∧ s 9 - q < (s 6 + 0 * K)) := by clear * - m8 m9 hlast hs3006751 hs3006998; omega
    clear A3007164
    have l3007168 := L5 (0) (s 9 - q) (by clear * - hs3007167; omega) (by clear * - hs3007167; omega)
    have l3007169 := L5 (0) (s 9 - q - 1) (by clear * - hs3007167; omega) (by clear * - hs3007167; omega)
    have A3007170 := loc2t (s 2 + q)
    have w3007171 := Wc (s 2) (s 2 + q) (by ring)
    have w3007172 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3007173 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007170 (by clear * - m0 m1 hs3006403; omega) (by clear * - m2 m3 hs3006765; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 p5 g2 g5 w3007171 w3007172 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3007171 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A3007170
    rcases hs3007173 with hs3007173 | hs3007173 | hs3007173
    ·
      have l3007174 := L4 (0) (s 2 + q) (by clear * - hs3007173; omega) (by clear * - hs3007173; omega)
      have l3007175 := L4 (0) (s 2 + q - 1) (by clear * - hs3007173; omega) (by clear * - hs3007173; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p2 p4 p5 p9 p0 g1 g5 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 w3006996 l3007156 w3007172 l3007175; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006401 l3006738 w3007172 l3007175; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w3007171 w3007172 l3007174 l3007175; omega
      have e3 : v 3 = 1 := by clear * - j1 j3 p1 p2 p3 p4 g1 g3 w3006749 l3006752 w3006764 l3006986 w3007171 w3007172 l3007174 l3007175; omega
      have e4 : v 4 = -1 := by clear * - j1 j4 p1 p2 g1 g4 w3006749 l3006752 w3006764 l3006986 w3007172 l3007175; omega
      have e5 : v 5 = 1 := by clear * - j1 j5 j9 p1 p2 p4 p5 p9 p0 g1 g5 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 w3006996 l3007156 w3007172 l3007175; omega
      have e6 : v 6 = -1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w3006402 l3006739 w3006764 l3006986 w3006996 l3007156; omega
      have e7 : v 7 = -1 := by clear * - j1 j7 p1 p2 p7 g1 g7 w3006749 l3006752 w3006763 l3006985 w3007172 l3007175; omega
      have e8 : v 8 = 1 := by clear * - j1 j8 j9 p1 p2 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006763 w3006764 l3006985 l3006986 w3007172 l3007175; omega
      have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3006996 l3007156; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3007176 := L6 (0) (s 2 + q) (by clear * - hs3007173; omega) (by clear * - m2 m3 hs3006765; omega)
      have l3007177 := L5 (0) (s 2 + q - 1) (by clear * - hs3007167 hs3007173; omega) (by clear * - hs3007173; omega)
      have A3007178 := loc2t (s 1 + q)
      have w3007179 := Wc (s 1) (s 1 + q) (by ring)
      have w3007180 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3007181 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007178 (by clear * - m0 hs3006403; omega) (by clear * - m1 hs3007173; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3006750 l3006753 w3007180 hR; omega)
      clear A3007178
      rcases hs3007181 with hs3007181 | hs3007181
      ·
        have l3007182 := L4 (0) (s 1 + q) (by clear * - hs3007181; omega) (by clear * - hs3007181; omega)
        have l3007183 := L4 (0) (s 1 + q - 1) (by clear * - hs3007181; omega) (by clear * - hs3007181; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006763 w3006764 l3006985 l3006986 w3007179 l3007182; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006401 l3006738 w3007179 l3007182; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 g2 w3006401 w3006402 l3006738 l3006739 w3006764 l3006986 w3007171 l3007176 w3007179 l3007182; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007171 l3007176; omega
        have e4 : v 4 = -1 := by clear * - j2 j4 p2 g2 g4 w3006764 l3006986 w3007171 l3007176 w3007179 l3007182; omega
        have e5 : v 5 = 1 := by clear * - j5 p2 p5 g5 w3007172 l3007177 w3007179 l3007182; omega
        have e6 : v 6 = -1 := by clear * - j0 j6 k6 p2 p4 p6 g6 w3006401 w3006402 l3006738 l3006739 w3006764 l3006986 w3007172 l3007177 w3007179 l3007182; omega
        have e7 : v 7 = -1 := by clear * - j2 j7 p2 p7 g2 g7 w3006763 l3006985 w3007171 l3007176 w3007179 l3007182; omega
        have e8 : v 8 = 1 := by clear * - j1 j8 j9 p1 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006763 w3006764 l3006985 l3006986 w3007179 l3007182; omega
        have e9 : v 9 = 1 := by clear * - j1 j8 j9 p1 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006763 w3006764 l3006985 l3006986 w3007179 l3007182; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007184 := L5 (0) (s 1 + q) (by clear * - hs3007181; omega) (by clear * - m1 hs3007173; omega)
        have l3007185 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs3006403; omega) (by clear * - hs3007181; omega)
        have A3007186 := loc2t (s 3 + q)
        have w3007187 := Wc (s 3) (s 3 + q) (by ring)
        have w3007188 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs3007189 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m2 m3 hs3006765 hs3007173; omega
        clear A3007186
        have l3007190 := L6 (0) (s 3 + q) (by clear * - hs3007189; omega) (by clear * - hs3007189; omega)
        have l3007191 := L6 (0) (s 3 + q - 1) (by clear * - hs3007189; omega) (by clear * - hs3007189; omega)
        have A3007192 := loc2t (s 7 + q)
        have w3007193 := Wc (s 7) (s 7 + q) (by ring)
        have w3007194 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs3007195 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007192 (by clear * - hA m9 hlast hs3006403 hs3006765 hs3007167 hs3007181; omega) (by clear * - m7 m8 m9 hlast hs3006403; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j7 p2 p7 g2 g7 w3007171 l3007176 w3007193 hR; omega); (next => clear * - hB hs3006403 hs3006758 hs3006765 hs3007173 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3007193 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3007193 hR; omega)
        clear A3007192
        have l3007196 := L2 (1) (s 7 + q) (by clear * - hs3007195; omega) (by clear * - hs3007195; omega)
        have l3007197 := L2 (1) (s 7 + q - 1) (by clear * - hs3007195; omega) (by clear * - hs3007195; omega)
        have A3007198 := loc2u (s 1 - q)
        have w3007199 := Wc (s 1 - q) (s 1) (by ring)
        have w3007200 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs3007201 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m1 m4 hs3006403 hs3006751 hs3007181 hs3007195; omega
        clear A3007198
        have l3007202 := L6 (-1) (s 1 - q) (by clear * - hs3007201; omega) (by clear * - hs3007201; omega)
        have l3007203 := L6 (-1) (s 1 - q - 1) (by clear * - hs3007201; omega) (by clear * - hs3007201; omega)
        rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - j0 k4 p4 g4 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986; omega) with h3007204 | h3007204
        ·
          have e0 : v 0 = -2 := by clear * - j0 k4 p4 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 h3007204; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006749 l3006752 w3007199 l3007202; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w3007171 l3007176 w3007199 l3007202; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007171 l3007176; omega
          have e4 : v 4 = -2 := by clear * - h3007204; omega
          have e5 : v 5 = 2 := by clear * - j0 j4 j5 j9 k4 p4 p5 p9 p0 g9 w3006402 l3006739 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3006996 l3007156 h3007204; omega
          have e6 : v 6 = -1 := by clear * - j6 p2 p6 g6 w3007172 l3007177 w3007199 l3007202; omega
          have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3007171 l3007176 w3007193 l3007196; omega
          have e8 : v 8 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006764 l3006986 w3007171 l3007176 w3007193 l3007196; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3006996 l3007156; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T4
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 w3007171 l3007176 w3007193 l3007196 w3007199 l3007202; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006749 l3006752 w3007199 l3007202; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w3007171 l3007176 w3007199 l3007202; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007171 l3007176; omega
          have e4 : v 4 = -1 := by clear * - h3007204; omega
          have e5 : v 5 = 1 := by clear * - j3 j4 j5 p2 p3 p4 p5 g3 g5 w3007171 w3007172 l3007176 l3007177 w3007199 l3007202 h3007204; omega
          have e6 : v 6 = -1 := by clear * - j6 p2 p6 g6 w3007172 l3007177 w3007199 l3007202; omega
          have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3007171 l3007176 w3007193 l3007196; omega
          have e8 : v 8 = 1 := by clear * - j4 j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 l3006985 h3007204; omega
          have e9 : v 9 = 1 := by clear * - j4 j5 j9 p4 p5 p9 p0 g5 g9 w3006402 l3006739 w3006996 l3007156 h3007204; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3007205 := L6 (0) (s 2 + q) (by clear * - hs3007173; omega) (by clear * - hs3007173; omega)
      have l3007206 := L6 (0) (s 2 + q - 1) (by clear * - hs3007173; omega) (by clear * - hs3007173; omega)
      have A3007207 := loc2t (s 3 + q)
      have w3007208 := Wc (s 3) (s 3 + q) (by ring)
      have w3007209 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3007210 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m2 m3 hs3006765 hs3007173; omega
      clear A3007207
      have l3007211 := L6 (0) (s 3 + q) (by clear * - hs3007210; omega) (by clear * - hs3007210; omega)
      have l3007212 := L6 (0) (s 3 + q - 1) (by clear * - hs3007210; omega) (by clear * - hs3007210; omega)
      have A3007213 := loc2t (s 7 + q)
      have w3007214 := Wc (s 7) (s 7 + q) (by ring)
      have w3007215 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs3007216 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007213 (by clear * - m6 hs3006751; omega) (by clear * - m7 m8 m9 hlast hs3006403; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3006749 l3006752 w3007214 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3006749 l3006752 w3007214 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w3007171 l3007205 w3007214 hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w3007171 l3007205 w3007214 hR; omega)
      clear A3007213
      rcases hs3007216 with hs3007216 | hs3007216 | hs3007216
      ·
        have l3007217 := L0 (1) (s 7 + q) (by clear * - hs3007216; omega) (by clear * - hs3007216; omega)
        have l3007218 := L0 (1) (s 7 + q - 1) (by clear * - hs3007216; omega) (by clear * - hs3007216; omega)
        rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - j0 k4 p4 g4 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986; omega) with h3007219 | h3007219
        ·
          have e0 : v 0 = -2 := by clear * - j0 k4 p4 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 h3007219; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006749 l3006752 w3007172 l3007206; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w3007171 w3007172 l3007205 l3007206; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007171 l3007205; omega
          have e4 : v 4 = -2 := by clear * - h3007219; omega
          have e5 : v 5 = 2 := by clear * - j0 j4 j5 j9 k4 p4 p5 p9 p0 g9 w3006402 l3006739 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3006996 l3007156 h3007219; omega
          have e6 : v 6 = -1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w3006402 l3006739 w3006764 l3006986 w3006996 l3007156; omega
          have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006749 l3006752 w3007214 l3007217; omega
          have e8 : v 8 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 w3007214 l3007217; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3006996 l3007156; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T4
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j3 j4 j5 j9 p1 p2 p3 p4 p5 p9 p0 g1 g3 g5 g9 w3006401 w3006402 l3006738 l3006739 w3006996 l3007156 w3007171 w3007172 l3007205 l3007206 h3007219; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006749 l3006752 w3007172 l3007206; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w3007171 w3007172 l3007205 l3007206; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007171 l3007205; omega
          have e4 : v 4 = -1 := by clear * - h3007219; omega
          have e5 : v 5 = 1 := by clear * - j4 j5 j9 p4 p5 p9 p0 g5 g9 w3006402 l3006739 w3006996 l3007156 h3007219; omega
          have e6 : v 6 = -1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w3006402 l3006739 w3006764 l3006986 w3006996 l3007156; omega
          have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006749 l3006752 w3007214 l3007217; omega
          have e8 : v 8 = 1 := by clear * - j4 j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 l3006985 h3007219; omega
          have e9 : v 9 = 1 := by clear * - j4 j5 j9 p4 p5 p9 p0 g5 g9 w3006402 l3006739 w3006996 l3007156 h3007219; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007220 := L2 (1) (s 7 + q) (by clear * - hs3007216; omega) (by clear * - m2 hs3007216; omega)
        have l3007221 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs3007216; omega) (by clear * - hs3007216; omega)
        rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - j0 k4 p4 g4 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986; omega) with h3007222 | h3007222
        ·
          have e0 : v 0 = -2 := by clear * - j0 k4 p4 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 h3007222; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006749 l3006752 w3007172 l3007206; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w3007171 w3007172 l3007205 l3007206; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007171 l3007205; omega
          have e4 : v 4 = -2 := by clear * - h3007222; omega
          have e5 : v 5 = 2 := by clear * - j0 j4 j5 j9 k4 p4 p5 p9 p0 g9 w3006402 l3006739 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3006996 l3007156 h3007222; omega
          have e6 : v 6 = -1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w3006402 l3006739 w3006764 l3006986 w3006996 l3007156; omega
          have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3007171 l3007205 w3007214 l3007220; omega
          have e8 : v 8 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006764 l3006986 w3007171 l3007205 w3007214 l3007220; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3006996 l3007156; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T4
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p2 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 w3007171 w3007172 l3007205 l3007206 w3007214 l3007220; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006749 l3006752 w3007172 l3007206; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w3007171 w3007172 l3007205 l3007206; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007171 l3007205; omega
          have e4 : v 4 = -1 := by clear * - h3007222; omega
          have e5 : v 5 = 1 := by clear * - j4 j5 j9 p4 p5 p9 p0 g5 g9 w3006402 l3006739 w3006996 l3007156 h3007222; omega
          have e6 : v 6 = -1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w3006402 l3006739 w3006764 l3006986 w3006996 l3007156; omega
          have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3007171 l3007205 w3007214 l3007220; omega
          have e8 : v 8 = 1 := by clear * - j4 j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 l3006985 h3007222; omega
          have e9 : v 9 = 1 := by clear * - j4 j5 j9 p4 p5 p9 p0 g5 g9 w3006402 l3006739 w3006996 l3007156 h3007222; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007223 := L2 (1) (s 7 + q) (by clear * - hs3007216; omega) (by clear * - hs3007216; omega)
        have l3007224 := L2 (1) (s 7 + q - 1) (by clear * - hs3007216; omega) (by clear * - hs3007216; omega)
        rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - j0 k4 p4 g4 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986; omega) with h3007225 | h3007225
        ·
          have e0 : v 0 = -2 := by clear * - j0 k4 p4 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 h3007225; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006749 l3006752 w3007172 l3007206; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w3007171 w3007172 l3007205 l3007206; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007171 l3007205; omega
          have e4 : v 4 = -2 := by clear * - h3007225; omega
          have e5 : v 5 = 2 := by clear * - j0 j4 j5 j9 k4 p4 p5 p9 p0 g9 w3006402 l3006739 w3006749 w3006750 l3006752 l3006753 w3006764 l3006986 w3006996 l3007156 h3007225; omega
          have e6 : v 6 = -1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w3006402 l3006739 w3006764 l3006986 w3006996 l3007156; omega
          have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3007171 l3007205 w3007214 l3007223; omega
          have e8 : v 8 = 1 := by clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006764 l3006986 w3007171 l3007205 w3007214 l3007223; omega
          have e9 : v 9 = 1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w3006402 l3006739 w3006764 l3006986 w3006996 l3007156; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T4
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j8 j9 p1 p2 p4 p8 p9 p0 g1 g8 g9 w3006402 l3006739 w3006749 l3006752 w3006764 l3006986 w3007171 w3007172 l3007205 l3007206 w3007214 l3007223; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006749 l3006752 w3007172 l3007206; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w3007171 w3007172 l3007205 l3007206; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3006986 w3007171 l3007205; omega
          have e4 : v 4 = -1 := by clear * - h3007225; omega
          have e5 : v 5 = 1 := by clear * - j4 j5 j9 p4 p5 p9 p0 g5 g9 w3006402 l3006739 w3006996 l3007156 h3007225; omega
          have e6 : v 6 = -1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w3006402 l3006739 w3006764 l3006986 w3006996 l3007156; omega
          have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3007171 l3007205 w3007214 l3007223; omega
          have e8 : v 8 = 1 := by clear * - j4 j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3006763 l3006985 h3007225; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w3006750 l3006753 w3006996 l3007156; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9

theorem sub3006987 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    (hs3006751 : s 0 - q = (s 6 - 1 * K))
    (hs3006758 : s 6 + q = (s 0 + 1 * K))
    (hs3006765 : s 4 + q = (s 7 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
  have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006756 := Wc (s 6) (s 6 + q) (by ring)
  have w3006757 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3006759 := L0 (1) (s 6 + q) (by clear * - hs3006751; omega) (by clear * - m0 hs3006751; omega)
  have l3006760 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006763 := Wc (s 4) (s 4 + q) (by ring)
  have w3006764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l3006985 := L7 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - m7 hs3006765; omega)
  have l3006986 := L6 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs3006403 hs3006751; omega) (by clear * - hs3006765; omega)
  have A3006988 := loc2u (s 7 - q)
  have w3006989 := Wc (s 7 - q) (s 7) (by ring)
  have w3006990 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have hs3006991 : s 7 - q = (s 4 + 0 * K) := by clear * - hs3006765; omega
  clear A3006988
  have l3006992 := L4 (0) (s 7 - q) (by clear * - hs3006765; omega) (by clear * - m4 hs3006765; omega)
  have l3006993 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs3006765; omega) (by clear * - hs3006765; omega)
  exact sub3006994 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744 hs3006751 hs3006758 hs3006765 hs3006991

theorem sub3007228 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    (hs3006751 : s 0 - q = (s 6 - 1 * K))
    (hs3006758 : s 6 + q = (s 0 + 1 * K))
    (hs3006765 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
  have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006756 := Wc (s 6) (s 6 + q) (by ring)
  have w3006757 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3006759 := L0 (1) (s 6 + q) (by clear * - hs3006751; omega) (by clear * - m0 hs3006751; omega)
  have l3006760 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006763 := Wc (s 4) (s 4 + q) (by ring)
  have w3006764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l3007226 := L8 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
  have l3007227 := L8 (0) (s 4 + q - 1) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
  have A3007229 := loc2t (s 5 + q)
  have w3007230 := Wc (s 5) (s 5 + q) (by ring)
  have w3007231 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs3007232 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007229 (by clear * - m4 hs3006765; omega) (by clear * - m5 hs3006751; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p5 p9 p0 g1 g3 g9 w3006401 l3006738 w3006764 l3007227 w3007231 hR; omega)
  clear A3007229
  rcases hs3007232 with hs3007232 | hs3007232
  ·
    have l3007233 := L8 (0) (s 5 + q) (by clear * - hs3007232; omega) (by clear * - hs3007232; omega)
    have l3007234 := L8 (0) (s 5 + q - 1) (by clear * - hs3007232; omega) (by clear * - hs3007232; omega)
    have A3007235 := loc2u (s 9 - q)
    have w3007236 := Wc (s 9 - q) (s 9) (by ring)
    have w3007237 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs3007238 : ((s 5 + 0 * K) < s 9 - q ∧ s 9 - q < (s 6 + 0 * K)) := by clear * - m9 hlast hs3006751 hs3007232; omega
    clear A3007235
    have l3007239 := L5 (0) (s 9 - q) (by clear * - hs3007232; omega) (by clear * - hs3007238; omega)
    have l3007240 := L5 (0) (s 9 - q - 1) (by clear * - hs3007232; omega) (by clear * - hs3007238; omega)
    have A3007241 := loc2t (s 7 + q)
    have w3007242 := Wc (s 7) (s 7 + q) (by ring)
    have w3007243 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3007244 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007241 (by clear * - m6 hs3006751; omega) (by clear * - hq1 m7 hs3006765; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3006749 l3006752 w3007242 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3006749 l3006752 w3007242 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3007242 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3007242 hR; omega)
    clear A3007241
    rcases hs3007244 with hs3007244 | hs3007244 | hs3007244
    ·
      have l3007245 := L0 (1) (s 7 + q) (by clear * - hs3007244; omega) (by clear * - hs3007244; omega)
      have l3007246 := L0 (1) (s 7 + q - 1) (by clear * - hs3007244; omega) (by clear * - hs3007244; omega)
      have A3007247 := loc2u (s 2 - q)
      have w3007248 := Wc (s 2 - q) (s 2) (by ring)
      have w3007249 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs3007250 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by have hR := rU_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007247 (by clear * - m1 hs3007244; omega) (by clear * - m2 m3 hs3006403; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j7 p1 p2 p7 g1 g7 w3006749 l3006752 w3007249 hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w3006749 l3006752 w3007249 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j9 p3 p4 p9 g3 g9 w3006764 l3007227 w3007248 hR; omega); (next => clear * - j3 j9 p3 p4 p9 g3 g9 w3006764 l3007227 w3007248 hR; omega)
      clear A3007247
      have l3007251 := L8 (-1) (s 2 - q) (by clear * - hs3007250; omega) (by clear * - hs3007250; omega)
      have l3007252 := L8 (-1) (s 2 - q - 1) (by clear * - hs3007250; omega) (by clear * - hs3007250; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p4 p9 p0 g1 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007249 l3007252; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006401 l3006738 w3006763 l3007226 w3007249 l3007252; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w3007248 w3007249 l3007251 l3007252; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3007227 w3007248 l3007251; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006763 l3007226 w3007230 l3007233; omega
      have e6 : v 6 = -1 := by clear * - j6 j7 p6 p7 g6 g7 w3006401 l3006738 w3006763 l3007226 w3007230 l3007233 w3007242 l3007245; omega
      have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006749 l3006752 w3007242 l3007245; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006401 l3006738 w3006763 l3007226 w3007242 l3007245; omega
      have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3007253 := L2 (1) (s 7 + q) (by clear * - hs3007244; omega) (by clear * - m2 hs3007244; omega)
      have l3007254 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs3007244; omega) (by clear * - hs3007244; omega)
      have A3007255 := loc2t (s 2 + q)
      have w3007256 := Wc (s 2) (s 2 + q) (by ring)
      have w3007257 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3007258 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007255 (by clear * - m0 m1 hs3006403; omega) (by clear * - m4 m9 hlast hs3006403 hs3007232 hs3007244; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007256 hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007256 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A3007255
      rcases hs3007258 with hs3007258 | hs3007258 | hs3007258
      ·
        have l3007259 := L4 (0) (s 2 + q) (by clear * - hs3007258; omega) (by clear * - hs3007258; omega)
        have l3007260 := L4 (0) (s 2 + q - 1) (by clear * - hs3007258; omega) (by clear * - hs3007258; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p2 p4 p5 p9 p0 g1 g5 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007230 l3007233 w3007257 l3007260; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w3006749 l3006752 w3007243 l3007254; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 p7 g2 w3006402 l3006739 w3006749 l3006752 w3006763 w3006764 l3007226 l3007227 w3007243 l3007254 w3007256 l3007259; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006763 w3006764 l3007226 l3007227 w3007256 l3007259; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006763 l3007226 w3007230 l3007233; omega
        have e6 : v 6 = -1 := by clear * - j2 j6 p2 p6 p7 g2 g6 w3006763 l3007226 w3007230 l3007233 w3007243 l3007254 w3007256 l3007259; omega
        have e7 : v 7 = -1 := by clear * - j0 j7 k7 p4 p7 g7 w3006402 l3006739 w3006749 l3006752 w3006763 w3006764 l3007226 l3007227 w3007242 l3007253 w3007256 l3007259; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006763 l3007226 w3007242 l3007253 w3007256 l3007259; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007261 := L6 (0) (s 2 + q) (by clear * - hs3007258; omega) (by clear * - m4 m9 hlast hs3006403 hs3007232 hs3007244; omega)
        have l3007262 := L5 (0) (s 2 + q - 1) (by clear * - hs3007238 hs3007258; omega) (by clear * - hs3007258; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p3 p4 p7 p9 p0 g1 g3 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007243 l3007254 w3007256 l3007261; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w3006749 l3006752 w3007243 l3007254; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3007243 l3007254 w3007256 l3007261; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p3 p4 p7 g1 g3 w3006401 l3006738 w3006763 w3006764 l3007226 l3007227 w3007243 l3007254 w3007256 l3007261; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006763 l3007226 w3007230 l3007233; omega
        have e6 : v 6 = -1 := by clear * - j6 p2 p6 p7 g6 w3007243 l3007254 w3007257 l3007262; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3007242 l3007253 w3007256 l3007261; omega
        have e8 : v 8 = 1 := by clear * - j1 j8 p1 p7 p8 g1 g8 w3006401 l3006738 w3006763 l3007226 w3007242 w3007243 l3007253 l3007254 w3007256 l3007261; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007263 := L6 (0) (s 2 + q) (by clear * - hs3007258; omega) (by clear * - hs3007258; omega)
        have l3007264 := L6 (0) (s 2 + q - 1) (by clear * - hs3007258; omega) (by clear * - hs3007258; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p3 p4 p7 p9 p0 g1 g3 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007243 l3007254 w3007256 l3007263; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w3006749 l3006752 w3007243 l3007254; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3007243 l3007254 w3007256 l3007263; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p3 p4 p7 g1 g3 w3006401 l3006738 w3006763 w3006764 l3007226 l3007227 w3007243 l3007254 w3007256 l3007263; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006763 l3007226 w3007230 l3007233; omega
        have e6 : v 6 = -1 := by clear * - j1 j6 p1 p6 p7 g1 g6 w3006401 l3006738 w3006763 l3007226 w3007230 l3007233 w3007243 l3007254; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3007242 l3007253 w3007256 l3007263; omega
        have e8 : v 8 = 1 := by clear * - j1 j8 p1 p7 p8 g1 g8 w3006401 l3006738 w3006763 l3007226 w3007242 w3007243 l3007253 l3007254 w3007256 l3007263; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3007265 := L2 (1) (s 7 + q) (by clear * - hs3007244; omega) (by clear * - hs3007244; omega)
      have l3007266 := L2 (1) (s 7 + q - 1) (by clear * - hs3007244; omega) (by clear * - hs3007244; omega)
      have A3007267 := loc2t (s 2 + q)
      have w3007268 := Wc (s 2) (s 2 + q) (by ring)
      have w3007269 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3007270 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007267 (by clear * - m0 m1 hs3006403; omega) (by clear * - hq1 hs3007244; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007268 hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007268 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A3007267
      rcases hs3007270 with hs3007270 | hs3007270 | hs3007270
      ·
        have l3007271 := L4 (0) (s 2 + q) (by clear * - hs3007270; omega) (by clear * - hs3007270; omega)
        have l3007272 := L4 (0) (s 2 + q - 1) (by clear * - hs3007270; omega) (by clear * - hs3007270; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p2 p4 p5 p9 p0 g1 g5 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007230 l3007233 w3007269 l3007272; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006401 l3006738 w3007269 l3007272; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w3007268 w3007269 l3007271 l3007272; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006763 w3006764 l3007226 l3007227 w3007268 l3007271; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006763 l3007226 w3007230 l3007233; omega
        have e6 : v 6 = -1 := by clear * - j6 j7 p6 p7 g6 g7 w3006763 l3007226 w3007230 l3007233 w3007242 l3007265 w3007268 l3007271; omega
        have e7 : v 7 = -1 := by clear * - j7 g7 w3007242 w3007243 l3007265 l3007266; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006763 l3007226 w3007242 l3007265 w3007268 l3007271; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007273 := L6 (0) (s 2 + q) (by clear * - hs3007270; omega) (by clear * - hq1 hs3007244; omega)
        have l3007274 := L5 (0) (s 2 + q - 1) (by clear * - m9 hlast hs3006751 hs3007232 hs3007270; omega) (by clear * - hs3007270; omega)
        have A3007275 := loc2u (s 1 - q)
        have w3007276 := Wc (s 1 - q) (s 1) (by ring)
        have w3007277 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs3007278 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 m1 hs3006751 hs3007244; omega
        clear A3007275
        have l3007279 := L6 (-1) (s 1 - q) (by clear * - hs3007278; omega) (by clear * - hs3007278; omega)
        have l3007280 := L6 (-1) (s 1 - q - 1) (by clear * - hs3007278; omega) (by clear * - hs3007278; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p3 p4 p7 p9 p0 g1 g3 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007243 l3007266 w3007276 l3007279; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006749 l3006752 w3007276 l3007279; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3007243 l3007266 w3007276 l3007279; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p3 p4 p7 g1 g3 w3006401 l3006738 w3006763 w3006764 l3007226 l3007227 w3007243 l3007266 w3007276 l3007279; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006763 l3007226 w3007230 l3007233; omega
        have e6 : v 6 = -1 := by clear * - j6 p2 p6 g6 w3007269 l3007274 w3007276 l3007279; omega
        have e7 : v 7 = -1 := by clear * - j7 g7 w3007242 w3007243 l3007265 l3007266; omega
        have e8 : v 8 = 1 := by clear * - j1 j8 p1 p7 p8 g1 g8 w3006401 l3006738 w3006763 l3007226 w3007242 w3007243 l3007265 l3007266 w3007276 l3007279; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007281 := L6 (0) (s 2 + q) (by clear * - hs3007270; omega) (by clear * - hs3007270; omega)
        have l3007282 := L6 (0) (s 2 + q - 1) (by clear * - hs3007270; omega) (by clear * - hs3007270; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p2 p3 p4 p7 p9 p0 g1 g3 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007243 l3007266 w3007269 l3007282; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006749 l3006752 w3007269 l3007282; omega
        have e2 : v 2 = -1 := by clear * - j2 p7 g2 w3007243 l3007266 w3007269 l3007282; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p2 p3 p4 p7 g1 g3 w3006401 l3006738 w3006763 w3006764 l3007226 l3007227 w3007243 l3007266 w3007269 l3007282; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3006763 l3007226 w3007230 l3007233; omega
        have e6 : v 6 = -1 := by clear * - j1 j6 p1 p2 p6 g1 g6 w3006401 l3006738 w3006763 l3007226 w3007230 l3007233 w3007269 l3007282; omega
        have e7 : v 7 = -1 := by clear * - j7 g7 w3007242 w3007243 l3007265 l3007266; omega
        have e8 : v 8 = 1 := by clear * - j1 j8 p1 p2 p7 p8 g1 g8 w3006401 l3006738 w3006763 l3007226 w3007242 w3007243 l3007265 l3007266 w3007269 l3007282; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
  ·
    have l3007283 := L9 (0) (s 5 + q) (by clear * - hs3007232; omega) (by clear * - m5 hs3006751; omega)
    have l3007284 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs3006765; omega) (by clear * - hs3007232; omega)
    have A3007285 := loc2u (s 9 - q)
    have w3007286 := Wc (s 9 - q) (s 9) (by ring)
    have w3007287 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs3007288 : s 9 - q = (s 5 + 0 * K) := by clear * - hs3007232; omega
    clear A3007285
    have l3007289 := L5 (0) (s 9 - q) (by clear * - hs3007232; omega) (by clear * - m9 hlast hs3006751; omega)
    have l3007290 := L4 (0) (s 9 - q - 1) (by clear * - hs3006765; omega) (by clear * - hs3007232; omega)
    have A3007291 := loc2t (s 7 + q)
    have w3007292 := Wc (s 7) (s 7 + q) (by ring)
    have w3007293 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3007294 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007291 (by clear * - m6 hs3006751; omega) (by clear * - hq1 m7 hs3006765; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3006749 l3006752 w3007292 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3006749 l3006752 w3007292 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3007292 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3007292 hR; omega)
    clear A3007291
    rcases hs3007294 with hs3007294 | hs3007294 | hs3007294
    ·
      have l3007295 := L0 (1) (s 7 + q) (by clear * - hs3007294; omega) (by clear * - hs3007294; omega)
      have l3007296 := L0 (1) (s 7 + q - 1) (by clear * - hs3007294; omega) (by clear * - hs3007294; omega)
      have A3007297 := loc2u (s 2 - q)
      have w3007298 := Wc (s 2 - q) (s 2) (by ring)
      have w3007299 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs3007300 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by have hR := rU_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007297 (by clear * - m1 hs3007294; omega) (by clear * - m2 m3 hs3006403; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j7 p1 p2 p7 g1 g7 w3006749 l3006752 w3007299 hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w3006749 l3006752 w3007299 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j9 p3 p4 p9 g3 g9 w3006764 l3007227 w3007298 hR; omega); (next => clear * - j3 j9 p3 p4 p9 g3 g9 w3006764 l3007227 w3007298 hR; omega)
      clear A3007297
      have l3007301 := L8 (-1) (s 2 - q) (by clear * - hs3007300; omega) (by clear * - hs3007300; omega)
      have l3007302 := L8 (-1) (s 2 - q - 1) (by clear * - hs3007300; omega) (by clear * - hs3007300; omega)
      have A3007303 := loc2u (s 5 - q)
      have w3007304 := Wc (s 5 - q) (s 5) (by ring)
      have w3007305 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs3007306 : s 5 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) ∨ s 5 - q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007303 (by clear * - m4 hs3006403; omega) (by clear * - m5 m6 m7 hs3006765; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j5 p1 p2 p5 g1 g5 w3006763 l3007226 w3007299 l3007302 w3007304 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007304 hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007304 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A3007303
      rcases hs3007306 with hs3007306 | hs3007306 | hs3007306 | hs3007306
      ·
        have l3007307 := L1 (0) (s 5 - q) (by clear * - hs3007306; omega) (by clear * - m1 hs3007306; omega)
        have l3007308 := L0 (0) (s 5 - q - 1) (by clear * - m4 hs3006403; omega) (by clear * - hs3007306; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p4 p9 p0 g1 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007299 l3007302; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006401 l3006738 w3006763 l3007226 w3007299 l3007302; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w3007298 w3007299 l3007301 l3007302; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3007227 w3007298 l3007301; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j5 p2 p5 g5 w3006763 l3007226 w3007299 l3007302 w3007304 l3007307; omega
        have e6 : v 6 = -1 := by clear * - j6 j7 p2 p6 p7 g6 g7 w3006401 l3006738 w3006763 l3007226 w3007292 l3007295 w3007299 l3007302 w3007304 l3007307; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006749 l3006752 w3007292 l3007295; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006401 l3006738 w3006763 l3007226 w3007292 l3007295; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007309 := L1 (0) (s 5 - q) (by clear * - hs3007306; omega) (by clear * - hs3007306; omega)
        have l3007310 := L1 (0) (s 5 - q - 1) (by clear * - hs3007306; omega) (by clear * - hs3007306; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p4 p9 p0 g1 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007299 l3007302; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006401 l3006738 w3006763 l3007226 w3007299 l3007302; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w3007298 w3007299 l3007301 l3007302; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3007227 w3007298 l3007301; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j5 p2 p5 g5 w3006763 l3007226 w3007299 l3007302 w3007304 l3007309; omega
        have e6 : v 6 = -1 := by clear * - j6 j7 p2 p6 p7 g6 g7 w3006401 l3006738 w3006763 l3007226 w3007292 l3007295 w3007299 l3007302 w3007304 l3007309; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006749 l3006752 w3007292 l3007295; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006401 l3006738 w3006763 l3007226 w3007292 l3007295; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007311 := L3 (0) (s 5 - q) (by clear * - hs3007306; omega) (by clear * - m5 m6 m7 hs3006765; omega)
        have l3007312 := L2 (0) (s 5 - q - 1) (by clear * - m2 hs3007306; omega) (by clear * - hs3007306; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p4 p9 p0 g1 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007299 l3007302; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006401 l3006738 w3006763 l3007226 w3007299 l3007302; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w3007298 w3007299 l3007301 l3007302; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3007227 w3007298 l3007301; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w3006763 w3006764 l3007226 l3007227 w3007304 l3007311; omega
        have e6 : v 6 = -1 := by clear * - j6 j7 p4 p6 p7 g6 g7 w3006401 l3006738 w3006763 w3006764 l3007226 l3007227 w3007292 l3007295 w3007304 l3007311; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006749 l3006752 w3007292 l3007295; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006401 l3006738 w3006763 l3007226 w3007292 l3007295; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007313 := L3 (0) (s 5 - q) (by clear * - hs3007306; omega) (by clear * - hs3007306; omega)
        have l3007314 := L3 (0) (s 5 - q - 1) (by clear * - hs3007306; omega) (by clear * - hs3007306; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p4 p9 p0 g1 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007299 l3007302; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3006401 l3006738 w3006763 l3007226 w3007299 l3007302; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w3007298 w3007299 l3007301 l3007302; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3006764 l3007227 w3007298 l3007301; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w3006763 w3006764 l3007226 l3007227 w3007304 l3007313; omega
        have e6 : v 6 = -1 := by clear * - j6 j7 p4 p6 p7 g6 g7 w3006401 l3006738 w3006763 w3006764 l3007226 l3007227 w3007292 l3007295 w3007304 l3007313; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 g7 w3006749 l3006752 w3007292 l3007295; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3006401 l3006738 w3006763 l3007226 w3007292 l3007295; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3007315 := L2 (1) (s 7 + q) (by clear * - hs3007294; omega) (by clear * - m2 hs3007294; omega)
      have l3007316 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs3007294; omega) (by clear * - hs3007294; omega)
      have A3007317 := loc2u (s 1 - q)
      have w3007318 := Wc (s 1 - q) (s 1) (by ring)
      have w3007319 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs3007320 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 m1 hs3006758 hs3007294; omega
      clear A3007317
      have l3007321 := L6 (-1) (s 1 - q) (by clear * - hs3007320; omega) (by clear * - hs3007320; omega)
      have l3007322 := L6 (-1) (s 1 - q - 1) (by clear * - hs3007320; omega) (by clear * - hs3007320; omega)
      have A3007323 := loc2u (s 2 - q)
      have w3007324 := Wc (s 2 - q) (s 2) (by ring)
      have w3007325 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs3007326 : s 2 - q = (s 7 - 1 * K) := by clear * - hs3007294; omega
      clear A3007323
      have l3007327 := L7 (-1) (s 2 - q) (by clear * - hs3007294; omega) (by clear * - m7 hs3007294; omega)
      have l3007328 := L6 (-1) (s 2 - q - 1) (by clear * - m0 m1 hs3006751; omega) (by clear * - hs3007294; omega)
      have A3007329 := loc2u (s 7 - q)
      have w3007330 := Wc (s 7 - q) (s 7) (by ring)
      have w3007331 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
      have hs3007332 : ((s 2 + 0 * K) < s 7 - q ∧ s 7 - q < (s 3 + 0 * K)) := by have hR := rU_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007329 (by clear * - hq1 hs3007326; omega) (by clear * - m7 hs3006765; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j7 p3 g3 g7 w3007330 w3007331 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3007330 hR; omega)
      clear A3007329
      have l3007333 := L2 (0) (s 7 - q) (by clear * - hs3007332; omega) (by clear * - hs3007332; omega)
      have l3007334 := L2 (0) (s 7 - q - 1) (by clear * - hs3007332; omega) (by clear * - hs3007332; omega)
      have A3007335 := loc2u (s 5 - q)
      have w3007336 := Wc (s 5 - q) (s 5) (by ring)
      have w3007337 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs3007338 : s 5 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by have hR := rU_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007335 (by clear * - m4 hs3006403; omega) (by clear * - m5 hs3007320 hs3007332; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j3 j5 p1 p3 p4 p5 g1 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007293 l3007316 w3007331 l3007334 w3007336 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j5 p2 g2 g5 w3007336 w3007337 hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007336 hR; omega)
      clear A3007335
      rcases hs3007338 with hs3007338 | hs3007338
      ·
        have l3007339 := L1 (0) (s 5 - q) (by clear * - hs3007338; omega) (by clear * - hs3007320 hs3007326 hs3007338; omega)
        have l3007340 := L0 (0) (s 5 - q - 1) (by clear * - m4 hs3006403; omega) (by clear * - hs3007338; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p3 p4 p7 p9 p0 g1 g3 g9 w3006749 w3006750 l3006752 l3006753 w3006764 l3007227 w3007293 l3007316 w3007331 l3007334 w3007336 l3007339; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w3006749 l3006752 w3007293 l3007316; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w3007293 l3007316 w3007331 l3007334; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p3 p4 g1 g3 w3006401 l3006738 w3006763 w3006764 l3007226 l3007227 w3007293 l3007316 w3007331 l3007334; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007293 l3007316 w3007331 l3007334 w3007336 l3007339; omega
        have e6 : v 6 = -1 := by clear * - j6 p6 p7 g6 w3007293 l3007316 w3007336 l3007339; omega
        have e7 : v 7 = -1 := by clear * - j7 g7 w3007292 l3007315 w3007331 l3007334; omega
        have e8 : v 8 = 1 := by clear * - j1 j8 p1 p8 g1 g8 w3006401 l3006738 w3006763 l3007226 w3007292 w3007293 l3007315 l3007316 w3007331 l3007334; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007341 := L1 (0) (s 5 - q) (by clear * - hs3007338; omega) (by clear * - hs3007338; omega)
        have l3007342 := L1 (0) (s 5 - q - 1) (by clear * - hs3007338; omega) (by clear * - hs3007338; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p3 p4 p9 p0 g1 g3 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007293 l3007316 w3007331 l3007334; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w3006749 l3006752 w3007293 l3007316; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w3007293 l3007316 w3007331 l3007334; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p3 p4 g1 g3 w3006401 l3006738 w3006763 w3006764 l3007226 l3007227 w3007293 l3007316 w3007331 l3007334; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w3007336 w3007337 l3007341 l3007342; omega
        have e6 : v 6 = -1 := by clear * - j6 p6 p7 g6 w3007293 l3007316 w3007336 l3007341; omega
        have e7 : v 7 = -1 := by clear * - j7 g7 w3007292 l3007315 w3007331 l3007334; omega
        have e8 : v 8 = 1 := by clear * - j1 j8 p1 p8 g1 g8 w3006401 l3006738 w3006763 l3007226 w3007292 w3007293 l3007315 l3007316 w3007331 l3007334; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
    ·
      have l3007343 := L2 (1) (s 7 + q) (by clear * - hs3007294; omega) (by clear * - hs3007294; omega)
      have l3007344 := L2 (1) (s 7 + q - 1) (by clear * - hs3007294; omega) (by clear * - hs3007294; omega)
      have A3007345 := loc2u (s 1 - q)
      have w3007346 := Wc (s 1 - q) (s 1) (by ring)
      have w3007347 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs3007348 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 m1 hs3006751 hs3007294; omega
      clear A3007345
      have l3007349 := L6 (-1) (s 1 - q) (by clear * - hs3007348; omega) (by clear * - hs3007348; omega)
      have l3007350 := L6 (-1) (s 1 - q - 1) (by clear * - hs3007348; omega) (by clear * - hs3007348; omega)
      have A3007351 := loc2u (s 2 - q)
      have w3007352 := Wc (s 2 - q) (s 2) (by ring)
      have w3007353 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs3007354 : ((s 6 - 1 * K) < s 2 - q ∧ s 2 - q < (s 7 - 1 * K)) := by clear * - m1 hs3007294 hs3007348; omega
      clear A3007351
      have l3007355 := L6 (-1) (s 2 - q) (by clear * - hs3007354; omega) (by clear * - hs3007294; omega)
      have l3007356 := L6 (-1) (s 2 - q - 1) (by clear * - hs3007354; omega) (by clear * - hs3007294; omega)
      have A3007357 := loc2u (s 5 - q)
      have w3007358 := Wc (s 5 - q) (s 5) (by ring)
      have w3007359 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs3007360 : s 5 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) ∨ s 5 - q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007357 (by clear * - m4 hs3006403; omega) (by clear * - m0 m1 m5 m7 hs3006758 hs3006765 hs3007294; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 j5 p1 p3 p4 p5 p7 g1 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007293 l3007344 w3007346 l3007349 w3007358 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007358 hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007358 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A3007357
      rcases hs3007360 with hs3007360 | hs3007360 | hs3007360 | hs3007360
      ·
        have l3007361 := L1 (0) (s 5 - q) (by clear * - hs3007360; omega) (by clear * - m1 hs3007360; omega)
        have l3007362 := L0 (0) (s 5 - q - 1) (by clear * - m4 hs3006403; omega) (by clear * - hs3007360; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p3 p4 p7 p9 p0 g1 g3 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007293 l3007344 w3007346 l3007349; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006749 l3006752 w3007346 l3007349; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3007293 l3007344 w3007346 l3007349; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p3 p4 p7 g1 g3 w3006401 l3006738 w3006763 w3006764 l3007226 l3007227 w3007293 l3007344 w3007346 l3007349; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j3 j5 p3 p4 p5 p7 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007293 l3007344 w3007346 l3007349 w3007358 l3007361; omega
        have e6 : v 6 = -1 := by clear * - j6 p6 g6 w3007346 l3007349 w3007358 l3007361; omega
        have e7 : v 7 = -1 := by clear * - j7 g7 w3007292 w3007293 l3007343 l3007344; omega
        have e8 : v 8 = 1 := by clear * - j1 j8 p1 p7 p8 g1 g8 w3006401 l3006738 w3006763 l3007226 w3007292 w3007293 l3007343 l3007344 w3007346 l3007349; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007363 := L1 (0) (s 5 - q) (by clear * - hs3007360; omega) (by clear * - hs3007360; omega)
        have l3007364 := L1 (0) (s 5 - q - 1) (by clear * - hs3007360; omega) (by clear * - hs3007360; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p3 p4 p7 p9 p0 g1 g3 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007293 l3007344 w3007346 l3007349; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006749 l3006752 w3007346 l3007349; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3007293 l3007344 w3007346 l3007349; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p3 p4 p7 g1 g3 w3006401 l3006738 w3006763 w3006764 l3007226 l3007227 w3007293 l3007344 w3007346 l3007349; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j3 j5 p3 p4 p5 p7 g3 g5 w3006763 w3006764 l3007226 l3007227 w3007293 l3007344 w3007346 l3007349 w3007358 l3007363; omega
        have e6 : v 6 = -1 := by clear * - j6 p6 g6 w3007346 l3007349 w3007358 l3007363; omega
        have e7 : v 7 = -1 := by clear * - j7 g7 w3007292 w3007293 l3007343 l3007344; omega
        have e8 : v 8 = 1 := by clear * - j1 j8 p1 p7 p8 g1 g8 w3006401 l3006738 w3006763 l3007226 w3007292 w3007293 l3007343 l3007344 w3007346 l3007349; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007365 := L3 (0) (s 5 - q) (by clear * - hs3007360; omega) (by clear * - m0 m1 m5 m7 hs3006758 hs3006765 hs3007294; omega)
        have l3007366 := L2 (0) (s 5 - q - 1) (by clear * - hs3007294 hs3007360; omega) (by clear * - hs3007360; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p3 p4 p7 p9 p0 g1 g3 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007293 l3007344 w3007346 l3007349; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006749 l3006752 w3007346 l3007349; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3007293 l3007344 w3007346 l3007349; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p3 p4 p7 g1 g3 w3006401 l3006738 w3006763 w3006764 l3007226 l3007227 w3007293 l3007344 w3007346 l3007349; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w3006763 w3006764 l3007226 l3007227 w3007358 l3007365; omega
        have e6 : v 6 = -1 := by clear * - j2 j6 p2 p4 p5 p6 g2 g6 w3006763 w3006764 l3007226 l3007227 w3007346 l3007349 w3007358 w3007359 l3007365 l3007366; omega
        have e7 : v 7 = -1 := by clear * - j7 g7 w3007292 w3007293 l3007343 l3007344; omega
        have e8 : v 8 = 1 := by clear * - j1 j8 p1 p7 p8 g1 g8 w3006401 l3006738 w3006763 l3007226 w3007292 w3007293 l3007343 l3007344 w3007346 l3007349; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9
      ·
        have l3007367 := L3 (0) (s 5 - q) (by clear * - hs3007360; omega) (by clear * - hs3007360; omega)
        have l3007368 := L3 (0) (s 5 - q - 1) (by clear * - hs3007360; omega) (by clear * - hs3007360; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p3 p4 p7 p9 p0 g1 g3 g9 w3006401 w3006402 l3006738 l3006739 w3006763 w3006764 l3007226 l3007227 w3007293 l3007344 w3007346 l3007349; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3006749 l3006752 w3007346 l3007349; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3007293 l3007344 w3007346 l3007349; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p3 p4 p7 g1 g3 w3006401 l3006738 w3006763 w3006764 l3007226 l3007227 w3007293 l3007344 w3007346 l3007349; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3006763 w3006764 l3007226 l3007227; omega
        have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w3006763 w3006764 l3007226 l3007227 w3007358 l3007367; omega
        have e6 : v 6 = -1 := by clear * - j1 j6 p1 p4 p6 g1 g6 w3006401 l3006738 w3006763 w3006764 l3007226 l3007227 w3007346 l3007349 w3007358 l3007367; omega
        have e7 : v 7 = -1 := by clear * - j7 g7 w3007292 w3007293 l3007343 l3007344; omega
        have e8 : v 8 = 1 := by clear * - j1 j8 p1 p7 p8 g1 g8 w3006401 l3006738 w3006763 l3007226 w3007292 w3007293 l3007343 l3007344 w3007346 l3007349; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w3006402 l3006739 w3006764 l3007227; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T9

theorem sub3006761 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    (hs3006751 : s 0 - q = (s 6 - 1 * K))
    (hs3006758 : s 6 + q = (s 0 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
  have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
  have w3006756 := Wc (s 6) (s 6 + q) (by ring)
  have w3006757 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3006759 := L0 (1) (s 6 + q) (by clear * - hs3006751; omega) (by clear * - m0 hs3006751; omega)
  have l3006760 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006751; omega) (by clear * - hs3006751; omega)
  have A3006762 := loc2t (s 4 + q)
  have w3006763 := Wc (s 4) (s 4 + q) (by ring)
  have w3006764 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs3006765 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ s 4 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006762 (by clear * - hA m0 m1 m2 m3 hs3006403 hs3006758; omega) (by clear * - m4 m5 hs3006758; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p4 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3006764 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p4 p7 g1 g3 g7 w3006402 l3006739 w3006749 l3006752 w3006764 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p9 p0 g1 g3 g9 w3006401 l3006738 w3006763 w3006764 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k7 p5 p6 p7 p8 p9 p0 g5 g8 g9 w3006401 l3006738 w3006763 hR; omega)
  clear A3006762
  rcases hs3006765 with hs3006765 | hs3006765 | hs3006765
  ·
    have l3006766 := L6 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
    have l3006767 := L6 (0) (s 4 + q - 1) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
    exact sub3006768 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744 hs3006751 hs3006758 hs3006765
  ·
    have l3006985 := L7 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - m7 hs3006765; omega)
    have l3006986 := L6 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs3006403 hs3006751; omega) (by clear * - hs3006765; omega)
    exact sub3006987 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744 hs3006751 hs3006758 hs3006765
  ·
    have l3007226 := L8 (0) (s 4 + q) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
    have l3007227 := L8 (0) (s 4 + q - 1) (by clear * - hs3006765; omega) (by clear * - hs3006765; omega)
    exact sub3007228 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744 hs3006751 hs3006758 hs3006765

theorem sub3006754 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    (hs3006751 : s 0 - q = (s 6 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
  have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
  have A3006755 := loc2t (s 6 + q)
  have w3006756 := Wc (s 6) (s 6 + q) (by ring)
  have w3006757 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs3006758 : s 6 + q = (s 0 + 1 * K) := by clear * - hs3006751; omega
  clear A3006755
  have l3006759 := L0 (1) (s 6 + q) (by clear * - hs3006751; omega) (by clear * - m0 hs3006751; omega)
  have l3006760 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs3006751; omega) (by clear * - hs3006751; omega)
  exact sub3006761 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744 hs3006751 hs3006758

theorem sub3006747 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    (hs3006744 : s 4 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  have A3006748 := loc2u (s 0 - q)
  have w3006749 := Wc (s 0 - q) (s 0) (by ring)
  have w3006750 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs3006751 : s 0 - q = (s 6 - 1 * K) ∨ s 0 - q = (s 7 - 1 * K) := by have hR := rU_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006748 (by clear * - hq1 hs3006403; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k6 k7 p5 p6 p7 p8 p9 p0 g5 g8 g9 w3006401 l3006738 w3006750 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3006749 w3006750 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3006749 w3006750 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k7 p7 p8 p9 p0 g8 g9 w3006749 w3006750 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3006750 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3006749 w3006750 hR; omega); (next => clear * - j9 p9 p0 g9 w3006750 hR; omega); (next => clear * - j9 p9 p0 g9 w3006750 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g8 g9 w3006749 hR; omega)
  clear A3006748
  rcases hs3006751 with hs3006751 | hs3006751
  ·
    have l3006752 := L6 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m6 hs3006751; omega)
    have l3006753 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3006751; omega) (by clear * - hs3006751; omega)
    exact sub3006754 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744 hs3006751
  ·
    have l3007369 := L7 (-1) (s 0 - q) (by clear * - hs3006751; omega) (by clear * - m7 hs3006751; omega)
    have l3007370 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3006751; omega) (by clear * - hs3006751; omega)
    have A3007371 := loc2t (s 4 + q)
    have w3007372 := Wc (s 4) (s 4 + q) (by ring)
    have w3007373 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3007374 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007371 (by clear * - hA m7 m8 m9 hlast hs3006403 hs3006751; omega) (by clear * - hq1 hs3006403; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3006402 l3006739 w3007373 hR; omega); (next => clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p4 p8 g1 g3 g8 w3006401 w3006402 l3006738 l3006739 w3007372 w3007373 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3006401 l3006738 w3006749 l3007369 w3007372 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3006401 l3006738 w3006749 l3007369 w3007372 hR; omega)
    clear A3007371
    have l3007375 := L8 (0) (s 4 + q) (by clear * - hs3007374; omega) (by clear * - hs3007374; omega)
    have l3007376 := L8 (0) (s 4 + q - 1) (by clear * - hs3007374; omega) (by clear * - hs3007374; omega)
    have A3007377 := loc2t (s 5 + q)
    have w3007378 := Wc (s 5) (s 5 + q) (by ring)
    have w3007379 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3007380 : s 5 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007377 (by clear * - m4 hs3007374; omega) (by clear * - m5 m6 hs3006751; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j9 p6 p9 p0 g6 g9 w3006750 l3007370 w3007378 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p5 p9 p0 g1 g3 g9 w3006401 l3006738 w3007373 l3007376 w3007379 hR; omega)
    clear A3007377
    have l3007381 := L9 (0) (s 5 + q) (by clear * - hs3007380; omega) (by clear * - m5 m6 hs3006751; omega)
    have l3007382 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs3007374; omega) (by clear * - hs3007380; omega)
    have A3007383 := loc2t (s 6 + q)
    have w3007384 := Wc (s 6) (s 6 + q) (by ring)
    have w3007385 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3007386 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - m5 m6 hs3006751 hs3007380; omega
    clear A3007383
    have l3007387 := L9 (0) (s 6 + q) (by clear * - hs3007386; omega) (by clear * - hs3007386; omega)
    have l3007388 := L9 (0) (s 6 + q - 1) (by clear * - hs3007386; omega) (by clear * - hs3007386; omega)
    have A3007389 := loc2t (s 7 + q)
    have w3007390 := Wc (s 7) (s 7 + q) (by ring)
    have w3007391 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3007392 : s 7 + q = (s 0 + 1 * K) := by clear * - hs3006751; omega
    clear A3007389
    have l3007393 := L0 (1) (s 7 + q) (by clear * - hs3007392; omega) (by clear * - m0 hs3007392; omega)
    have l3007394 := L9 (0) (s 7 + q - 1) (by clear * - m6 hs3007386; omega) (by clear * - hs3006751; omega)
    have A3007395 := loc2u (s 2 - q)
    have w3007396 := Wc (s 2 - q) (s 2) (by ring)
    have w3007397 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs3007398 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by have hR := rU_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007395 (by clear * - m0 m1 hs3006751; omega) (by clear * - m2 m3 hs3006403; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j8 p1 p2 p8 g1 g8 w3006401 l3006738 w3007372 l3007375 w3007397 hR; omega); (next => clear * - j2 j8 p8 g2 g8 w3007396 w3007397 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j9 p3 p4 p9 g3 g9 w3007373 l3007376 w3007396 hR; omega); (next => clear * - j3 j9 p3 p4 p9 g3 g9 w3007373 l3007376 w3007396 hR; omega)
    clear A3007395
    have l3007399 := L8 (-1) (s 2 - q) (by clear * - hs3007398; omega) (by clear * - hs3007398; omega)
    have l3007400 := L8 (-1) (s 2 - q - 1) (by clear * - hs3007398; omega) (by clear * - hs3007398; omega)
    have A3007401 := loc2u (s 5 - q)
    have w3007402 := Wc (s 5 - q) (s 5) (by ring)
    have w3007403 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007401 (by clear * - m4 hs3006403; omega) (by clear * - m5 m6 m7 hs3007374; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j5 p1 p2 p5 g1 g5 w3007372 l3007375 w3007397 l3007400 w3007402 hR; omega); (next => clear * - j6 j9 p2 p6 p9 p0 g6 g9 w3006750 l3007370 w3007397 l3007400 w3007402 hR; omega); (next => clear * - j6 j9 p2 p6 p9 p0 g6 g9 w3006750 l3007370 w3007397 l3007400 w3007402 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w3007372 l3007375 w3007397 l3007400 w3007402 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w3007372 l3007375 w3007397 l3007400 w3007402 hR; omega); (next => clear * - j6 j9 p4 p6 p9 p0 g6 g9 w3006750 l3007370 w3007373 l3007376 w3007402 hR; omega); (next => clear * - j6 j9 p4 p6 p9 p0 g6 g9 w3006750 l3007370 w3007373 l3007376 w3007402 hR; omega))

theorem sub3006740 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3006403 : s 0 + q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
  have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
  have A3006741 := loc2u (s 4 - q)
  have w3006742 := Wc (s 4 - q) (s 4) (by ring)
  have w3006743 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs3006744 : s 4 - q = (s 0 + 0 * K) := by clear * - hs3006403; omega
  clear A3006741
  have l3006745 := L0 (0) (s 4 - q) (by clear * - hs3006403; omega) (by clear * - m0 hs3006403; omega)
  have l3006746 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3006403; omega) (by clear * - hs3006403; omega)
  exact sub3006747 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403 hs3006744

theorem sub3006399 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3006400 := loc2t (s 0 + q)
  have w3006401 := Wc (s 0) (s 0 + q) (by ring)
  have w3006402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3006403 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3006400 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g8 g9 w3006402 hR; omega); (next => clear * - j1 p1 g1 w3006401 hR; omega); (next => clear * - j1 p1 g1 w3006401 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k6 k7 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g8 g9 w3006401 w3006402 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3006401 w3006402 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3006401 w3006402 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k7 p5 p6 p7 p8 p9 p0 g5 g8 g9 w3006401 w3006402 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3006401 w3006402 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3006401 w3006402 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k7 p7 p8 p9 p0 g8 g9 w3006401 w3006402 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3006402 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3006401 w3006402 hR; omega); (next => clear * - j9 p9 p0 g9 w3006402 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g8 g9 w3006401 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g8 g9 w3006401 hR; omega)
  clear A3006400
  rcases hs3006403 with hs3006403 | hs3006403 | hs3006403 | hs3006403
  ·
    have l3006404 := L2 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m2 hs3006403; omega)
    have l3006405 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3006403; omega) (by clear * - hs3006403; omega)
    exact sub3006406 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403
  ·
    have l3006738 := L4 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m4 hs3006403; omega)
    have l3006739 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3006403; omega) (by clear * - hs3006403; omega)
    exact sub3006740 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3006403
  ·
    have l3007404 := L6 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m6 hs3006403; omega)
    have l3007405 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3006403; omega) (by clear * - hs3006403; omega)
    have A3007406 := loc2u (s 0 - q)
    have w3007407 := Wc (s 0 - q) (s 0) (by ring)
    have w3007408 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007406 (by clear * - hq1 hs3006403; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j7 j8 j9 k7 p7 p8 p9 p0 g8 g9 w3006401 l3007404 w3007408 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3006401 l3007404 w3007407 w3007408 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3006401 l3007404 w3007408 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3006401 l3007404 w3007408 hR; omega); (next => clear * - j9 p9 p0 g9 w3007408 hR; omega); (next => clear * - j9 p9 p0 g9 w3007408 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g8 g9 w3007407 hR; omega))
  ·
    have l3007409 := L7 (0) (s 0 + q) (by clear * - hs3006403; omega) (by clear * - m7 hs3006403; omega)
    have l3007410 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3006403; omega) (by clear * - hs3006403; omega)
    have A3007411 := loc2t (s 6 + q)
    have w3007412 := Wc (s 6) (s 6 + q) (by ring)
    have w3007413 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3007414 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007411 (by clear * - m0 m1 m2 m3 m4 m5 hs3006403; omega) (by clear * - hq1 m6 hs3006403; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j6 j7 p7 g6 g7 w3007413 hR; omega); (next => clear * - j6 j7 p7 g6 g7 w3007413 hR; omega); (next => clear * - j6 j9 p9 p0 g6 g9 w3006402 l3007410 w3007413 hR; omega); (next => clear * - j6 j9 p9 p0 g6 g9 w3006402 l3007410 w3007413 hR; omega); (next => clear * - hR; omega)
    clear A3007411
    have l3007415 := L9 (0) (s 6 + q) (by clear * - hs3007414; omega) (by clear * - hs3007414; omega)
    have l3007416 := L9 (0) (s 6 + q - 1) (by clear * - hs3007414; omega) (by clear * - hs3007414; omega)
    have A3007417 := loc2t (s 7 + q)
    have w3007418 := Wc (s 7) (s 7 + q) (by ring)
    have w3007419 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3007417 (by clear * - m6 hs3007414; omega) (by clear * - hq1 hs3006403; omega); clear * - j6 j7 p7 g6 g7 w3007413 l3007416 w3007418 hR; omega)
theorem sub3342 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    (hs3299 : s 0 + q = (s 4 + 0 * K))
    (hs3339 : s 4 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3297 := Wc (s 0) (s 0 + q) (by ring)
  have w3298 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3333 := L4 (0) (s 0 + q) (by clear * - hs3299; omega) (by clear * - m4 hs3299; omega)
  have l3334 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3299; omega) (by clear * - hs3299; omega)
  have w3337 := Wc (s 4 - q) (s 4) (by ring)
  have w3338 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l3340 := L0 (0) (s 4 - q) (by clear * - hs3299; omega) (by clear * - m0 hs3299; omega)
  have l3341 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3299; omega) (by clear * - hs3299; omega)
  have A3343 := loc2t (s 7 + q)
  have w3344 := Wc (s 7) (s 7 + q) (by ring)
  have w3345 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3346 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) ∨ s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_16_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3343 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3299; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3345 hR; omega); (next => clear * - j7 g7 w3345 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w3344 w3345 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3344 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p0 g1 g3 g7 w3298 l3334 w3344 w3345 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g8 g9 w3344 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 g2 g7 w3344 w3345 hR; omega); (next => clear * - j3 j8 j9 p3 p8 p9 p0 g3 g8 g9 w3298 l3334 w3344 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3298 l3334 w3344 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3298 l3334 w3344 hR; omega)
  clear A3343
  rcases hs3346 with hs3346 | hs3346 | hs3346
  ·
    have l3347 := L8 (0) (s 7 + q) (by clear * - hs3346; omega) (by clear * - hs3346; omega)
    have l3348 := L8 (0) (s 7 + q - 1) (by clear * - hs3346; omega) (by clear * - hs3346; omega)
    have A3349 := loc2t (s 2 + q)
    have w3350 := Wc (s 2) (s 2 + q) (by ring)
    have w3351 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3352 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3349 (by clear * - m0 m1 hs3299; omega) (by clear * - m2 m3 m4 m5 m6 hs3346; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 p5 g2 g5 w3350 w3351 hR; omega); (next => clear * - j0 j3 j4 j6 j9 k4 p3 p4 p6 p7 p9 p0 g3 g6 g9 w3297 l3333 w3345 l3348 w3350 hR; omega); (next => clear * - j3 j9 p3 p7 p9 p0 g3 g9 w3298 l3334 w3345 l3348 w3350 hR; omega); (next => clear * - j3 j9 p3 p7 p9 p0 g3 g9 w3298 l3334 w3345 l3348 w3350 hR; omega); (next => clear * - j2 j7 p7 g2 g7 w3350 w3351 hR; omega); (next => clear * - j0 j3 j4 j7 j9 k4 p3 p4 p9 p0 g3 g7 g9 w3297 l3333 w3345 l3348 w3350 hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3298 l3334 w3350 hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3298 l3334 w3350 hR; omega)
    clear A3349
    have l3353 := L4 (0) (s 2 + q) (by clear * - hs3352; omega) (by clear * - hs3352; omega)
    have l3354 := L4 (0) (s 2 + q - 1) (by clear * - hs3352; omega) (by clear * - hs3352; omega)
    have A3355 := loc2t (s 1 + q)
    have w3356 := Wc (s 1) (s 1 + q) (by ring)
    have w3357 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3358 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs3299 hs3352; omega
    clear A3355
    have l3359 := L4 (0) (s 1 + q) (by clear * - hs3358; omega) (by clear * - hs3358; omega)
    have l3360 := L4 (0) (s 1 + q - 1) (by clear * - hs3358; omega) (by clear * - hs3358; omega)
    have A3361 := loc2t (s 3 + q)
    have w3362 := Wc (s 3) (s 3 + q) (by ring)
    have w3363 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3364 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3361 (by clear * - m1 m2 hs3358; omega) (by clear * - m3 m5 m6 hs3346 hs3358; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 j9 p6 p7 p9 p0 g6 g9 w3298 l3334 w3345 l3348 w3362 hR; omega); (next => clear * - j2 j5 p3 p5 g2 g5 w3351 l3354 w3363 hR; omega); (next => clear * - j2 j5 p3 p5 g2 g5 w3351 l3354 w3363 hR; omega); (next => clear * - j3 j9 p7 p9 p0 g3 g9 w3298 l3334 w3345 l3348 w3363 hR; omega); (next => clear * - j7 j9 p9 p0 g7 g9 w3298 l3334 w3345 l3348 w3362 hR; omega); (next => clear * - j0 j2 j5 j6 j7 j9 k6 p3 p5 p6 p7 p9 p0 g2 g5 g7 g9 w3297 l3333 w3345 l3348 w3351 l3354 w3363 hR; omega); (next => clear * - j3 j7 g3 g7 w3345 l3348 w3362 w3363 hR; omega); (next => clear * - j3 j9 p9 p0 g3 g9 w3298 l3334 w3363 hR; omega)
    clear A3361
    have l3365 := L4 (0) (s 3 + q) (by clear * - hs3364; omega) (by clear * - hs3364; omega)
    have l3366 := L4 (0) (s 3 + q - 1) (by clear * - hs3364; omega) (by clear * - hs3364; omega)
    have A3367 := loc2t (s 4 + q)
    have w3368 := Wc (s 4) (s 4 + q) (by ring)
    have w3369 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3367 (by clear * - hA m5 m6 m9 hlast hs3299 hs3346 hs3364; omega) (by clear * - m5 m6 hs3346 hs3364; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j5 j6 j7 j9 k6 p5 p6 p7 p9 p0 g5 g7 g9 w3297 l3333 w3345 l3348 w3368 hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3298 l3334 w3350 l3353 w3368 hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3298 l3334 w3350 l3353 w3368 hR; omega))
  ·
    have l3370 := L1 (1) (s 7 + q) (by clear * - hs3346; omega) (by clear * - m1 hs3346; omega)
    have l3371 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs3346; omega) (by clear * - hs3346; omega)
    have A3372 := loc2t (s 1 + q)
    have w3373 := Wc (s 1) (s 1 + q) (by ring)
    have w3374 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3375 : s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3372 (by clear * - m0 hs3299; omega) (by clear * - hq1 hs3346; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w3297 l3333 w3344 l3370 w3373 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j4 j5 j8 j9 k2 k4 p1 p2 p3 p4 p5 p8 p9 p0 g3 g5 g8 g9 w3344 l3370 w3373 w3374 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w3373 w3374 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w3344 w3345 l3370 l3371 w3373 hR; omega)
    clear A3372
    have l3376 := L5 (0) (s 1 + q) (by clear * - hs3375; omega) (by clear * - m5 hs3375; omega)
    have l3377 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs3299; omega) (by clear * - hs3375; omega)
    have A3378 := loc2t (s 3 + q)
    have w3379 := Wc (s 3) (s 3 + q) (by ring)
    have w3380 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3381 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3378 (by clear * - m1 m2 hs3375; omega) (by clear * - hq1 m3 hs3299; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j8 j9 k4 p4 p8 p9 p0 g3 g8 g9 w3297 l3333 w3344 l3370 w3373 l3376 w3380 hR; omega); (next => clear * - j3 j6 p6 g3 g6 w3379 w3380 hR; omega); (next => clear * - j0 j2 j3 j8 j9 k2 p2 p3 p7 p8 p9 p0 g3 g8 g9 w3344 w3345 l3370 l3371 w3379 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3298 l3334 w3379 hR; omega); (next => clear * - j0 j3 j4 j8 j9 k4 p4 p8 p9 p0 g3 g8 g9 w3297 l3333 w3380 hR; omega); (next => clear * - j3 j8 p8 g3 g8 w3379 w3380 hR; omega); (next => clear * - j3 j9 p9 p0 g3 g9 w3298 l3334 w3380 hR; omega); (next => clear * - j3 j9 p9 p0 g3 g9 w3298 l3334 w3380 hR; omega); (next => clear * - hR; omega)
    clear A3378
    have l3382 := L9 (0) (s 3 + q) (by clear * - hs3381; omega) (by clear * - hs3381; omega)
    have l3383 := L9 (0) (s 3 + q - 1) (by clear * - hs3381; omega) (by clear * - hs3381; omega)
    have A3384 := loc2t (s 4 + q)
    have w3385 := Wc (s 4) (s 4 + q) (by ring)
    have w3386 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3384 (by clear * - m3 hs3381; omega) (by clear * - hq1 hs3299; omega); clear * - j0 j2 j3 j8 j9 k2 p2 p3 p8 p9 p0 g3 g8 g9 w3297 w3298 l3333 l3334 w3344 l3370 w3385 hR; omega)
  ·
    have l3387 := L1 (1) (s 7 + q) (by clear * - hs3346; omega) (by clear * - hs3346; omega)
    have l3388 := L1 (1) (s 7 + q - 1) (by clear * - hs3346; omega) (by clear * - hs3346; omega)
    have A3389 := loc2t (s 1 + q)
    have w3390 := Wc (s 1) (s 1 + q) (by ring)
    have w3391 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3392 : s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3389 (by clear * - m0 hs3299; omega) (by clear * - hq1 hs3346; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w3297 l3333 w3344 l3387 w3390 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p6 p7 g1 g6 w3345 l3388 w3391 hR; omega); (next => clear * - j1 j6 p6 p7 g1 g6 w3345 l3388 w3391 hR; omega); (next => clear * - j0 j8 j9 p1 p7 p8 p9 p0 g0 g8 g9 w3344 w3345 l3387 l3388 w3391 hR; omega)
    clear A3389
    have l3393 := L5 (0) (s 1 + q) (by clear * - hs3392; omega) (by clear * - m5 hs3392; omega)
    have l3394 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs3299; omega) (by clear * - hs3392; omega)
    have A3395 := loc2t (s 2 + q)
    have w3396 := Wc (s 2) (s 2 + q) (by ring)
    have w3397 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3398 : s 2 + q = (s 9 + 0 * K) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3395 (by clear * - hs3346 hs3392; omega) (by clear * - hq1 m2 m3 hs3299; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j6 p2 p6 p7 g2 g6 w3345 l3388 w3396 hR; omega); (next => clear * - j3 j8 j9 p3 p7 p8 p9 p0 g3 g8 g9 w3298 l3334 w3344 w3345 l3387 l3388 w3396 hR; omega); (next => clear * - j3 j8 j9 p3 p7 p8 p9 p0 g3 g8 g9 w3298 l3334 w3344 w3345 l3387 l3388 w3396 hR; omega); (next => clear * - j2 j7 p2 g2 g7 w3345 l3388 w3396 hR; omega); (next => clear * - j2 j7 p2 g2 g7 w3345 l3388 w3396 hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3298 l3334 w3396 hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3298 l3334 w3396 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p2 p8 p9 g8 g9 w3344 l3387 w3397 hR; omega)
    clear A3395
    have l3399 := L9 (0) (s 2 + q) (by clear * - hs3398; omega) (by clear * - hq1 m2 m3 hs3299; omega)
    have l3400 := L8 (0) (s 2 + q - 1) (by clear * - m8 hs3398; omega) (by clear * - hs3398; omega)
    have A3401 := loc2t (s 3 + q)
    have w3402 := Wc (s 3) (s 3 + q) (by ring)
    have w3403 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3404 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 hs3299 hs3398; omega
    clear A3401
    have l3405 := L9 (0) (s 3 + q) (by clear * - hs3404; omega) (by clear * - hs3404; omega)
    have l3406 := L9 (0) (s 3 + q - 1) (by clear * - hs3404; omega) (by clear * - hs3404; omega)
    have A3407 := loc2t (s 4 + q)
    have w3408 := Wc (s 4) (s 4 + q) (by ring)
    have w3409 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3407 (by clear * - m3 hs3404; omega) (by clear * - hq1 hs3299; omega); clear * - j0 j2 j3 j8 j9 k2 p2 p3 p8 p9 p0 g3 g8 g9 w3297 w3298 l3333 l3334 w3344 l3387 w3408 hR; omega)

theorem sub3335 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    (hs3299 : s 0 + q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3297 := Wc (s 0) (s 0 + q) (by ring)
  have w3298 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3333 := L4 (0) (s 0 + q) (by clear * - hs3299; omega) (by clear * - m4 hs3299; omega)
  have l3334 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3299; omega) (by clear * - hs3299; omega)
  have A3336 := loc2u (s 4 - q)
  have w3337 := Wc (s 4 - q) (s 4) (by ring)
  have w3338 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs3339 : s 4 - q = (s 0 + 0 * K) := by clear * - hs3299; omega
  clear A3336
  have l3340 := L0 (0) (s 4 - q) (by clear * - hs3299; omega) (by clear * - m0 hs3299; omega)
  have l3341 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs3299; omega) (by clear * - hs3299; omega)
  exact sub3342 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3299 hs3339

theorem sub3295 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3296 := loc2t (s 0 + q)
  have w3297 := Wc (s 0) (s 0 + q) (by ring)
  have w3298 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3299 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3296 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w3297 hR; omega); (next => clear * - j1 p1 g1 w3297 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3297 w3298 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3297 w3298 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3297 w3298 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w3297 w3298 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3297 w3298 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g7 w3297 w3298 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3297 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3297 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3296
  rcases hs3299 with hs3299 | hs3299 | hs3299 | hs3299 | hs3299 | hs3299 | hs3299 | hs3299 | hs3299
  ·
    have l3300 := L0 (0) (s 0 + q) (by clear * - hs3299; omega) (by clear * - hs3299; omega)
    have l3301 := L0 (0) (s 0 + q - 1) (by clear * - hs3299; omega) (by clear * - hs3299; omega)
    have A3302 := loc2t (s 7 + q)
    have w3303 := Wc (s 7) (s 7 + q) (by ring)
    have w3304 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3305 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3302 (by clear * - hs3299; omega) (by clear * - m7 m8 m9 hlast hs3299; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3304 hR; omega); (next => clear * - j7 g7 w3304 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w3303 w3304 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3303 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w3303 w3304 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g7 w3298 l3301 w3303 hR; omega)
    clear A3302
    have l3306 := L8 (0) (s 7 + q) (by clear * - hs3305; omega) (by clear * - hs3305; omega)
    have l3307 := L8 (0) (s 7 + q - 1) (by clear * - hs3305; omega) (by clear * - hs3305; omega)
    have A3308 := loc2t (s 1 + q)
    have w3309 := Wc (s 1) (s 1 + q) (by ring)
    have w3310 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3308 (by clear * - hA m9 hlast hs3299 hs3305; omega) (by clear * - m1 m2 m3 m4 m5 m6 hs3305; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p2 p3 p4 p5 p6 p7 g1 g3 g5 g7 w3298 l3301 w3310 hR; omega); (next => clear * - j1 j7 g1 g7 w3304 l3307 w3309 w3310 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w3310 hR; omega))
  ·
    have l3311 := L2 (0) (s 0 + q) (by clear * - hs3299; omega) (by clear * - m2 hs3299; omega)
    have l3312 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3299; omega) (by clear * - hs3299; omega)
    have A3313 := loc2t (s 7 + q)
    have w3314 := Wc (s 7) (s 7 + q) (by ring)
    have w3315 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3316 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3313 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3299; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3315 hR; omega); (next => clear * - j7 g7 w3315 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w3314 w3315 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3314 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w3314 w3315 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g8 g9 w3314 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p2 p8 p9 p0 g8 g9 w3297 l3311 w3314 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3298 l3312 w3314 hR; omega)
    clear A3313
    have l3317 := L8 (0) (s 7 + q) (by clear * - hs3316; omega) (by clear * - hs3316; omega)
    have l3318 := L8 (0) (s 7 + q - 1) (by clear * - hs3316; omega) (by clear * - hs3316; omega)
    have A3319 := loc2t (s 2 + q)
    have w3320 := Wc (s 2) (s 2 + q) (by ring)
    have w3321 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3319 (by clear * - hA m0 m1 m9 hlast hs3299 hs3316; omega) (by clear * - m2 m3 m4 m5 m6 hs3316; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 j9 k4 k6 p3 p4 p5 p6 p7 p9 p0 g3 g5 g7 g9 w3297 l3311 w3315 l3318 w3320 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3297 l3311 w3320 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3297 l3311 w3320 hR; omega))
  ·
    have l3322 := L2 (0) (s 0 + q) (by clear * - hs3299; omega) (by clear * - hs3299; omega)
    have l3323 := L2 (0) (s 0 + q - 1) (by clear * - hs3299; omega) (by clear * - hs3299; omega)
    have A3324 := loc2t (s 7 + q)
    have w3325 := Wc (s 7) (s 7 + q) (by ring)
    have w3326 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3327 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3324 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3299; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3326 hR; omega); (next => clear * - j7 g7 w3326 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w3325 w3326 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3325 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w3325 w3326 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 g3 g5 g7 w3297 w3298 l3322 l3323 w3325 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p2 p8 p9 p0 g8 g9 w3297 l3322 w3325 hR; omega); (next => clear * - j0 j2 j8 j9 k2 p2 p8 p9 p0 g8 g9 w3297 l3322 w3325 hR; omega); (next => clear * - j1 j7 p1 g1 g7 w3297 l3322 w3325 w3326 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 g3 g5 g7 w3297 w3298 l3322 l3323 w3325 hR; omega)
    clear A3324
    have l3328 := L8 (0) (s 7 + q) (by clear * - hs3327; omega) (by clear * - hs3327; omega)
    have l3329 := L8 (0) (s 7 + q - 1) (by clear * - hs3327; omega) (by clear * - hs3327; omega)
    have A3330 := loc2t (s 3 + q)
    have w3331 := Wc (s 3) (s 3 + q) (by ring)
    have w3332 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3330 (by clear * - hA m3 m4 m5 m6 m9 hlast hs3299 hs3327; omega) (by clear * - m3 m4 m5 m6 hs3327; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 k4 k6 p4 p5 p6 p7 g3 g5 g7 w3297 w3298 l3322 l3323 w3332 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 k6 p4 p5 p6 p7 g3 g5 g7 w3297 w3298 l3322 l3323 w3332 hR; omega); (next => clear * - j0 j9 p3 p9 p0 g0 g9 w3297 l3322 w3332 hR; omega))
  ·
    have l3333 := L4 (0) (s 0 + q) (by clear * - hs3299; omega) (by clear * - m4 hs3299; omega)
    have l3334 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3299; omega) (by clear * - hs3299; omega)
    exact sub3335 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3299
  ·
    have l3410 := L4 (0) (s 0 + q) (by clear * - hs3299; omega) (by clear * - hs3299; omega)
    have l3411 := L4 (0) (s 0 + q - 1) (by clear * - hs3299; omega) (by clear * - hs3299; omega)
    have A3412 := loc2t (s 7 + q)
    have w3413 := Wc (s 7) (s 7 + q) (by ring)
    have w3414 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3415 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3412 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3299; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3414 hR; omega); (next => clear * - j7 g7 w3414 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w3413 w3414 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3413 hR; omega); (next => clear * - j0 j5 j6 j7 k6 p5 p6 p7 g5 g7 w3298 l3411 w3413 hR; omega); (next => clear * - j0 j5 j6 j7 k6 p5 p6 p7 g5 g7 w3298 l3411 w3413 hR; omega); (next => clear * - j0 j2 j3 j4 j8 j9 k2 k4 p2 p3 p4 p8 p9 p0 g3 g8 g9 w3297 w3298 l3410 l3411 w3413 hR; omega); (next => clear * - j0 j2 j3 j4 j8 j9 k2 k4 p2 p3 p4 p8 p9 p0 g3 g8 g9 w3297 w3298 l3410 l3411 w3413 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 g3 g5 g7 w3297 w3298 l3410 l3411 w3413 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 g3 g5 g7 w3297 w3298 l3410 l3411 w3413 hR; omega); (next => clear * - j0 j4 j8 j9 k4 p4 p8 p9 p0 g8 g9 w3297 l3410 w3413 hR; omega); (next => clear * - j0 j4 j8 j9 k4 p4 p8 p9 p0 g8 g9 w3297 l3410 w3413 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 g1 g3 g7 w3297 w3298 l3410 l3411 w3413 w3414 hR; omega); (next => clear * - j0 j5 j6 j7 k6 p5 p6 p7 g5 g7 w3297 w3298 l3410 l3411 w3413 hR; omega)
    clear A3412
    have l3416 := L8 (0) (s 7 + q) (by clear * - hs3415; omega) (by clear * - hs3415; omega)
    have l3417 := L8 (0) (s 7 + q - 1) (by clear * - hs3415; omega) (by clear * - hs3415; omega)
    have A3418 := loc2t (s 1 + q)
    have w3419 := Wc (s 1) (s 1 + q) (by ring)
    have w3420 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3421 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3418 (by clear * - m0 hs3299; omega) (by clear * - m1 m2 m3 m5 m6 hs3299 hs3415; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j4 j6 j9 k2 k4 p2 p3 p4 p6 p7 p9 p0 g3 g6 g9 w3297 w3298 l3410 l3411 w3414 l3417 w3419 hR; omega); (next => clear * - j0 j5 p1 p5 g0 g5 w3298 l3411 w3420 hR; omega); (next => clear * - j0 j5 p1 p5 g0 g5 w3298 l3411 w3420 hR; omega); (next => clear * - j0 j9 p1 p7 p9 p0 g0 g9 w3414 l3417 w3420 hR; omega); (next => clear * - j0 j9 p1 p7 p9 p0 g0 g9 w3414 l3417 w3420 hR; omega); (next => clear * - j0 j5 j6 j7 k6 p1 p5 p6 p7 g5 g7 w3298 l3411 w3420 hR; omega); (next => clear * - j0 j5 j6 j7 k6 p1 p5 p6 p7 g5 g7 w3298 l3411 w3420 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w3420 hR; omega)
    clear A3418
    have l3422 := L4 (0) (s 1 + q) (by clear * - hs3421; omega) (by clear * - hs3421; omega)
    have l3423 := L4 (0) (s 1 + q - 1) (by clear * - hs3421; omega) (by clear * - hs3421; omega)
    have A3424 := loc2t (s 2 + q)
    have w3425 := Wc (s 2) (s 2 + q) (by ring)
    have w3426 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3427 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3424 (by clear * - m0 m1 hs3299; omega) (by clear * - m2 m3 m5 m6 hs3415 hs3421; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w3419 l3422 w3425 hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w3419 l3422 w3425 hR; omega); (next => clear * - j0 j6 j9 p2 p6 p7 p9 p0 g0 g6 g9 w3297 l3410 w3414 l3417 w3419 l3422 w3426 hR; omega); (next => clear * - j0 j2 j9 p2 p7 p9 p0 g0 g2 g9 w3297 l3410 w3414 l3417 w3419 l3422 w3425 hR; omega); (next => clear * - j2 j7 p7 g2 g7 w3425 w3426 hR; omega); (next => clear * - j0 j2 j5 j6 j7 k6 p2 p5 p6 p7 g2 g5 g7 w3297 w3298 l3410 l3411 w3419 l3422 w3425 hR; omega); (next => clear * - j0 j7 j9 p2 p9 p0 g0 g7 g9 w3297 l3410 w3414 l3417 w3419 l3422 w3426 hR; omega); (next => clear * - j0 j2 j9 p2 p9 p0 g0 g2 g9 w3297 l3410 w3419 l3422 w3425 hR; omega)
    clear A3424
    have l3428 := L4 (0) (s 2 + q) (by clear * - hs3427; omega) (by clear * - hs3427; omega)
    have l3429 := L4 (0) (s 2 + q - 1) (by clear * - hs3427; omega) (by clear * - hs3427; omega)
    have A3430 := loc2t (s 3 + q)
    have w3431 := Wc (s 3) (s 3 + q) (by ring)
    have w3432 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3433 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3430 (by clear * - m0 m1 m2 hs3299; omega) (by clear * - m3 m5 m6 hs3415 hs3427; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j4 j6 j9 k4 p4 p6 p7 p9 p0 g6 g9 w3297 l3410 w3414 l3417 w3431 hR; omega); (next => clear * - j2 j5 p2 p3 p5 g2 g5 w3419 l3422 w3432 hR; omega); (next => clear * - j2 j5 p2 p3 p5 g2 g5 w3419 l3422 w3432 hR; omega); (next => clear * - j0 j2 j9 p2 p3 p7 p9 p0 g0 g2 g9 w3297 l3410 w3414 l3417 w3419 l3422 w3432 hR; omega); (next => clear * - j0 j2 j9 p2 p3 p7 p9 p0 g0 g2 g9 w3297 l3410 w3414 l3417 w3419 l3422 w3432 hR; omega); (next => clear * - j0 j2 j5 j6 j7 k6 p2 p3 p5 p6 p7 g2 g5 g7 w3297 w3298 l3410 l3411 w3419 l3422 w3432 hR; omega); (next => clear * - j3 j7 g3 g7 w3414 l3417 w3431 w3432 hR; omega); (next => clear * - j0 j2 j9 p2 p3 p9 p0 g0 g2 g9 w3297 l3410 w3419 l3422 w3432 hR; omega)
    clear A3430
    have l3434 := L4 (0) (s 3 + q) (by clear * - hs3433; omega) (by clear * - hs3433; omega)
    have l3435 := L4 (0) (s 3 + q - 1) (by clear * - hs3433; omega) (by clear * - hs3433; omega)
    have A3436 := loc2t (s 4 + q)
    have w3437 := Wc (s 4) (s 4 + q) (by ring)
    have w3438 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3439 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3436 (by clear * - hq1 hq2; omega) (by clear * - m5 m6 hs3415 hs3433; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 p5 g5 w3437 hR; omega); (next => clear * - j5 p5 g5 w3437 hR; omega); (next => clear * - j0 j9 p7 p9 p0 g0 g9 w3297 l3410 w3414 l3417 w3437 hR; omega); (next => clear * - j0 j9 p7 p9 p0 g0 g9 w3297 l3410 w3414 l3417 w3437 hR; omega); (next => clear * - j3 j7 p3 p4 p7 g3 g7 w3425 l3428 w3437 w3438 hR; omega); (next => clear * - j0 j5 j6 j7 k6 p5 p6 p7 g5 g7 w3297 w3298 l3410 l3411 w3437 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3297 l3410 w3437 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w3297 l3410 w3437 hR; omega)
    clear A3436
    have l3440 := L4 (0) (s 4 + q) (by clear * - hs3439; omega) (by clear * - hs3439; omega)
    have l3441 := L4 (0) (s 4 + q - 1) (by clear * - hs3439; omega) (by clear * - hs3439; omega)
    have A3442 := loc2t (s 5 + q)
    have w3443 := Wc (s 5) (s 5 + q) (by ring)
    have w3444 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3442 (by clear * - hA m0 m1 m2 m3 m9 hlast hs3415 hs3439; omega) (by clear * - m5 m6 hs3415; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j5 j6 j7 k6 p6 p7 g5 g7 w3297 w3298 l3410 l3411 w3444 hR; omega); (next => clear * - j5 j7 g5 g7 w3414 l3417 w3443 w3444 hR; omega); (next => clear * - j0 j9 p5 p9 p0 g0 g9 w3297 l3410 w3444 hR; omega))
  ·
    have l3445 := L6 (0) (s 0 + q) (by clear * - hs3299; omega) (by clear * - m6 hs3299; omega)
    have l3446 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3299; omega) (by clear * - hs3299; omega)
    have A3447 := loc2u (s 6 - q)
    have w3448 := Wc (s 6 - q) (s 6) (by ring)
    have w3449 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs3450 : s 6 - q = (s 0 + 0 * K) := by clear * - hs3299; omega
    clear A3447
    have l3451 := L0 (0) (s 6 - q) (by clear * - hs3299; omega) (by clear * - m0 hs3299; omega)
    have l3452 := L9 (-1) (s 6 - q - 1) (by clear * - m9 hlast hs3299; omega) (by clear * - hs3299; omega)
    have A3453 := loc2t (s 5 + q)
    have w3454 := Wc (s 5) (s 5 + q) (by ring)
    have w3455 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3456 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3453 (by clear * - m0 m1 m2 m3 m4 hs3299; omega) (by clear * - hq1 m5 hs3299; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3298 l3446 w3454 hR; omega); (next => clear * - j0 j5 j6 j8 j9 k6 p6 p8 p9 p0 g5 g8 g9 w3297 l3445 w3455 hR; omega); (next => clear * - j5 j8 p8 g5 g8 w3454 w3455 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3298 l3446 w3455 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3298 l3446 w3455 hR; omega); (next => clear * - hR; omega)
    clear A3453
    rcases hs3456 with hs3456 | hs3456
    ·
      have l3457 := L6 (0) (s 5 + q) (by clear * - hs3456; omega) (by clear * - hs3456; omega)
      have l3458 := L6 (0) (s 5 + q - 1) (by clear * - hs3456; omega) (by clear * - hs3456; omega)
      have A3459 := loc2t (s 1 + q)
      have w3460 := Wc (s 1) (s 1 + q) (by ring)
      have w3461 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3462 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs3299 hs3456; omega
      clear A3459
      have l3463 := L6 (0) (s 1 + q) (by clear * - hs3462; omega) (by clear * - hs3462; omega)
      have l3464 := L6 (0) (s 1 + q - 1) (by clear * - hs3462; omega) (by clear * - hs3462; omega)
      have A3465 := loc2t (s 2 + q)
      have w3466 := Wc (s 2) (s 2 + q) (by ring)
      have w3467 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3468 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 hs3456 hs3462; omega
      clear A3465
      have l3469 := L6 (0) (s 2 + q) (by clear * - hs3468; omega) (by clear * - hs3468; omega)
      have l3470 := L6 (0) (s 2 + q - 1) (by clear * - hs3468; omega) (by clear * - hs3468; omega)
      have A3471 := loc2t (s 3 + q)
      have w3472 := Wc (s 3) (s 3 + q) (by ring)
      have w3473 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3474 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 hs3456 hs3462; omega
      clear A3471
      have l3475 := L6 (0) (s 3 + q) (by clear * - hs3474; omega) (by clear * - hs3474; omega)
      have l3476 := L6 (0) (s 3 + q - 1) (by clear * - hs3474; omega) (by clear * - hs3474; omega)
      have A3477 := loc2t (s 4 + q)
      have w3478 := Wc (s 4) (s 4 + q) (by ring)
      have w3479 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3480 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 hs3456 hs3462; omega
      clear A3477
      have l3481 := L6 (0) (s 4 + q) (by clear * - hs3480; omega) (by clear * - hs3480; omega)
      have l3482 := L6 (0) (s 4 + q - 1) (by clear * - hs3480; omega) (by clear * - hs3480; omega)
      have A3483 := loc2t (s 7 + q)
      have w3484 := Wc (s 7) (s 7 + q) (by ring)
      have w3485 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_16_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3483 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3299; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3485 hR; omega); (next => clear * - j7 g7 w3485 hR; omega); (next => clear * - j5 j9 p7 p9 p0 g5 g9 w3298 l3446 w3455 l3458 w3485 hR; omega); (next => clear * - j5 j9 p7 p9 p0 g5 g9 w3298 l3446 w3455 l3458 w3485 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3484 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3460 l3463 w3484 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3460 l3463 w3484 hR; omega); (next => clear * - j5 j8 j9 p8 p9 p0 g5 g8 g9 w3298 l3446 w3455 l3458 w3460 l3463 w3484 hR; omega); (next => clear * - j5 j8 j9 p8 p9 p0 g5 g8 g9 w3298 l3446 w3455 l3458 w3460 l3463 w3484 hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w3472 l3475 w3484 hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w3472 l3475 w3484 hR; omega); (next => clear * - j5 j8 j9 p8 p9 p0 g5 g8 g9 w3298 l3446 w3455 l3458 w3472 l3475 w3484 hR; omega); (next => clear * - j5 j8 j9 p8 p9 p0 g5 g8 g9 w3298 l3446 w3455 l3458 w3472 l3475 w3484 hR; omega); (next => clear * - j5 j7 p5 p7 g5 g7 w3454 l3457 w3484 hR; omega); (next => clear * - j5 j7 p5 p7 g5 g7 w3454 l3457 w3484 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3298 l3446 w3484 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3298 l3446 w3484 hR; omega))
    ·
      have l3486 := L9 (0) (s 5 + q) (by clear * - hs3456; omega) (by clear * - hs3456; omega)
      have l3487 := L9 (0) (s 5 + q - 1) (by clear * - hs3456; omega) (by clear * - hs3456; omega)
      have A3488 := loc2t (s 6 + q)
      have w3489 := Wc (s 6) (s 6 + q) (by ring)
      have w3490 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3491 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m5 hs3299 hs3456; omega
      clear A3488
      have l3492 := L9 (0) (s 6 + q) (by clear * - hs3491; omega) (by clear * - hs3491; omega)
      have l3493 := L9 (0) (s 6 + q - 1) (by clear * - hs3491; omega) (by clear * - hs3491; omega)
      have A3494 := loc2t (s 7 + q)
      have w3495 := Wc (s 7) (s 7 + q) (by ring)
      have w3496 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_20_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3494 (by clear * - m5 m6 hs3456; omega) (by clear * - hq1 m7 m8 hs3456; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 j9 p8 p9 g8 g9 w3495 hR; omega); (next => clear * - j0 j7 p7 p0 g0 g7 w3489 l3492 w3495 hR; omega); (next => clear * - j0 j7 p7 p0 g0 g7 w3489 l3492 w3495 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j8 j9 k2 k4 p2 p3 p4 p5 p8 p9 p0 g3 g5 g8 g9 w3297 w3298 l3445 l3446 w3489 l3492 w3495 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w3297 l3445 w3495 w3496 hR; omega); (next => clear * - j2 j7 p2 g2 g7 w3495 w3496 hR; omega); (next => clear * - j0 j3 j4 j5 j7 k4 p3 p4 p5 p7 p0 g3 g5 g7 w3297 w3298 l3445 l3446 w3489 l3492 w3495 hR; omega); (next => clear * - j0 j4 j5 j8 j9 k4 p4 p5 p8 p9 p0 g5 g8 g9 w3297 w3298 l3445 l3446 w3489 l3492 w3495 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w3297 l3445 w3495 w3496 hR; omega); (next => clear * - j4 j7 p4 g4 g7 w3495 w3496 hR; omega); (next => clear * - j5 j7 p5 p7 p0 g5 g7 w3298 l3446 w3489 l3492 w3495 hR; omega))
  ·
    have l3497 := L6 (0) (s 0 + q) (by clear * - hs3299; omega) (by clear * - hs3299; omega)
    have l3498 := L6 (0) (s 0 + q - 1) (by clear * - hs3299; omega) (by clear * - hs3299; omega)
    have A3499 := loc2t (s 7 + q)
    have w3500 := Wc (s 7) (s 7 + q) (by ring)
    have w3501 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_16_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3499 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 hs3299; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3501 hR; omega); (next => clear * - j7 g7 w3501 hR; omega); (next => clear * - j0 j9 p7 p9 p0 g0 g9 w3297 l3497 w3501 hR; omega); (next => clear * - j0 j9 p7 p9 p0 g0 g9 w3297 l3497 w3501 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3500 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g7 w3298 l3498 w3500 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3298 l3498 w3500 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 j8 j9 k2 k4 k6 p2 p3 p4 p5 p6 p8 p9 p0 g3 g5 g8 g9 w3297 w3298 l3497 l3498 w3500 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w3297 l3497 w3500 w3501 hR; omega); (next => clear * - j2 j7 p2 g2 g7 w3500 w3501 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 g3 g5 g7 w3297 w3298 l3497 l3498 w3500 hR; omega); (next => clear * - j0 j4 j5 j6 j8 j9 k4 k6 p4 p5 p6 p8 p9 p0 g5 g8 g9 w3297 w3298 l3497 l3498 w3500 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w3297 l3497 w3500 w3501 hR; omega); (next => clear * - j4 j7 p4 g4 g7 w3500 w3501 hR; omega); (next => clear * - j0 j5 j6 j7 k6 p5 p6 p7 g5 g7 w3297 w3298 l3497 l3498 w3500 hR; omega); (next => clear * - j0 j6 j8 j9 k6 p6 p8 p9 p0 g8 g9 w3297 l3497 w3500 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w3297 l3497 w3500 w3501 hR; omega); (next => clear * - j7 p7 g7 w3500 hR; omega); (next => clear * - j7 p7 g7 w3500 hR; omega))
  ·
    have l3502 := L9 (0) (s 0 + q) (by clear * - hs3299; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega)
    have l3503 := L8 (0) (s 0 + q - 1) (by clear * - m8 hs3299; omega) (by clear * - hs3299; omega)
    have A3504 := loc2t (s 1 + q)
    have w3505 := Wc (s 1) (s 1 + q) (by ring)
    have w3506 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3507 : ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs3299; omega
    clear A3504
    have l3508 := L9 (0) (s 1 + q) (by clear * - hs3507; omega) (by clear * - hs3507; omega)
    have l3509 := L9 (0) (s 1 + q - 1) (by clear * - hs3507; omega) (by clear * - hs3507; omega)
    have A3510 := loc2t (s 2 + q)
    have w3511 := Wc (s 2) (s 2 + q) (by ring)
    have w3512 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3513 : ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 m8 hs3299 hs3507; omega
    clear A3510
    have l3514 := L9 (0) (s 2 + q) (by clear * - hs3513; omega) (by clear * - hs3513; omega)
    have l3515 := L9 (0) (s 2 + q - 1) (by clear * - hs3513; omega) (by clear * - hs3513; omega)
    have A3516 := loc2t (s 3 + q)
    have w3517 := Wc (s 3) (s 3 + q) (by ring)
    have w3518 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3519 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 m8 hs3299 hs3507; omega
    clear A3516
    have l3520 := L9 (0) (s 3 + q) (by clear * - hs3519; omega) (by clear * - hs3519; omega)
    have l3521 := L9 (0) (s 3 + q - 1) (by clear * - hs3519; omega) (by clear * - hs3519; omega)
    have A3522 := loc2t (s 4 + q)
    have w3523 := Wc (s 4) (s 4 + q) (by ring)
    have w3524 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3525 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 m8 hs3299 hs3507; omega
    clear A3522
    have l3526 := L9 (0) (s 4 + q) (by clear * - hs3525; omega) (by clear * - hs3525; omega)
    have l3527 := L9 (0) (s 4 + q - 1) (by clear * - hs3525; omega) (by clear * - hs3525; omega)
    have A3528 := loc2t (s 5 + q)
    have w3529 := Wc (s 5) (s 5 + q) (by ring)
    have w3530 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3531 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 m8 hs3299 hs3507; omega
    clear A3528
    have l3532 := L9 (0) (s 5 + q) (by clear * - hs3531; omega) (by clear * - hs3531; omega)
    have l3533 := L9 (0) (s 5 + q - 1) (by clear * - hs3531; omega) (by clear * - hs3531; omega)
    have A3534 := loc2t (s 6 + q)
    have w3535 := Wc (s 6) (s 6 + q) (by ring)
    have w3536 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3537 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 m8 hs3299 hs3507; omega
    clear A3534
    have l3538 := L9 (0) (s 6 + q) (by clear * - hs3537; omega) (by clear * - hs3537; omega)
    have l3539 := L9 (0) (s 6 + q - 1) (by clear * - hs3537; omega) (by clear * - hs3537; omega)
    have A3540 := loc2t (s 7 + q)
    have w3541 := Wc (s 7) (s 7 + q) (by ring)
    have w3542 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3540 (by clear * - m1 m2 m3 m4 m5 m6 hs3507; omega) (by clear * - hq1 m7 m8 hs3299; omega); clear * - j8 j9 p8 p9 g8 g9 w3541 hR; omega)
  ·
    have l3543 := L9 (0) (s 0 + q) (by clear * - hs3299; omega) (by clear * - hs3299; omega)
    have l3544 := L9 (0) (s 0 + q - 1) (by clear * - hs3299; omega) (by clear * - hs3299; omega)
    have A3545 := loc2t (s 1 + q)
    have w3546 := Wc (s 1) (s 1 + q) (by ring)
    have w3547 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3548 : ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs3299; omega
    clear A3545
    have l3549 := L9 (0) (s 1 + q) (by clear * - hs3548; omega) (by clear * - hs3548; omega)
    have l3550 := L9 (0) (s 1 + q - 1) (by clear * - hs3548; omega) (by clear * - hs3548; omega)
    have A3551 := loc2t (s 2 + q)
    have w3552 := Wc (s 2) (s 2 + q) (by ring)
    have w3553 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3554 : ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs3299; omega
    clear A3551
    have l3555 := L9 (0) (s 2 + q) (by clear * - hs3554; omega) (by clear * - hs3554; omega)
    have l3556 := L9 (0) (s 2 + q - 1) (by clear * - hs3554; omega) (by clear * - hs3554; omega)
    have A3557 := loc2t (s 3 + q)
    have w3558 := Wc (s 3) (s 3 + q) (by ring)
    have w3559 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3560 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs3299; omega
    clear A3557
    have l3561 := L9 (0) (s 3 + q) (by clear * - hs3560; omega) (by clear * - hs3560; omega)
    have l3562 := L9 (0) (s 3 + q - 1) (by clear * - hs3560; omega) (by clear * - hs3560; omega)
    have A3563 := loc2t (s 4 + q)
    have w3564 := Wc (s 4) (s 4 + q) (by ring)
    have w3565 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3566 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs3299; omega
    clear A3563
    have l3567 := L9 (0) (s 4 + q) (by clear * - hs3566; omega) (by clear * - hs3566; omega)
    have l3568 := L9 (0) (s 4 + q - 1) (by clear * - hs3566; omega) (by clear * - hs3566; omega)
    have A3569 := loc2t (s 5 + q)
    have w3570 := Wc (s 5) (s 5 + q) (by ring)
    have w3571 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3572 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs3299; omega
    clear A3569
    have l3573 := L9 (0) (s 5 + q) (by clear * - hs3572; omega) (by clear * - hs3572; omega)
    have l3574 := L9 (0) (s 5 + q - 1) (by clear * - hs3572; omega) (by clear * - hs3572; omega)
    have A3575 := loc2t (s 6 + q)
    have w3576 := Wc (s 6) (s 6 + q) (by ring)
    have w3577 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3578 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs3299; omega
    clear A3575
    have l3579 := L9 (0) (s 6 + q) (by clear * - hs3578; omega) (by clear * - hs3578; omega)
    have l3580 := L9 (0) (s 6 + q - 1) (by clear * - hs3578; omega) (by clear * - hs3578; omega)
    have A3581 := loc2t (s 7 + q)
    have w3582 := Wc (s 7) (s 7 + q) (by ring)
    have w3583 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3581 (by clear * - m0 m1 m2 m3 m4 m5 m6 hs3299; omega) (by clear * - hq1 m7 m8 hs3299; omega); clear * - j8 j9 p8 p9 g8 g9 w3582 hR; omega)

end J10CycleWords
