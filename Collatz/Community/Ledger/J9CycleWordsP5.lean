import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 5

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
--+-+----, --+-+---+, --+-+--+-, --+-+--++, --+-+-+--, --+-+-+-+, --+-+-++-, --+-+-+++, --+-++---, --+-++--+, --+-++-+-, --+-++-++, --+-+++--, --+-+++-+, --+-++++-, --+-+++++ of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub2455 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A2456 := loc2t (s 2 + q)
  have w2457 := Wc (s 2) (s 2 + q) (by ring)
  have w2458 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs2459 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j6 j7 j8 k3 p1 p2 p3 p5 p6 p7 p8 p0 g0 g1 g2 g5 g6 g7 g8 w2457 w2458 A2456; rcases A2456 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2456
  rcases hs2459 with hs2459 | hs2459
  ·
    have l2460 := L3 (0) (s 2 + q) (by clear * - hs2459; omega) (by clear * - hs2459; omega)
    have l2461 := L3 (0) (s 2 + q - 1) (by clear * - hs2459; omega) (by clear * - hs2459; omega)
    have A2462 := loc2t (s 4 + q)
    have w2463 := Wc (s 4) (s 4 + q) (by ring)
    have w2464 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j5 j6 j7 j8 p1 p2 p4 p5 p6 p7 p8 p0 g0 g1 g5 g6 g7 g8 w2457 w2458 hs2459 l2460 l2461 w2463 w2464 A2462; rcases A2462 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2465 := L0 (1) (s 2 + q) (by clear * - hs2459; omega) (by clear * - hs2459; omega)
    have l2466 := L0 (1) (s 2 + q - 1) (by clear * - hs2459; omega) (by clear * - hs2459; omega)
    have A2467 := loc2t (s 4 + q)
    have w2468 := Wc (s 4) (s 4 + q) (by ring)
    have w2469 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j5 j6 j7 j8 p1 p5 p6 p7 p8 p0 g0 g1 g5 g6 g7 g8 hs2459 w2468 A2467; rcases A2467 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2470 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A2471 := loc2t (s 8 + q)
  have w2472 := Wc (s 8) (s 8 + q) (by ring)
  have w2473 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs2474 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) ∨ s 8 + q = (s 4 + 1 * K) ∨ ((s 6 + 1 * K) < s 8 + q ∧ s 8 + q < (s 7 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j5 j6 j7 j8 p1 p3 p5 p6 p7 p8 p0 g0 g1 g3 g5 g6 g7 g8 w2472 w2473 A2471; rcases A2471 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2471
  rcases hs2474 with hs2474 | hs2474 | hs2474 | hs2474 | hs2474 | hs2474
  ·
    have l2475 := L0 (1) (s 8 + q) (by clear * - hs2474; omega) (by clear * - hs2474; omega)
    have l2476 := L0 (1) (s 8 + q - 1) (by clear * - hs2474; omega) (by clear * - hs2474; omega)
    have A2477 := loc2t (s 4 + q)
    have w2478 := Wc (s 4) (s 4 + q) (by ring)
    have w2479 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2480 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j4 j5 j6 j7 p5 p6 p7 p8 g4 g5 g6 g7 w2472 w2473 hs2474 l2475 l2476 w2478 w2479 A2477; rcases A2477 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2477
    have l2481 := L5 (0) (s 4 + q) (by clear * - hs2480; omega) (by clear * - hs2480; omega)
    have l2482 := L5 (0) (s 4 + q - 1) (by clear * - hs2480; omega) (by clear * - hs2480; omega)
    have A2483 := loc2t (s 1 + q)
    have w2484 := Wc (s 1) (s 1 + q) (by ring)
    have w2485 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m6 m7 m8 hlast j1 j4 j6 j7 p1 p6 p7 p8 g1 g4 g6 g7 w2473 hs2474 l2476 w2479 hs2480 l2482 w2484 A2483; rcases A2483 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2486 := L2 (1) (s 8 + q) (by clear * - hs2474; omega) (by clear * - m2 hs2474; omega)
    have l2487 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs2474; omega) (by clear * - hs2474; omega)
    have A2488 := loc2u (s 2 - q)
    have w2489 := Wc (s 2 - q) (s 2) (by ring)
    have w2490 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs2491 : s 2 - q = (s 8 - 1 * K) := by clear * - hs2474; omega
    clear A2488
    have l2492 := L8 (-1) (s 2 - q) (by clear * - hs2474; omega) (by clear * - m8 hlast hs2474; omega)
    have l2493 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hs2474; omega) (by clear * - hs2474; omega)
    have A2494 := loc2t (s 2 + q)
    have w2495 := Wc (s 2) (s 2 + q) (by ring)
    have w2496 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2497 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 4 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m8 hlast j2 j5 j6 j7 p2 p5 p6 p7 p8 g2 g5 g6 g7 w2473 l2487 hs2491 w2495 w2496 A2494; rcases A2494 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2494
    rcases hs2497 with hs2497 | hs2497 | hs2497 | hs2497
    ·
      have l2498 := L3 (0) (s 2 + q) (by clear * - hs2497; omega) (by clear * - hs2497; omega)
      have l2499 := L3 (0) (s 2 + q - 1) (by clear * - hs2497; omega) (by clear * - hs2497; omega)
      have A2500 := loc2t (s 4 + q)
      have w2501 := Wc (s 4) (s 4 + q) (by ring)
      have w2502 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j5 j6 j7 k1 p1 p2 p4 p5 p6 p7 p8 p0 g5 g6 g7 w2473 l2487 hs2491 w2496 hs2497 l2499 w2501 w2502 A2500; rcases A2500 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l2503 := L4 (0) (s 2 + q) (by clear * - hs2497; omega) (by clear * - m4 hs2497; omega)
      have l2504 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs2497; omega) (by clear * - hs2497; omega)
      have A2505 := loc2t (s 0 + q)
      have w2506 := Wc (s 0) (s 0 + q) (by ring)
      have w2507 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2508 : s 0 + q = (s 3 + 0 * K) := by clear * - m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j5 j6 j7 k1 p1 p2 p5 p6 p7 p8 g1 g5 g6 g7 w2473 hs2474 l2487 w2495 w2496 hs2497 l2503 l2504 w2506 w2507 A2505; rcases A2505 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2505
      have l2509 := L3 (0) (s 0 + q) (by clear * - hs2508; omega) (by clear * - m0 m1 hs2497; omega)
      have l2510 := L2 (0) (s 0 + q - 1) (by clear * - m8 hlast hs2474; omega) (by clear * - hs2508; omega)
      have A2511 := loc2t (s 1 + q)
      have w2512 := Wc (s 1) (s 1 + q) (by ring)
      have w2513 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2514 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 hs2497 hs2508; omega
      clear A2511
      have l2515 := L3 (0) (s 1 + q) (by clear * - hs2514; omega) (by clear * - hs2514; omega)
      have l2516 := L3 (0) (s 1 + q - 1) (by clear * - hs2514; omega) (by clear * - hs2514; omega)
      have A2517 := loc2t (s 3 + q)
      have w2518 := Wc (s 3) (s 3 + q) (by ring)
      have w2519 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2520 : s 3 + q = (s 6 + 0 * K) := by clear * - m4 m5 m6 m7 m8 hlast j5 j6 j7 p2 p3 p5 p6 p7 p8 g5 g6 g7 w2473 hs2474 l2487 w2495 w2496 hs2497 l2503 l2504 hs2508 hs2514 w2518 w2519 A2517; rcases A2517 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2517
      have l2521 := L6 (0) (s 3 + q) (by clear * - hs2520; omega) (by clear * - m6 hs2520; omega)
      have l2522 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs2520; omega) (by clear * - hs2520; omega)
      have A2523 := loc2t (s 4 + q)
      have w2524 := Wc (s 4) (s 4 + q) (by ring)
      have w2525 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (clear * - hA m5 m6 m7 m8 hlast j0 j3 j5 j6 j7 k3 p2 p3 p5 p6 p7 p8 p0 g5 g6 g7 w2472 w2473 hs2474 l2486 l2487 w2496 hs2497 l2504 hs2508 hs2514 hs2520 w2524 A2523; rcases A2523 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l2526 := L6 (0) (s 2 + q) (by clear * - hs2497; omega) (by clear * - hs2497; omega)
      have l2527 := L6 (0) (s 2 + q - 1) (by clear * - hs2497; omega) (by clear * - hs2497; omega)
      have A2528 := loc2t (s 4 + q)
      have w2529 := Wc (s 4) (s 4 + q) (by ring)
      have w2530 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2531 : s 4 + q = (s 8 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m8 hlast j0 j3 j5 j6 j7 p2 p3 p4 p5 p6 p7 p0 g0 g3 g5 g6 g7 hs2474 w2495 w2496 hs2497 l2526 l2527 w2529 w2530 A2528; rcases A2528 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2528
      have l2532 := L8 (0) (s 4 + q) (by clear * - hs2531; omega) (by clear * - m8 hlast hs2531; omega)
      have l2533 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs2531; omega) (by clear * - hs2531; omega)
      have A2534 := loc2u (s 4 - q)
      have w2535 := Wc (s 4 - q) (s 4) (by ring)
      have w2536 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (clear * - hq1 m0 m1 m8 hlast j0 j3 j5 j6 j7 k6 p2 p3 p4 p5 p6 p7 p0 g3 g5 g6 g7 hs2474 w2495 w2496 l2526 l2527 hs2531 w2535 w2536 A2534; rcases A2534 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l2537 := L7 (0) (s 2 + q) (by clear * - hs2497; omega) (by clear * - hs2497; omega)
      have l2538 := L7 (0) (s 2 + q - 1) (by clear * - hs2497; omega) (by clear * - hs2497; omega)
      have A2539 := loc2t (s 4 + q)
      have w2540 := Wc (s 4) (s 4 + q) (by ring)
      have w2541 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j1 j5 j6 j7 p1 p5 p6 p7 p0 g0 g1 g5 g6 g7 w2472 l2486 hs2491 w2495 hs2497 l2537 w2540 A2539; rcases A2539 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2542 := L2 (1) (s 8 + q) (by clear * - hs2474; omega) (by clear * - hs2474; omega)
    have l2543 := L2 (1) (s 8 + q - 1) (by clear * - hs2474; omega) (by clear * - hs2474; omega)
    have A2544 := loc2t (s 4 + q)
    have w2545 := Wc (s 4) (s 4 + q) (by ring)
    have w2546 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j6 j7 k1 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g6 g7 w2472 w2473 hs2474 l2542 l2543 w2545 w2546 A2544; rcases A2544 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2547 := L3 (1) (s 8 + q) (by clear * - hs2474; omega) (by clear * - hs2474; omega)
    have l2548 := L3 (1) (s 8 + q - 1) (by clear * - hs2474; omega) (by clear * - hs2474; omega)
    have A2549 := loc2t (s 2 + q)
    have w2550 := Wc (s 2) (s 2 + q) (by ring)
    have w2551 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m4 m5 m8 hlast j0 j1 j3 j4 j5 j7 k5 p1 p2 p3 p4 p5 p7 p0 g0 g1 g3 g4 g7 w2472 hs2474 l2547 w2550 w2551 A2549; rcases A2549 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2552 := L4 (1) (s 8 + q) (by clear * - hs2474; omega) (by clear * - m4 hs2474; omega)
    have l2553 := L3 (1) (s 8 + q - 1) (by clear * - m3 hs2474; omega) (by clear * - hs2474; omega)
    have A2554 := loc2t (s 4 + q)
    have w2555 := Wc (s 4) (s 4 + q) (by ring)
    have w2556 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m8 hlast j5 j6 j7 p4 p5 p6 p7 p8 g5 g6 g7 w2473 hs2474 l2553 w2555 w2556 A2554; rcases A2554 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2557 := L6 (1) (s 8 + q) (by clear * - hs2474; omega) (by clear * - hs2474; omega)
    have l2558 := L6 (1) (s 8 + q - 1) (by clear * - hs2474; omega) (by clear * - hs2474; omega)
    have A2559 := loc2t (s 2 + q)
    have w2560 := Wc (s 2) (s 2 + q) (by ring)
    have w2561 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2562 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 p1 p2 p0 g0 g1 w2472 hs2474 l2557 w2561 A2559; rcases A2559 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2559
    have l2563 := L7 (0) (s 2 + q) (by clear * - hs2562; omega) (by clear * - hs2562; omega)
    have l2564 := L7 (0) (s 2 + q - 1) (by clear * - hs2562; omega) (by clear * - hs2562; omega)
    have A2565 := loc2t (s 3 + q)
    have w2566 := Wc (s 3) (s 3 + q) (by ring)
    have w2567 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2568 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m2 m3 m4 m5 hs2474 hs2562; omega
    clear A2565
    have l2569 := L7 (0) (s 3 + q) (by clear * - hs2568; omega) (by clear * - hs2568; omega)
    have l2570 := L7 (0) (s 3 + q - 1) (by clear * - hs2568; omega) (by clear * - hs2568; omega)
    have A2571 := loc2t (s 4 + q)
    have w2572 := Wc (s 4) (s 4 + q) (by ring)
    have w2573 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 j5 j6 p1 p2 p5 p6 p0 g0 g1 g5 g6 w2472 hs2474 l2557 w2561 l2564 w2572 A2571; rcases A2571 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2574 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A2575 := loc2t (s 7 + q)
  have w2576 := Wc (s 7) (s 7 + q) (by ring)
  have w2577 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs2578 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) ∨ s 7 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) ∨ s 7 + q = (s 4 + 1 * K) ∨ ((s 5 + 1 * K) < s 7 + q ∧ s 7 + q < (s 6 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j5 j6 j7 j8 p1 p3 p5 p6 p7 p8 p0 g0 g1 g3 g5 g6 g7 g8 w2576 w2577 A2575; rcases A2575 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2575
  rcases hs2578 with hs2578 | hs2578 | hs2578 | hs2578 | hs2578 | hs2578
  ·
    have l2579 := L8 (0) (s 7 + q) (by clear * - hs2578; omega) (by clear * - hs2578; omega)
    have l2580 := L8 (0) (s 7 + q - 1) (by clear * - hs2578; omega) (by clear * - hs2578; omega)
    have A2581 := loc2t (s 2 + q)
    have w2582 := Wc (s 2) (s 2 + q) (by ring)
    have w2583 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2584 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j5 j6 j7 k3 p1 p2 p3 p5 p6 p7 p0 g0 g1 g2 g5 g6 g7 w2577 hs2578 l2580 w2582 w2583 A2581; rcases A2581 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2581
    have l2585 := L3 (0) (s 2 + q) (by clear * - hs2584; omega) (by clear * - hs2584; omega)
    have l2586 := L3 (0) (s 2 + q - 1) (by clear * - hs2584; omega) (by clear * - hs2584; omega)
    have A2587 := loc2t (s 3 + q)
    have w2588 := Wc (s 3) (s 3 + q) (by ring)
    have w2589 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2590 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m4 m5 m6 m7 j0 j1 j5 j6 j7 p1 p2 p5 p6 p7 p0 g0 g1 g5 g6 g7 w2577 hs2578 l2580 w2583 hs2584 l2586 w2588 A2587; rcases A2587 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2587
    have l2591 := L3 (0) (s 3 + q) (by clear * - hs2590; omega) (by clear * - hs2590; omega)
    have l2592 := L3 (0) (s 3 + q - 1) (by clear * - hs2590; omega) (by clear * - hs2590; omega)
    have A2593 := loc2t (s 0 + q)
    have w2594 := Wc (s 0) (s 0 + q) (by ring)
    have w2595 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m6 m7 j0 j1 p1 p2 g0 g1 hs2578 w2583 l2586 hs2590 w2595 A2593; rcases A2593 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2596 := L2 (1) (s 7 + q) (by clear * - hs2578; omega) (by clear * - m2 hs2578; omega)
    have l2597 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs2578; omega) (by clear * - hs2578; omega)
    have A2598 := loc2t (s 2 + q)
    have w2599 := Wc (s 2) (s 2 + q) (by ring)
    have w2600 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m7 m8 hlast j0 j1 j3 j4 j8 k3 p1 p2 p3 p4 p7 p8 p0 g0 g1 g4 g8 w2576 w2577 hs2578 l2596 l2597 w2599 w2600 A2598; rcases A2598 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2601 := L2 (1) (s 7 + q) (by clear * - hs2578; omega) (by clear * - hs2578; omega)
    have l2602 := L2 (1) (s 7 + q - 1) (by clear * - hs2578; omega) (by clear * - hs2578; omega)
    have A2603 := loc2t (s 1 + q)
    have w2604 := Wc (s 1) (s 1 + q) (by ring)
    have w2605 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m3 m4 m5 m7 m8 hlast j0 j1 j3 j5 j6 j8 k3 p1 p3 p5 p6 p7 p8 p0 g0 g1 g5 g6 g8 w2576 w2577 hs2578 l2601 l2602 w2604 A2603; rcases A2603 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2606 := L3 (1) (s 7 + q) (by clear * - hs2578; omega) (by clear * - hs2578; omega)
    have l2607 := L3 (1) (s 7 + q - 1) (by clear * - hs2578; omega) (by clear * - hs2578; omega)
    have A2608 := loc2t (s 1 + q)
    have w2609 := Wc (s 1) (s 1 + q) (by ring)
    have w2610 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m4 m5 m7 m8 hlast j0 j1 j4 j5 j8 k5 p1 p4 p5 p7 p8 p0 g0 g1 g4 g8 w2576 w2577 hs2578 l2606 l2607 w2609 A2608; rcases A2608 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2611 := L4 (1) (s 7 + q) (by clear * - hs2578; omega) (by clear * - m4 hs2578; omega)
    have l2612 := L3 (1) (s 7 + q - 1) (by clear * - m3 hs2578; omega) (by clear * - hs2578; omega)
    have A2613 := loc2t (s 2 + q)
    have w2614 := Wc (s 2) (s 2 + q) (by ring)
    have w2615 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2616 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m7 m8 hlast j0 j1 j5 j8 k5 p1 p2 p5 p8 p0 g0 g1 g8 w2576 hs2578 l2611 w2615 A2613; rcases A2613 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2613
    have l2617 := L6 (0) (s 2 + q) (by clear * - hs2616; omega) (by clear * - hs2616; omega)
    have l2618 := L6 (0) (s 2 + q - 1) (by clear * - hs2616; omega) (by clear * - hs2616; omega)
    have A2619 := loc2t (s 3 + q)
    have w2620 := Wc (s 3) (s 3 + q) (by ring)
    have w2621 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2622 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m2 m3 hs2578 hs2616; omega
    clear A2619
    have l2623 := L6 (0) (s 3 + q) (by clear * - hs2622; omega) (by clear * - hs2622; omega)
    have l2624 := L6 (0) (s 3 + q - 1) (by clear * - hs2622; omega) (by clear * - hs2622; omega)
    have A2625 := loc2t (s 4 + q)
    have w2626 := Wc (s 4) (s 4 + q) (by ring)
    have w2627 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m5 m7 m8 hlast j5 j6 p5 p6 g5 g6 hs2578 hs2616 w2626 A2625; rcases A2625 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2628 := L5 (1) (s 7 + q) (by clear * - hs2578; omega) (by clear * - hs2578; omega)
    have l2629 := L5 (1) (s 7 + q - 1) (by clear * - hs2578; omega) (by clear * - hs2578; omega)
    have A2630 := loc2t (s 1 + q)
    have w2631 := Wc (s 1) (s 1 + q) (by ring)
    have w2632 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m7 m8 hlast j0 j1 j6 j8 k6 p1 p6 p8 p0 g0 g1 g8 w2576 hs2578 l2628 w2631 A2630; rcases A2630 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2653 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs2637 : s 0 + q = (s 3 + 0 * K))
    (hs2650 : s 3 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w2635 := Wc (s 0) (s 0 + q) (by ring)
  have w2636 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l2644 := L3 (0) (s 0 + q) (by clear * - hs2637; omega) (by clear * - m3 hs2637; omega)
  have l2645 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2637; omega) (by clear * - hs2637; omega)
  have w2648 := Wc (s 3 - q) (s 3) (by ring)
  have w2649 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l2651 := L0 (0) (s 3 - q) (by clear * - hs2637; omega) (by clear * - m0 hs2637; omega)
  have l2652 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs2637; omega) (by clear * - hs2637; omega)
  have A2654 := loc2t (s 8 + q)
  have w2655 := Wc (s 8) (s 8 + q) (by ring)
  have w2656 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs2657 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j8 p1 p0 g0 g1 g8 hs2637 w2655 w2656 A2654; rcases A2654 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2654
  rcases hs2657 with hs2657 | hs2657 | hs2657
  ·
    have l2658 := L0 (1) (s 8 + q) (by clear * - hs2657; omega) (by clear * - hs2657; omega)
    have l2659 := L0 (1) (s 8 + q - 1) (by clear * - hs2657; omega) (by clear * - hs2657; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2655 l2658; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w2655 l2658; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2655 l2658; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w2655 l2658; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k6 p3 p4 p5 p6 p7 p8 p0 g4 g7 g8 w2636 l2645 w2655 l2658; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2655 l2658; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w2655 l2658; omega
    have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k6 p3 p4 p5 p6 p7 p8 p0 g4 g7 g8 w2636 l2645 w2655 l2658; omega
    have e8 : v 8 = 1 := by clear * - j8 g8 w2655 w2656 l2658 l2659; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
  ·
    have l2660 := L2 (1) (s 8 + q) (by clear * - hs2657; omega) (by clear * - m8 hlast hs2637; omega)
    have l2661 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs2657; omega) (by clear * - hs2657; omega)
    have A2662 := loc2t (s 2 + q)
    have w2663 := Wc (s 2) (s 2 + q) (by ring)
    have w2664 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2665 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m3 m4 m8 hlast j1 j4 j7 j8 p1 p2 p4 p7 p8 p0 g1 g4 g7 g8 w2635 w2636 hs2637 l2644 l2645 hs2657 w2663 w2664 A2662; rcases A2662 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2662
    rcases hs2665 with hs2665 | hs2665 | hs2665 | hs2665 | hs2665
    ·
      have l2666 := L3 (0) (s 2 + q) (by clear * - hs2665; omega) (by clear * - hs2665; omega)
      have l2667 := L3 (0) (s 2 + q - 1) (by clear * - hs2665; omega) (by clear * - hs2665; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w2636 l2645 w2663 w2664 l2666 l2667; omega
      have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2635 l2644 w2664 l2667; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w2663 w2664 l2666 l2667; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w2636 l2645 w2663 w2664 l2666 l2667; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k6 p1 p2 p4 p5 p6 p7 p8 g1 g4 g7 w2636 l2645 w2656 l2661 w2663 w2664 l2666 l2667; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w2636 l2645 w2663 w2664 l2666 l2667; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w2636 l2645 w2663 w2664 l2666 l2667; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k6 p1 p2 p4 p5 p6 p7 p8 g1 g4 g7 w2636 l2645 w2656 l2661 w2663 w2664 l2666 l2667; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j4 j5 j6 j7 j8 k5 k6 p1 p2 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w2636 l2645 w2663 w2664 l2666 l2667; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
    ·
      have l2668 := L4 (0) (s 2 + q) (by clear * - hs2665; omega) (by clear * - m4 hs2665; omega)
      have l2669 := L3 (0) (s 2 + q - 1) (by clear * - m0 m1 hs2637; omega) (by clear * - hs2665; omega)
      have A2670 := loc2t (s 1 + q)
      have w2671 := Wc (s 1) (s 1 + q) (by ring)
      have w2672 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2673 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 hs2637 hs2665; omega
      clear A2670
      have l2674 := L3 (0) (s 1 + q) (by clear * - hs2673; omega) (by clear * - hs2673; omega)
      have l2675 := L3 (0) (s 1 + q - 1) (by clear * - hs2673; omega) (by clear * - hs2673; omega)
      have A2676 := loc2t (s 4 + q)
      have w2677 := Wc (s 4) (s 4 + q) (by ring)
      have w2678 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2679 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hA m0 m4 m5 m6 m7 m8 hlast j0 j1 j4 p1 p2 p4 p0 g0 g1 g4 w2635 l2644 hs2657 w2664 hs2665 l2669 hs2673 w2677 w2678 A2676; rcases A2676 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2676
      have l2680 := L0 (1) (s 4 + q) (by clear * - hs2679; omega) (by clear * - hs2679; omega)
      have l2681 := L0 (1) (s 4 + q - 1) (by clear * - hs2679; omega) (by clear * - hs2679; omega)
      have A2682 := loc2t (s 3 + q)
      have w2683 := Wc (s 3) (s 3 + q) (by ring)
      have w2684 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2685 : s 3 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ s 3 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m4 m5 m6 m8 hlast j0 j1 j4 j5 j6 p1 p2 p3 p4 p5 p6 p0 g0 g1 g4 g5 g6 hs2637 hs2657 w2663 w2664 hs2665 l2668 l2669 hs2673 hs2679 w2683 w2684 A2682; rcases A2682 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2682
      rcases hs2685 with hs2685 | hs2685 | hs2685 | hs2685
      ·
        have l2686 := L5 (0) (s 3 + q) (by clear * - hs2685; omega) (by clear * - m5 hs2685; omega)
        have l2687 := L4 (0) (s 3 + q - 1) (by clear * - m2 hs2665; omega) (by clear * - hs2685; omega)
        have A2688 := loc2t (s 7 + q)
        have w2689 := Wc (s 7) (s 7 + q) (by ring)
        have w2690 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs2691 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m4 m5 m6 m7 m8 hlast j1 j6 p1 p2 p6 p7 g1 g6 hs2657 w2664 l2669 hs2673 hs2679 w2683 hs2685 l2686 w2690 A2688; rcases A2688 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A2688
        have l2692 := L1 (1) (s 7 + q) (by clear * - hs2691; omega) (by clear * - hs2691; omega)
        have l2693 := L1 (1) (s 7 + q - 1) (by clear * - hs2691; omega) (by clear * - hs2691; omega)
        have A2694 := loc2u (s 0 - q)
        have w2695 := Wc (s 0 - q) (s 0) (by ring)
        have w2696 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
        exfalso; (clear * - m5 m6 m8 hlast j0 j1 p1 p2 g0 g1 hs2637 hs2657 w2664 hs2665 l2669 hs2673 hs2679 hs2685 w2696 A2694; rcases A2694 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
      ·
        have l2697 := L5 (0) (s 3 + q) (by clear * - hs2685; omega) (by clear * - hs2685; omega)
        have l2698 := L5 (0) (s 3 + q - 1) (by clear * - hs2685; omega) (by clear * - hs2685; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p3 g0 g1 w2636 l2645 w2664 l2669 w2683 w2684 l2697 l2698; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2635 l2644 w2664 l2669; omega
        have e2 : v 2 = 1 := by clear * - j2 p3 g2 w2664 l2669 w2683 w2684 l2697 l2698; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p3 g1 g3 w2636 l2645 w2664 l2669 w2683 w2684 l2697 l2698; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 g4 w2635 l2644 w2677 l2680; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p3 g1 g5 w2636 l2645 w2664 l2669 w2683 w2684 l2697 l2698; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p3 g1 g6 w2636 l2645 w2664 l2669 w2683 w2684 l2697 l2698; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j6 j7 k6 p1 p3 p6 p7 p8 g1 g7 w2636 l2645 w2656 l2661 w2684 l2698; omega
        have e8 : v 8 = 1 := by clear * - j0 j1 j6 j7 j8 k6 p1 p2 p3 p6 p7 p8 p0 g1 g7 g8 w2636 l2645 w2664 l2669 w2683 w2684 l2697 l2698; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
      ·
        have l2699 := L6 (0) (s 3 + q) (by clear * - hs2685; omega) (by clear * - m6 hs2685; omega)
        have l2700 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs2685; omega) (by clear * - hs2685; omega)
        have e0 : v 0 = -1 := by clear * - j0 j5 p3 p5 g0 g5 w2636 l2645 w2677 l2680 w2684 l2700; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2635 l2644 w2664 l2669; omega
        have e2 : v 2 = 1 := by clear * - j2 j5 p3 p5 g2 g5 w2635 l2644 w2664 l2669 w2677 l2680 w2684 l2700; omega
        have e3 : v 3 = -1 := by clear * - j0 j5 k3 p3 p5 g3 g5 w2636 l2645 w2677 l2680 w2684 l2700; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 g4 w2635 l2644 w2677 l2680; omega
        have e5 : v 5 = -1 := by clear * - j5 p3 p5 g5 w2663 l2668 w2684 l2700; omega
        have e6 : v 6 = -1 := by clear * - j0 j5 k6 p3 p5 g5 g6 w2636 l2645 w2677 l2680 w2684 l2700; omega
        have e7 : v 7 = 1 := by clear * - j1 j7 p1 p7 p8 g1 g7 w2635 l2644 w2656 l2661 w2683 l2699; omega
        have e8 : v 8 = 1 := by clear * - j5 j7 j8 p3 p5 p7 p8 p0 g5 g7 g8 w2635 w2636 l2644 l2645 w2677 l2680 w2683 w2684 l2699 l2700; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
      ·
        have l2701 := L7 (0) (s 3 + q) (by clear * - hs2685; omega) (by clear * - hs2685; omega)
        have l2702 := L7 (0) (s 3 + q - 1) (by clear * - hs2685; omega) (by clear * - hs2685; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p3 p8 g0 g1 w2636 l2645 w2656 l2661 w2684 l2702; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2635 l2644 w2664 l2669; omega
        have e2 : v 2 = 1 := by clear * - j2 p2 p3 p8 g2 w2656 l2661 w2684 l2702; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p3 p8 g1 g3 w2636 l2645 w2656 l2661 w2684 l2702; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 g4 w2635 l2644 w2677 l2680; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p3 p8 g1 g5 w2636 l2645 w2656 l2661 w2684 l2702; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p3 p8 g1 g6 w2636 l2645 w2656 l2661 w2684 l2702; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k6 p1 p3 p4 p5 p6 p7 p8 g1 g4 g7 w2635 w2636 l2644 l2645 w2656 l2661 w2684 l2702; omega
        have e8 : v 8 = 1 := by clear * - j8 p3 p8 p0 g8 w2636 l2645 w2684 l2702; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
    ·
      have l2703 := L5 (0) (s 2 + q) (by clear * - hs2665; omega) (by clear * - hs2665; omega)
      have l2704 := L5 (0) (s 2 + q - 1) (by clear * - hs2665; omega) (by clear * - hs2665; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w2636 l2645 w2663 w2664 l2703 l2704; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 g1 w2636 l2645 w2663 w2664 l2703 l2704; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w2663 w2664 l2703 l2704; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w2636 l2645 w2663 w2664 l2703 l2704; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 g1 g4 w2635 w2636 l2644 l2645 w2663 w2664 l2703 l2704; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w2636 l2645 w2663 w2664 l2703 l2704; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w2636 l2645 w2663 w2664 l2703 l2704; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j6 j7 k6 p1 p6 p7 p8 g1 g7 w2636 l2645 w2656 l2661 w2663 l2703; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j6 j7 j8 k6 p1 p2 p6 p7 p8 p0 g1 g7 g8 w2636 l2645 w2663 w2664 l2703 l2704; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
    ·
      have l2705 := L7 (0) (s 2 + q) (by clear * - hs2665; omega) (by clear * - hq1 hs2657; omega)
      have l2706 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs2665; omega) (by clear * - hs2665; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p8 g0 g1 w2636 l2645 w2656 l2661 w2663 l2705; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p8 g1 w2636 l2645 w2656 l2661 w2663 l2705; omega
      have e2 : v 2 = 1 := by clear * - j2 p2 p8 g2 w2656 l2661 w2663 l2705; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p8 g1 g3 w2636 l2645 w2656 l2661 w2663 l2705; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k6 p1 p4 p5 p6 p7 p8 g1 g4 g7 w2635 w2636 l2644 l2645 w2656 l2661 w2663 l2705; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p8 g1 g5 w2636 l2645 w2656 l2661 w2663 l2705; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p8 g1 g6 w2636 l2645 w2656 l2661 w2663 l2705; omega
      have e7 : v 7 = 1 := by clear * - j7 p2 p7 p8 g7 w2656 l2661 w2664 l2706; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 p0 g8 w2636 l2645 w2663 l2705; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
    ·
      have l2707 := L7 (0) (s 2 + q) (by clear * - hs2665; omega) (by clear * - hs2665; omega)
      have l2708 := L7 (0) (s 2 + q - 1) (by clear * - hs2665; omega) (by clear * - hs2665; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p8 g0 g1 w2636 l2645 w2656 l2661 w2663 l2707; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p8 g1 w2636 l2645 w2656 l2661 w2663 l2707; omega
      have e2 : v 2 = 1 := by clear * - j2 p2 p8 g2 w2656 l2661 w2663 l2707; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p8 g1 g3 w2636 l2645 w2656 l2661 w2663 l2707; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k6 p1 p4 p5 p6 p7 p8 g1 g4 g7 w2635 w2636 l2644 l2645 w2656 l2661 w2663 l2707; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p8 g1 g5 w2636 l2645 w2656 l2661 w2663 l2707; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p8 g1 g6 w2636 l2645 w2656 l2661 w2663 l2707; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k6 p1 p4 p5 p6 p7 p8 g1 g4 g7 w2635 w2636 l2644 l2645 w2656 l2661 w2663 l2707; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 p0 g8 w2636 l2645 w2663 l2707; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
  ·
    have l2709 := L2 (1) (s 8 + q) (by clear * - hs2657; omega) (by clear * - hs2657; omega)
    have l2710 := L2 (1) (s 8 + q - 1) (by clear * - hs2657; omega) (by clear * - hs2657; omega)
    have A2711 := loc2t (s 2 + q)
    have w2712 := Wc (s 2) (s 2 + q) (by ring)
    have w2713 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2714 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m3 m4 j1 j4 j7 j8 p1 p2 p4 p7 p8 p0 g1 g4 g7 g8 w2635 w2636 hs2637 l2644 l2645 hs2657 w2712 w2713 A2711; rcases A2711 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2711
    rcases hs2714 with hs2714 | hs2714 | hs2714 | hs2714 | hs2714
    ·
      have l2715 := L3 (0) (s 2 + q) (by clear * - hs2714; omega) (by clear * - hs2714; omega)
      have l2716 := L3 (0) (s 2 + q - 1) (by clear * - hs2714; omega) (by clear * - hs2714; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w2636 l2645 w2712 w2713 l2715 l2716; omega
      have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2635 l2644 w2713 l2716; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w2712 w2713 l2715 l2716; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w2636 l2645 w2712 w2713 l2715 l2716; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 j6 j7 j8 k5 k6 p1 p2 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w2636 l2645 w2712 w2713 l2715 l2716; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w2636 l2645 w2712 w2713 l2715 l2716; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w2636 l2645 w2712 w2713 l2715 l2716; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j4 j5 j6 j7 j8 k5 k6 p1 p2 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w2636 l2645 w2712 w2713 l2715 l2716; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2636 l2645 w2656 l2710; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
    ·
      have l2717 := L4 (0) (s 2 + q) (by clear * - hs2714; omega) (by clear * - m4 hs2714; omega)
      have l2718 := L3 (0) (s 2 + q - 1) (by clear * - m0 m1 hs2637; omega) (by clear * - hs2714; omega)
      have A2719 := loc2t (s 1 + q)
      have w2720 := Wc (s 1) (s 1 + q) (by ring)
      have w2721 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2722 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 hs2637 hs2714; omega
      clear A2719
      have l2723 := L3 (0) (s 1 + q) (by clear * - hs2722; omega) (by clear * - hs2722; omega)
      have l2724 := L3 (0) (s 1 + q - 1) (by clear * - hs2722; omega) (by clear * - hs2722; omega)
      have A2725 := loc2u (s 0 - q)
      have w2726 := Wc (s 0 - q) (s 0) (by ring)
      have w2727 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      have hs2728 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) := by clear * - hq1 j3 j5 j7 j8 p3 p5 p7 p8 p0 g3 g5 g7 g8 hs2637 w2656 hs2657 l2710 w2712 hs2714 l2717 hs2722 w2727 A2725; rcases A2725 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2725
      rcases hs2728 with hs2728 | hs2728
      ·
        have l2729 := L4 (-1) (s 0 - q) (by clear * - hs2728; omega) (by clear * - hs2728; omega)
        have l2730 := L4 (-1) (s 0 - q - 1) (by clear * - hs2728; omega) (by clear * - hs2728; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w2726 w2727 l2729 l2730; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2726 w2727 l2729 l2730; omega
        have e2 : v 2 = 1 := by clear * - j0 j2 j3 k3 p3 g2 w2713 l2718 w2726 w2727 l2729 l2730; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2726 w2727 l2729 l2730; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 g4 w2635 l2644 w2726 l2729; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2726 w2727 l2729 l2730; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w2726 w2727 l2729 l2730; omega
        have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k6 p5 p6 p7 p8 p0 g7 g8 w2726 w2727 l2729 l2730; omega
        have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2636 l2645 w2656 l2710; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
      ·
        have l2731 := L5 (-1) (s 0 - q) (by clear * - hs2728; omega) (by clear * - m5 hs2728; omega)
        have l2732 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs2728; omega) (by clear * - hs2728; omega)
        have A2733 := loc2t (s 3 + q)
        have w2734 := Wc (s 3) (s 3 + q) (by ring)
        have w2735 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs2736 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ s 3 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hA m4 m5 j0 j1 j7 j8 p1 p2 p3 p7 p8 p0 g0 g1 g7 g8 w2636 hs2637 l2645 hs2657 w2713 hs2714 l2718 hs2722 hs2728 w2734 w2735 A2733; rcases A2733 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A2733
        rcases hs2736 with hs2736 | hs2736 | hs2736
        ·
          have l2737 := L5 (0) (s 3 + q) (by clear * - hs2736; omega) (by clear * - hs2736; omega)
          have l2738 := L5 (0) (s 3 + q - 1) (by clear * - hs2736; omega) (by clear * - hs2736; omega)
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p3 g0 g1 w2636 l2645 w2713 l2718 w2734 w2735 l2737 l2738; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2635 l2644 w2713 l2718; omega
          have e2 : v 2 = 1 := by clear * - j2 p3 g2 w2713 l2718 w2734 w2735 l2737 l2738; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p3 g1 g3 w2636 l2645 w2713 l2718 w2734 w2735 l2737 l2738; omega
          have e4 : v 4 = 1 := by clear * - j4 p3 p4 g4 w2712 l2717 w2734 w2735 l2737 l2738; omega
          have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p3 g1 g5 w2636 l2645 w2713 l2718 w2734 w2735 l2737 l2738; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p3 g1 g6 w2636 l2645 w2713 l2718 w2734 w2735 l2737 l2738; omega
          have e7 : v 7 = 1 := by clear * - j0 j1 j6 j7 j8 k6 p1 p2 p3 p6 p7 p8 p0 g1 g7 g8 w2636 l2645 w2713 l2718 w2734 w2735 l2737 l2738; omega
          have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2636 l2645 w2656 l2710; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
        ·
          have l2739 := L6 (0) (s 3 + q) (by clear * - hs2736; omega) (by clear * - m6 hs2736; omega)
          have l2740 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs2736; omega) (by clear * - hs2736; omega)
          have A2741 := loc2t (s 4 + q)
          have w2742 := Wc (s 4) (s 4 + q) (by ring)
          have w2743 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
          have hs2744 : s 4 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) := by clear * - hA m0 m1 m4 m6 j0 j1 j5 j6 p1 p2 p4 p5 p6 p0 g0 g1 g5 g6 hs2657 w2713 l2718 hs2722 hs2728 hs2736 w2742 w2743 A2741; rcases A2741 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          clear A2741
          rcases hs2744 with hs2744 | hs2744 | hs2744
          ·
            have l2745 := L7 (0) (s 4 + q) (by clear * - hs2744; omega) (by clear * - m7 hs2744; omega)
            have l2746 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs2744; omega) (by clear * - hs2744; omega)
            have A2747 := loc2t (s 5 + q)
            have w2748 := Wc (s 5) (s 5 + q) (by ring)
            have w2749 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
            have hs2750 : s 5 + q = (s 0 + 1 * K) := by clear * - hs2728; omega
            clear A2747
            have l2751 := L0 (1) (s 5 + q) (by clear * - hs2728; omega) (by clear * - m0 hs2728; omega)
            have l2752 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs2728; omega) (by clear * - hs2728; omega)
            have A2753 := loc2t (s 6 + q)
            have w2754 := Wc (s 6) (s 6 + q) (by ring)
            have w2755 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
            exfalso; (clear * - hA m0 m7 m8 hlast j5 j6 p5 p6 g5 g6 hs2657 w2712 hs2714 l2717 hs2722 hs2736 hs2744 hs2750 w2754 A2753; rcases A2753 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
          ·
            have l2756 := L7 (0) (s 4 + q) (by clear * - hs2744; omega) (by clear * - hs2744; omega)
            have l2757 := L7 (0) (s 4 + q - 1) (by clear * - hs2744; omega) (by clear * - hs2744; omega)
            have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p4 p8 g0 g1 w2636 l2645 w2656 l2710 w2713 l2718 w2743 l2757; omega
            have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2635 l2644 w2713 l2718; omega
            have e2 : v 2 = 1 := by clear * - j2 p4 p8 g2 w2656 l2710 w2713 l2718 w2743 l2757; omega
            have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p4 p8 g1 g3 w2636 l2645 w2656 l2710 w2713 l2718 w2743 l2757; omega
            have e4 : v 4 = 1 := by clear * - j4 p8 g4 w2656 l2710 w2712 l2717 w2743 l2757; omega
            have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p4 p8 g1 g5 w2636 l2645 w2656 l2710 w2713 l2718 w2743 l2757; omega
            have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p4 p8 g1 g6 w2636 l2645 w2656 l2710 w2713 l2718 w2743 l2757; omega
            have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w2734 l2739 w2743 l2757; omega
            have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2636 l2645 w2656 l2710; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
          ·
            have l2758 := L8 (0) (s 4 + q) (by clear * - hs2744; omega) (by clear * - m4 hs2728; omega)
            have l2759 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs2744; omega) (by clear * - hs2744; omega)
            have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p4 p8 g0 g1 w2636 l2645 w2656 l2710 w2713 l2718 w2743 l2759; omega
            have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2635 l2644 w2713 l2718; omega
            have e2 : v 2 = 1 := by clear * - j2 p4 p8 g2 w2656 l2710 w2713 l2718 w2743 l2759; omega
            have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p4 p8 g1 g3 w2636 l2645 w2656 l2710 w2713 l2718 w2743 l2759; omega
            have e4 : v 4 = 1 := by clear * - j4 p8 g4 w2656 l2710 w2712 l2717 w2743 l2759; omega
            have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p4 p8 g1 g5 w2636 l2645 w2656 l2710 w2713 l2718 w2743 l2759; omega
            have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p4 p8 g1 g6 w2636 l2645 w2656 l2710 w2713 l2718 w2743 l2759; omega
            have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w2734 l2739 w2743 l2759; omega
            have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2636 l2645 w2656 l2710; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
        ·
          have l2760 := L7 (0) (s 3 + q) (by clear * - hs2736; omega) (by clear * - hs2736; omega)
          have l2761 := L7 (0) (s 3 + q - 1) (by clear * - hs2736; omega) (by clear * - hs2736; omega)
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p8 g0 g1 w2636 l2645 w2656 l2710 w2713 l2718 w2734 l2760; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2635 l2644 w2713 l2718; omega
          have e2 : v 2 = 1 := by clear * - j2 p8 g2 w2656 l2710 w2713 l2718 w2734 l2760; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p8 g1 g3 w2636 l2645 w2656 l2710 w2713 l2718 w2734 l2760; omega
          have e4 : v 4 = 1 := by clear * - j4 p4 p8 g4 w2656 l2710 w2712 l2717 w2734 l2760; omega
          have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p8 g1 g5 w2636 l2645 w2656 l2710 w2713 l2718 w2734 l2760; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p8 g1 g6 w2636 l2645 w2656 l2710 w2713 l2718 w2734 l2760; omega
          have e7 : v 7 = 1 := by clear * - j0 j1 j6 j7 k6 p1 p2 p6 p7 p8 g1 g7 w2636 l2645 w2656 l2710 w2713 l2718 w2726 l2731 w2734 l2760; omega
          have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2636 l2645 w2656 l2710; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
    ·
      have l2762 := L5 (0) (s 2 + q) (by clear * - hs2714; omega) (by clear * - hs2714; omega)
      have l2763 := L5 (0) (s 2 + q - 1) (by clear * - hs2714; omega) (by clear * - hs2714; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w2636 l2645 w2712 w2713 l2762 l2763; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 g1 w2636 l2645 w2712 w2713 l2762 l2763; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w2712 w2713 l2762 l2763; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w2636 l2645 w2712 w2713 l2762 l2763; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 g1 g4 w2635 w2636 l2644 l2645 w2712 w2713 l2762 l2763; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w2636 l2645 w2712 w2713 l2762 l2763; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w2636 l2645 w2712 w2713 l2762 l2763; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j6 j7 j8 k6 p1 p2 p6 p7 p8 p0 g1 g7 g8 w2636 l2645 w2712 w2713 l2762 l2763; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2636 l2645 w2656 l2710; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
    ·
      have l2764 := L7 (0) (s 2 + q) (by clear * - hs2714; omega) (by clear * - hq1 hs2657; omega)
      have l2765 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs2714; omega) (by clear * - hs2714; omega)
      have A2766 := loc2t (s 3 + q)
      have w2767 := Wc (s 3) (s 3 + q) (by ring)
      have w2768 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2769 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m3 m4 m5 m6 j3 j8 p3 g3 g8 hs2637 w2656 hs2657 l2710 hs2714 w2767 A2766; rcases A2766 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2766
      have l2770 := L7 (0) (s 3 + q) (by clear * - hs2769; omega) (by clear * - hs2769; omega)
      have l2771 := L7 (0) (s 3 + q - 1) (by clear * - hs2769; omega) (by clear * - hs2769; omega)
      have A2772 := loc2t (s 7 + q)
      have w2773 := Wc (s 7) (s 7 + q) (by ring)
      have w2774 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs2775 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m1 m3 m4 m5 m6 m8 hlast j1 j7 j8 p1 p8 g1 g7 g8 hs2637 hs2714 hs2769 w2773 w2774 A2772; rcases A2772 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2772
      rcases hs2775 with hs2775 | hs2775
      ·
        have l2776 := L0 (1) (s 7 + q) (by clear * - hs2775; omega) (by clear * - hs2775; omega)
        have l2777 := L0 (1) (s 7 + q - 1) (by clear * - hs2775; omega) (by clear * - hs2775; omega)
        have A2778 := loc2u (s 1 - q)
        have w2779 := Wc (s 1 - q) (s 1) (by ring)
        have w2780 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        exfalso; (clear * - m1 m3 m4 m5 m6 j1 j7 p1 g1 g7 hs2637 hs2657 w2774 hs2775 l2777 w2779 A2778; rcases A2778 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
      ·
        have l2781 := L1 (1) (s 7 + q) (by clear * - hs2775; omega) (by clear * - hs2775; omega)
        have l2782 := L1 (1) (s 7 + q - 1) (by clear * - hs2775; omega) (by clear * - hs2775; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p8 g0 g1 w2636 l2645 w2656 l2710 w2773 l2781; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p8 g1 w2636 l2645 w2656 l2710 w2773 l2781; omega
        have e2 : v 2 = 1 := by clear * - j2 p2 p8 g2 w2656 l2710 w2773 l2781; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p8 g1 g3 w2636 l2645 w2656 l2710 w2773 l2781; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k6 p1 p4 p5 p6 p7 p8 g1 g4 g7 w2636 l2645 w2656 l2710 w2767 l2770 w2773 l2781; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p8 g1 g5 w2636 l2645 w2656 l2710 w2773 l2781; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p8 g1 g6 w2636 l2645 w2656 l2710 w2773 l2781; omega
        have e7 : v 7 = 1 := by clear * - j7 p2 p7 g7 w2713 l2765 w2773 l2781; omega
        have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2636 l2645 w2656 l2710; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
    ·
      have l2783 := L7 (0) (s 2 + q) (by clear * - hs2714; omega) (by clear * - hs2714; omega)
      have l2784 := L7 (0) (s 2 + q - 1) (by clear * - hs2714; omega) (by clear * - hs2714; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p8 g0 g1 w2636 l2645 w2656 l2710 w2713 l2784; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p8 g1 w2636 l2645 w2656 l2710 w2713 l2784; omega
      have e2 : v 2 = 1 := by clear * - j2 p8 g2 w2656 l2710 w2713 l2784; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p8 g1 g3 w2636 l2645 w2656 l2710 w2713 l2784; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k6 p1 p2 p4 p5 p6 p7 p8 g1 g4 g7 w2635 w2636 l2644 l2645 w2656 l2710 w2713 l2784; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p8 g1 g5 w2636 l2645 w2656 l2710 w2713 l2784; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p8 g1 g6 w2636 l2645 w2656 l2710 w2713 l2784; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k6 p1 p2 p4 p5 p6 p7 p8 g1 g4 g7 w2635 w2636 l2644 l2645 w2656 l2710 w2713 l2784; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2636 l2645 w2656 l2710; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9

theorem sub2646 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs2637 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w2635 := Wc (s 0) (s 0 + q) (by ring)
  have w2636 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l2644 := L3 (0) (s 0 + q) (by clear * - hs2637; omega) (by clear * - m3 hs2637; omega)
  have l2645 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2637; omega) (by clear * - hs2637; omega)
  have A2647 := loc2u (s 3 - q)
  have w2648 := Wc (s 3 - q) (s 3) (by ring)
  have w2649 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs2650 : s 3 - q = (s 0 + 0 * K) := by clear * - hs2637; omega
  clear A2647
  have l2651 := L0 (0) (s 3 - q) (by clear * - hs2637; omega) (by clear * - m0 hs2637; omega)
  have l2652 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs2637; omega) (by clear * - hs2637; omega)
  exact sub2653 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs2637 hs2650

theorem sub2633 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A2634 := loc2t (s 0 + q)
  have w2635 := Wc (s 0) (s 0 + q) (by ring)
  have w2636 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2637 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j4 j5 j6 j7 j8 k5 k6 p1 p4 p5 p6 p7 p8 p0 g0 g1 g4 g7 g8 w2635 w2636 A2634; rcases A2634 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2634
  rcases hs2637 with hs2637 | hs2637 | hs2637 | hs2637 | hs2637 | hs2637 | hs2637 | hs2637
  ·
    have l2638 := L0 (0) (s 0 + q) (by clear * - hs2637; omega) (by clear * - hs2637; omega)
    have l2639 := L0 (0) (s 0 + q - 1) (by clear * - hs2637; omega) (by clear * - hs2637; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2636 l2639; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2636 l2639; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2636 l2639; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2636 l2639; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2636 l2639; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2636 l2639; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w2636 l2639; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2636 l2639; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2636 l2639; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
  ·
    have l2640 := L1 (0) (s 0 + q) (by clear * - hs2637; omega) (by clear * - m1 hs2637; omega)
    have l2641 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs2637; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2636 l2641; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2636 l2641; omega
    have e2 : v 2 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k5 k6 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2635 w2636 l2640 l2641; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2636 l2641; omega
    have e4 : v 4 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k5 k6 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2635 w2636 l2640 l2641; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2636 l2641; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w2636 l2641; omega
    have e7 : v 7 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k5 k6 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2635 w2636 l2640 l2641; omega
    have e8 : v 8 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k5 k6 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2635 w2636 l2640 l2641; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
  ·
    have l2642 := L2 (0) (s 0 + q) (by clear * - hs2637; omega) (by clear * - hs2637; omega)
    have l2643 := L2 (0) (s 0 + q - 1) (by clear * - hs2637; omega) (by clear * - hs2637; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2635 w2636 l2642 l2643; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2635 w2636 l2642 l2643; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 k1 p1 p2 g2 w2635 w2636 l2642 l2643; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2635 w2636 l2642 l2643; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k6 p3 p4 p5 p6 p7 p8 p0 g4 g7 g8 w2635 w2636 l2642 l2643; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2635 w2636 l2642 l2643; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w2635 w2636 l2642 l2643; omega
    have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k6 p3 p4 p5 p6 p7 p8 p0 g4 g7 g8 w2635 w2636 l2642 l2643; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k6 p3 p4 p5 p6 p7 p8 p0 g4 g7 g8 w2635 w2636 l2642 l2643; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
  ·
    have l2644 := L3 (0) (s 0 + q) (by clear * - hs2637; omega) (by clear * - m3 hs2637; omega)
    have l2645 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2637; omega) (by clear * - hs2637; omega)
    exact sub2646 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs2637
  ·
    have l2785 := L4 (0) (s 0 + q) (by clear * - hs2637; omega) (by clear * - hs2637; omega)
    have l2786 := L4 (0) (s 0 + q - 1) (by clear * - hs2637; omega) (by clear * - hs2637; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2635 w2636 l2785 l2786; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2635 w2636 l2785 l2786; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w2635 w2636 l2785 l2786; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2635 w2636 l2785 l2786; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w2635 w2636 l2785 l2786; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2635 w2636 l2785 l2786; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w2635 w2636 l2785 l2786; omega
    have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k6 p5 p6 p7 p8 p0 g7 g8 w2635 w2636 l2785 l2786; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k6 p5 p6 p7 p8 p0 g7 g8 w2635 w2636 l2785 l2786; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
  ·
    have l2787 := L5 (0) (s 0 + q) (by clear * - hs2637; omega) (by clear * - m5 hs2637; omega)
    have l2788 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs2637; omega) (by clear * - hs2637; omega)
    have A2789 := loc2u (s 0 - q)
    have w2790 := Wc (s 0 - q) (s 0) (by ring)
    have w2791 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2792 : ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j0 j6 j7 j8 k6 p6 p7 p8 p0 g7 g8 w2635 hs2637 l2787 w2791 A2789; rcases A2789 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2789
    have l2793 := L8 (-1) (s 0 - q) (by clear * - hs2792; omega) (by clear * - hs2792; omega)
    have l2794 := L8 (-1) (s 0 - q - 1) (by clear * - hs2792; omega) (by clear * - hs2792; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2790 l2793; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w2790 l2793; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2790 l2793; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w2790 l2793; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2790 l2793; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2790 l2793; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w2790 l2793; omega
    have e7 : v 7 = 1 := by clear * - j0 j6 j7 j8 k6 p6 p7 p8 p0 g7 g8 w2635 l2787 w2790 l2793; omega
    have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k6 p6 p7 p8 p0 g7 g8 w2635 l2787 w2790 l2793; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
  ·
    have l2795 := L6 (0) (s 0 + q) (by clear * - hs2637; omega) (by clear * - m6 hs2637; omega)
    have l2796 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs2637; omega) (by clear * - hs2637; omega)
    have A2797 := loc2t (s 1 + q)
    have w2798 := Wc (s 1) (s 1 + q) (by ring)
    have w2799 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2800 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j7 j8 p1 p7 p8 g1 g7 g8 w2635 hs2637 l2795 w2798 A2797; rcases A2797 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2797
    have l2801 := L6 (0) (s 1 + q) (by clear * - hs2800; omega) (by clear * - hs2800; omega)
    have l2802 := L6 (0) (s 1 + q - 1) (by clear * - hs2800; omega) (by clear * - hs2800; omega)
    have A2803 := loc2t (s 5 + q)
    have w2804 := Wc (s 5) (s 5 + q) (by ring)
    have w2805 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2806 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 j5 j7 j8 p7 p8 p0 g5 g7 g8 w2636 hs2637 l2796 hs2800 w2805 A2803; rcases A2803 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2803
    have l2807 := L8 (0) (s 5 + q) (by clear * - hs2806; omega) (by clear * - hs2806; omega)
    have l2808 := L8 (0) (s 5 + q - 1) (by clear * - hs2806; omega) (by clear * - hs2806; omega)
    have A2809 := loc2t (s 6 + q)
    have w2810 := Wc (s 6) (s 6 + q) (by ring)
    have w2811 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m7 j7 j8 p7 p8 g7 g8 hs2637 hs2800 hs2806 w2810 A2809; rcases A2809 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2812 := L8 (0) (s 0 + q) (by clear * - hs2637; omega) (by clear * - hs2637; omega)
    have l2813 := L8 (0) (s 0 + q - 1) (by clear * - hs2637; omega) (by clear * - hs2637; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2635 l2812; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w2635 l2812; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2635 l2812; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w2635 l2812; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2635 l2812; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2635 l2812; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w2635 l2812; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2635 l2812; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g7 g8 w2635 l2812; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T9
theorem sub2814 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A2815 := loc2t (s 2 + q)
  have w2816 := Wc (s 2) (s 2 + q) (by ring)
  have w2817 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs2818 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j5 j7 j8 p1 p2 p5 p7 p8 p0 g0 g1 g2 g5 g7 g8 w2816 w2817 A2815; rcases A2815 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2815
  rcases hs2818 with hs2818 | hs2818 | hs2818 | hs2818 | hs2818 | hs2818
  ·
    have l2819 := L3 (0) (s 2 + q) (by clear * - hs2818; omega) (by clear * - hs2818; omega)
    have l2820 := L3 (0) (s 2 + q - 1) (by clear * - hs2818; omega) (by clear * - hs2818; omega)
    have A2821 := loc2t (s 6 + q)
    have w2822 := Wc (s 6) (s 6 + q) (by ring)
    have w2823 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2824 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j3 j6 j7 j8 k3 p1 p2 p3 p7 p8 p0 g0 g1 g6 g7 g8 w2817 hs2818 l2820 w2822 w2823 A2821; rcases A2821 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2821
    have l2825 := L7 (0) (s 6 + q) (by clear * - hs2824; omega) (by clear * - hs2824; omega)
    have l2826 := L7 (0) (s 6 + q - 1) (by clear * - hs2824; omega) (by clear * - hs2824; omega)
    have A2827 := loc2t (s 3 + q)
    have w2828 := Wc (s 3) (s 3 + q) (by ring)
    have w2829 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2830 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m4 m5 m6 m8 hlast j0 j1 j5 j6 j8 p1 p2 p5 p6 p8 p0 g0 g1 g5 g6 g8 w2817 hs2818 l2820 w2823 hs2824 l2826 w2828 A2827; rcases A2827 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2827
    have l2831 := L3 (0) (s 3 + q) (by clear * - hs2830; omega) (by clear * - hs2830; omega)
    have l2832 := L3 (0) (s 3 + q - 1) (by clear * - hs2830; omega) (by clear * - hs2830; omega)
    have A2833 := loc2t (s 0 + q)
    have w2834 := Wc (s 0) (s 0 + q) (by ring)
    have w2835 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m6 m8 hlast j0 j1 p1 p2 g0 g1 w2817 l2820 hs2824 hs2830 w2835 A2833; rcases A2833 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2836 := L4 (0) (s 2 + q) (by clear * - hs2818; omega) (by clear * - m4 hs2818; omega)
    have l2837 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs2818; omega) (by clear * - hs2818; omega)
    have A2838 := loc2t (s 6 + q)
    have w2839 := Wc (s 6) (s 6 + q) (by ring)
    have w2840 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j3 j5 j7 j8 k3 p1 p2 p3 p5 p6 p7 p8 p0 g0 g1 g5 g7 g8 w2816 w2817 hs2818 l2836 l2837 w2839 w2840 A2838; rcases A2838 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2841 := L4 (0) (s 2 + q) (by clear * - hs2818; omega) (by clear * - hs2818; omega)
    have l2842 := L4 (0) (s 2 + q - 1) (by clear * - hs2818; omega) (by clear * - hs2818; omega)
    have A2843 := loc2t (s 0 + q)
    have w2844 := Wc (s 0) (s 0 + q) (by ring)
    have w2845 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w2817 hs2818 l2842 w2845 A2843; rcases A2843 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2846 := L5 (0) (s 2 + q) (by clear * - hs2818; omega) (by clear * - hs2818; omega)
    have l2847 := L5 (0) (s 2 + q - 1) (by clear * - hs2818; omega) (by clear * - hs2818; omega)
    have A2848 := loc2t (s 6 + q)
    have w2849 := Wc (s 6) (s 6 + q) (by ring)
    have w2850 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j1 j4 j5 j7 j8 k5 p1 p2 p4 p5 p6 p7 p8 p0 g0 g1 g4 g7 g8 w2816 w2817 hs2818 l2846 l2847 w2849 w2850 A2848; rcases A2848 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2851 := L6 (0) (s 2 + q) (by clear * - hs2818; omega) (by clear * - m6 hs2818; omega)
    have l2852 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs2818; omega) (by clear * - hs2818; omega)
    have A2853 := loc2t (s 0 + q)
    have w2854 := Wc (s 0) (s 0 + q) (by ring)
    have w2855 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2856 : s 0 + q = (s 5 + 0 * K) := by clear * - hA m0 m1 m2 m6 m7 m8 hlast j0 j1 j3 j4 j5 j7 j8 k3 k5 p1 p2 p3 p4 p5 p7 p8 p0 g1 g4 g7 g8 w2816 w2817 hs2818 l2851 l2852 w2854 w2855 A2853; rcases A2853 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2853
    have l2857 := L5 (0) (s 0 + q) (by clear * - hs2856; omega) (by clear * - m0 m1 hs2818; omega)
    have l2858 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs2856; omega) (by clear * - hs2856; omega)
    have A2859 := loc2t (s 1 + q)
    have w2860 := Wc (s 1) (s 1 + q) (by ring)
    have w2861 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2862 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs2818 hs2856; omega
    clear A2859
    have l2863 := L5 (0) (s 1 + q) (by clear * - hs2862; omega) (by clear * - hs2862; omega)
    have l2864 := L5 (0) (s 1 + q - 1) (by clear * - hs2862; omega) (by clear * - hs2862; omega)
    have A2865 := loc2t (s 3 + q)
    have w2866 := Wc (s 3) (s 3 + q) (by ring)
    have w2867 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 j0 j1 j4 j5 j7 j8 k5 p1 p2 p3 p4 p5 p7 p8 p0 g1 g4 g7 g8 w2816 w2817 l2851 l2852 hs2856 hs2862 w2866 w2867 A2865; rcases A2865 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2868 := L0 (1) (s 2 + q) (by clear * - hs2818; omega) (by clear * - hs2818; omega)
    have l2869 := L0 (1) (s 2 + q - 1) (by clear * - hs2818; omega) (by clear * - hs2818; omega)
    have A2870 := loc2t (s 6 + q)
    have w2871 := Wc (s 6) (s 6 + q) (by ring)
    have w2872 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j7 j8 p1 p7 p8 p0 g0 g1 g7 g8 hs2818 w2871 A2870; rcases A2870 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2893 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs2877 : s 0 + q = (s 3 + 0 * K))
    (hs2890 : s 3 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w2875 := Wc (s 0) (s 0 + q) (by ring)
  have w2876 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l2884 := L3 (0) (s 0 + q) (by clear * - hs2877; omega) (by clear * - m3 hs2877; omega)
  have l2885 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2877; omega) (by clear * - hs2877; omega)
  have w2888 := Wc (s 3 - q) (s 3) (by ring)
  have w2889 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l2891 := L0 (0) (s 3 - q) (by clear * - hs2877; omega) (by clear * - m0 hs2877; omega)
  have l2892 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs2877; omega) (by clear * - hs2877; omega)
  have A2894 := loc2t (s 8 + q)
  have w2895 := Wc (s 8) (s 8 + q) (by ring)
  have w2896 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs2897 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j8 p1 p0 g0 g1 g8 hs2877 w2895 w2896 A2894; rcases A2894 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2894
  rcases hs2897 with hs2897 | hs2897 | hs2897
  ·
    have l2898 := L0 (1) (s 8 + q) (by clear * - hs2897; omega) (by clear * - hs2897; omega)
    have l2899 := L0 (1) (s 8 + q - 1) (by clear * - hs2897; omega) (by clear * - hs2897; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2895 l2898; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w2895 l2898; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w2895 l2898; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w2895 l2898; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w2876 l2885 w2895 l2898; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2895 l2898; omega
    have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w2876 l2885 w2895 l2898; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2895 l2898; omega
    have e8 : v 8 = 1 := by clear * - j8 g8 w2895 w2896 l2898 l2899; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
  ·
    have l2900 := L2 (1) (s 8 + q) (by clear * - hs2897; omega) (by clear * - m8 hlast hs2877; omega)
    have l2901 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs2897; omega) (by clear * - hs2897; omega)
    have A2902 := loc2u (s 2 - q)
    have w2903 := Wc (s 2 - q) (s 2) (by ring)
    have w2904 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs2905 : s 2 - q = (s 8 - 1 * K) := by clear * - hs2897; omega
    clear A2902
    have l2906 := L8 (-1) (s 2 - q) (by clear * - hs2905; omega) (by clear * - m8 hlast hs2897; omega)
    have l2907 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hs2897; omega) (by clear * - hs2897; omega)
    have A2908 := loc2t (s 2 + q)
    have w2909 := Wc (s 2) (s 2 + q) (by ring)
    have w2910 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2911 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m3 m4 m5 m8 hlast j0 j1 j3 j4 j5 j6 j7 k3 k5 p1 p2 p3 p4 p5 p6 p7 g1 g4 g6 g7 w2876 hs2877 l2885 hs2897 w2909 w2910 A2908; rcases A2908 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2908
    rcases hs2911 with hs2911 | hs2911 | hs2911 | hs2911 | hs2911
    ·
      have l2912 := L3 (0) (s 2 + q) (by clear * - hs2911; omega) (by clear * - hs2911; omega)
      have l2913 := L3 (0) (s 2 + q - 1) (by clear * - hs2911; omega) (by clear * - hs2911; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w2876 l2885 w2909 w2910 l2912 l2913; omega
      have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2875 l2884 w2910 l2913; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w2909 w2910 l2912 l2913; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w2876 l2885 w2909 w2910 l2912 l2913; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k7 p1 p2 p4 p5 p6 p7 p8 g1 g4 g6 w2876 l2885 w2896 l2901 w2909 w2910 l2912 l2913; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w2876 l2885 w2909 w2910 l2912 l2913; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k7 p1 p2 p4 p5 p6 p7 p8 g1 g4 g6 w2876 l2885 w2896 l2901 w2909 w2910 l2912 l2913; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 g1 g7 w2876 l2885 w2909 w2910 l2912 l2913; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j4 j5 j6 j7 j8 k5 k7 p1 p2 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w2876 l2885 w2909 w2910 l2912 l2913; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
    ·
      have l2914 := L4 (0) (s 2 + q) (by clear * - hs2911; omega) (by clear * - m4 hs2911; omega)
      have l2915 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs2911; omega) (by clear * - hs2911; omega)
      have A2916 := loc2t (s 1 + q)
      have w2917 := Wc (s 1) (s 1 + q) (by ring)
      have w2918 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2919 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 hs2877 hs2911; omega
      clear A2916
      have l2920 := L3 (0) (s 1 + q) (by clear * - hs2919; omega) (by clear * - hs2919; omega)
      have l2921 := L3 (0) (s 1 + q - 1) (by clear * - hs2919; omega) (by clear * - hs2919; omega)
      have A2922 := loc2t (s 4 + q)
      have w2923 := Wc (s 4) (s 4 + q) (by ring)
      have w2924 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2925 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hA m0 m4 m5 m6 m7 m8 hlast j0 j1 j4 p1 p2 p4 p0 g0 g1 g4 w2875 l2884 hs2897 w2910 hs2911 l2915 hs2919 w2923 w2924 A2922; rcases A2922 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2922
      have l2926 := L0 (1) (s 4 + q) (by clear * - hs2925; omega) (by clear * - hs2925; omega)
      have l2927 := L0 (1) (s 4 + q - 1) (by clear * - hs2925; omega) (by clear * - hs2925; omega)
      have A2928 := loc2u (s 0 - q)
      have w2929 := Wc (s 0 - q) (s 0) (by ring)
      have w2930 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (clear * - m4 m5 m6 m8 hlast j0 j1 p1 p2 g0 g1 hs2877 hs2897 w2910 hs2911 l2915 hs2919 hs2925 w2930 A2928; rcases A2928 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l2931 := L5 (0) (s 2 + q) (by clear * - hs2911; omega) (by clear * - hs2911; omega)
      have l2932 := L5 (0) (s 2 + q - 1) (by clear * - hs2911; omega) (by clear * - hs2911; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w2876 l2885 w2909 w2910 l2931 l2932; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 g1 w2876 l2885 w2909 w2910 l2931 l2932; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w2909 w2910 l2931 l2932; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w2876 l2885 w2909 w2910 l2931 l2932; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 g1 g4 w2875 w2876 l2884 l2885 w2909 w2910 l2931 l2932; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w2876 l2885 w2909 w2910 l2931 l2932; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j6 j7 k7 p1 p6 p7 p8 g1 g6 w2876 l2885 w2896 l2901 w2909 l2931; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 g1 g7 w2876 l2885 w2909 w2910 l2931 l2932; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j6 j7 j8 k7 p1 p2 p6 p7 p8 p0 g1 g6 g8 w2876 l2885 w2909 w2910 l2931 l2932; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
    ·
      have l2933 := L6 (0) (s 2 + q) (by clear * - hs2911; omega) (by clear * - m6 hs2911; omega)
      have l2934 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs2911; omega) (by clear * - hs2911; omega)
      have A2935 := loc2t (s 6 + q)
      have w2936 := Wc (s 6) (s 6 + q) (by ring)
      have w2937 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs2938 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hA m1 m3 m4 m5 m6 m7 m8 hlast j0 j1 j4 j5 j6 j7 k5 k7 p1 p4 p5 p6 p7 p8 p0 g1 g4 g6 w2875 w2876 hs2877 l2884 l2885 w2896 hs2897 l2901 w2909 hs2911 l2933 w2936 w2937 A2935; rcases A2935 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2935
      have l2939 := L0 (1) (s 6 + q) (by clear * - hs2938; omega) (by clear * - hs2938; omega)
      have l2940 := L0 (1) (s 6 + q - 1) (by clear * - hs2938; omega) (by clear * - hs2938; omega)
      have A2941 := loc2u (s 0 - q)
      have w2942 := Wc (s 0 - q) (s 0) (by ring)
      have w2943 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      have hs2944 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) := by clear * - m1 m6 m8 hlast j0 j1 j4 j5 k5 p1 p2 p4 p5 g0 g1 g4 hs2877 hs2897 w2910 hs2911 l2934 hs2938 w2943 A2941; rcases A2941 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2941
      rcases hs2944 with hs2944 | hs2944
      ·
        have l2945 := L4 (-1) (s 0 - q) (by clear * - hs2944; omega) (by clear * - hs2944; omega)
        have l2946 := L4 (-1) (s 0 - q - 1) (by clear * - hs2944; omega) (by clear * - hs2944; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w2942 w2943 l2945 l2946; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2942 w2943 l2945 l2946; omega
        have e2 : v 2 = 1 := by clear * - j0 j2 j3 j4 k3 p3 p4 p6 g2 g4 w2910 l2934 w2937 l2940 w2942 w2943 l2945 l2946; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2942 w2943 l2945 l2946; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 g4 w2875 l2884 w2942 l2945; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2942 w2943 l2945 l2946; omega
        have e6 : v 6 = 1 := by clear * - j6 g6 w2936 w2937 l2939 l2940; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2942 w2943 l2945 l2946; omega
        have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k7 p7 p8 p0 g6 g8 w2937 l2940 w2942 w2943 l2945 l2946; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
      ·
        have l2947 := L5 (-1) (s 0 - q) (by clear * - hs2944; omega) (by clear * - hs2938; omega)
        have l2948 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs2944; omega) (by clear * - hs2944; omega)
        have A2949 := loc2t (s 5 + q)
        have w2950 := Wc (s 5) (s 5 + q) (by ring)
        have w2951 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        have hs2952 : s 5 + q = (s 0 + 1 * K) := by clear * - hs2944; omega
        clear A2949
        have l2953 := L0 (1) (s 5 + q) (by clear * - hs2944; omega) (by clear * - m5 hs2938; omega)
        have l2954 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs2944; omega) (by clear * - hs2944; omega)
        have A2955 := loc2u (s 4 - q)
        have w2956 := Wc (s 4 - q) (s 4) (by ring)
        have w2957 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
        have hs2958 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by clear * - m3 m4 m5 m6 m7 m8 hlast j0 j1 p1 g0 g1 hs2877 hs2897 hs2911 w2943 l2948 w2956 A2955; rcases A2955 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A2955
        have l2959 := L0 (0) (s 4 - q) (by clear * - hs2958; omega) (by clear * - hs2958; omega)
        have l2960 := L0 (0) (s 4 - q - 1) (by clear * - hs2958; omega) (by clear * - hs2958; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w2943 l2948 w2956 l2959; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2943 l2948 w2956 l2959; omega
        have e2 : v 2 = 1 := by clear * - j0 j2 j3 j4 k3 p3 p4 p6 g2 g4 w2910 l2934 w2937 l2940 w2943 l2948 w2956 l2959; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2943 l2948 w2956 l2959; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 g4 w2875 l2884 w2956 l2959; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2943 l2948 w2956 l2959; omega
        have e6 : v 6 = 1 := by clear * - j6 g6 w2936 w2937 l2939 l2940; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2943 l2948 w2956 l2959; omega
        have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k7 p7 p8 p0 g6 g8 w2937 l2940 w2943 l2948 w2956 l2959; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
    ·
      have l2961 := L7 (0) (s 2 + q) (by clear * - hs2911; omega) (by clear * - hs2911; omega)
      have l2962 := L7 (0) (s 2 + q - 1) (by clear * - hs2911; omega) (by clear * - hs2911; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p8 g0 g1 w2876 l2885 w2896 l2901 w2909 l2961; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p8 g1 w2876 l2885 w2896 l2901 w2909 l2961; omega
      have e2 : v 2 = 1 := by clear * - j2 p2 p8 g2 w2896 l2901 w2909 l2961; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p8 g1 g3 w2876 l2885 w2896 l2901 w2909 l2961; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k7 p1 p4 p5 p6 p7 p8 g1 g4 g6 w2875 w2876 l2884 l2885 w2896 l2901 w2909 l2961; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p8 g1 g5 w2876 l2885 w2896 l2901 w2909 l2961; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k7 p1 p4 p5 p6 p7 p8 g1 g4 g6 w2875 w2876 l2884 l2885 w2896 l2901 w2909 l2961; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p8 g1 g7 w2876 l2885 w2896 l2901 w2909 l2961; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 p0 g8 w2876 l2885 w2909 l2961; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
  ·
    have l2963 := L2 (1) (s 8 + q) (by clear * - hs2897; omega) (by clear * - hs2897; omega)
    have l2964 := L2 (1) (s 8 + q - 1) (by clear * - hs2897; omega) (by clear * - hs2897; omega)
    have A2965 := loc2t (s 2 + q)
    have w2966 := Wc (s 2) (s 2 + q) (by ring)
    have w2967 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2968 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m3 m4 m5 m8 hlast j1 j2 j4 j7 p1 p2 p4 p7 p8 g1 g2 g4 g7 w2875 l2884 w2896 hs2897 l2964 w2967 A2965; rcases A2965 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2965
    rcases hs2968 with hs2968 | hs2968 | hs2968 | hs2968 | hs2968
    ·
      have l2969 := L3 (0) (s 2 + q) (by clear * - hs2968; omega) (by clear * - hs2968; omega)
      have l2970 := L3 (0) (s 2 + q - 1) (by clear * - hs2968; omega) (by clear * - hs2968; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w2876 l2885 w2966 w2967 l2969 l2970; omega
      have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2875 l2884 w2967 l2970; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w2966 w2967 l2969 l2970; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w2876 l2885 w2966 w2967 l2969 l2970; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 j6 j7 j8 k5 k7 p1 p2 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w2876 l2885 w2966 w2967 l2969 l2970; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w2876 l2885 w2966 w2967 l2969 l2970; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j4 j5 j6 j7 j8 k5 k7 p1 p2 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w2876 l2885 w2966 w2967 l2969 l2970; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 g1 g7 w2876 l2885 w2966 w2967 l2969 l2970; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2876 l2885 w2896 l2964; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
    ·
      have l2971 := L4 (0) (s 2 + q) (by clear * - hs2968; omega) (by clear * - m4 hs2968; omega)
      have l2972 := L3 (0) (s 2 + q - 1) (by clear * - m0 m1 hs2877; omega) (by clear * - hs2968; omega)
      have A2973 := loc2t (s 1 + q)
      have w2974 := Wc (s 1) (s 1 + q) (by ring)
      have w2975 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2976 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 hs2877 hs2968; omega
      clear A2973
      have l2977 := L3 (0) (s 1 + q) (by clear * - hs2976; omega) (by clear * - hs2976; omega)
      have l2978 := L3 (0) (s 1 + q - 1) (by clear * - hs2976; omega) (by clear * - hs2976; omega)
      have A2979 := loc2t (s 3 + q)
      have w2980 := Wc (s 3) (s 3 + q) (by ring)
      have w2981 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2982 : s 3 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m4 m5 m6 j4 j7 j8 p4 p7 p8 g4 g7 g8 hs2877 w2896 hs2897 l2964 w2966 hs2968 l2971 w2980 A2979; rcases A2979 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2979
      rcases hs2982 with hs2982 | hs2982 | hs2982 | hs2982
      ·
        have l2983 := L5 (0) (s 3 + q) (by clear * - hs2982; omega) (by clear * - m5 hs2982; omega)
        have l2984 := L4 (0) (s 3 + q - 1) (by clear * - hs2897 hs2968; omega) (by clear * - hs2982; omega)
        have A2985 := loc2t (s 6 + q)
        have w2986 := Wc (s 6) (s 6 + q) (by ring)
        have w2987 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        have hs2988 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ s 6 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) := by clear * - hA m4 m5 m6 m7 j2 j7 p2 p7 p8 g2 g7 hs2877 w2896 hs2897 l2964 hs2976 hs2982 w2986 A2985; rcases A2985 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A2985
        rcases hs2988 with hs2988 | hs2988 | hs2988
        ·
          have l2989 := L0 (1) (s 6 + q) (by clear * - hs2988; omega) (by clear * - hs2988; omega)
          have l2990 := L0 (1) (s 6 + q - 1) (by clear * - hs2988; omega) (by clear * - hs2988; omega)
          have e0 : v 0 = -1 := by clear * - j0 j7 p7 p8 g0 g7 w2876 l2885 w2896 l2964 w2986 l2989; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2875 l2884 w2967 l2972; omega
          have e2 : v 2 = 1 := by clear * - j2 j7 p7 p8 g2 g7 w2875 l2884 w2896 l2964 w2967 l2972 w2986 l2989; omega
          have e3 : v 3 = -1 := by clear * - j0 j7 k3 p7 p8 g3 g7 w2876 l2885 w2896 l2964 w2986 l2989; omega
          have e4 : v 4 = 1 := by clear * - j4 j7 p4 p7 p8 g4 g7 w2875 l2884 w2896 l2964 w2966 l2971 w2986 l2989; omega
          have e5 : v 5 = -1 := by clear * - j0 j7 k5 p7 p8 g5 g7 w2876 l2885 w2896 l2964 w2986 l2989; omega
          have e6 : v 6 = 1 := by clear * - j6 g6 w2986 w2987 l2989 l2990; omega
          have e7 : v 7 = -1 := by clear * - j0 j7 k7 p7 p8 g7 w2876 l2885 w2896 l2964 w2986 l2989; omega
          have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2876 l2885 w2896 l2964; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
        ·
          have l2991 := L2 (1) (s 6 + q) (by clear * - hs2988; omega) (by clear * - m6 m7 hs2897; omega)
          have l2992 := L1 (1) (s 6 + q - 1) (by clear * - hs2968 hs2976 hs2988; omega) (by clear * - hs2988; omega)
          have A2993 := loc2t (s 4 + q)
          have w2994 := Wc (s 4) (s 4 + q) (by ring)
          have w2995 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
          have hs2996 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hA m1 m5 m6 m7 m8 hlast j0 j1 j4 p1 p4 p0 g0 g1 g4 w2875 hs2877 l2884 hs2968 hs2982 hs2988 w2994 w2995 A2993; rcases A2993 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          clear A2993
          have l2997 := L0 (1) (s 4 + q) (by clear * - hs2996; omega) (by clear * - hs2996; omega)
          have l2998 := L0 (1) (s 4 + q - 1) (by clear * - hs2996; omega) (by clear * - hs2996; omega)
          have A2999 := loc2t (s 7 + q)
          have w3000 := Wc (s 7) (s 7 + q) (by ring)
          have w3001 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
          have hs3002 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by clear * - m6 m7 hs2897 hs2988; omega
          clear A2999
          have l3003 := L2 (1) (s 7 + q) (by clear * - hs3002; omega) (by clear * - hs3002; omega)
          have l3004 := L2 (1) (s 7 + q - 1) (by clear * - hs3002; omega) (by clear * - hs3002; omega)
          have A3005 := loc2u (s 0 - q)
          have w3006 := Wc (s 0 - q) (s 0) (by ring)
          have w3007 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
          exfalso; (clear * - m5 m6 m7 m8 hlast j0 j1 p1 p2 g0 g1 w2967 hs2968 l2972 hs2976 hs2982 hs2996 hs3002 w3007 A3005; rcases A3005 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
        ·
          have l3008 := L2 (1) (s 6 + q) (by clear * - hs2988; omega) (by clear * - hs2988; omega)
          have l3009 := L2 (1) (s 6 + q - 1) (by clear * - hs2988; omega) (by clear * - hs2988; omega)
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p6 g0 g1 w2876 l2885 w2967 l2972 w2980 l2983 w2987 l3009; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2875 l2884 w2967 l2972; omega
          have e2 : v 2 = 1 := by clear * - j2 p6 g2 w2967 l2972 w2980 l2983 w2987 l3009; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p6 g1 g3 w2876 l2885 w2967 l2972 w2980 l2983 w2987 l3009; omega
          have e4 : v 4 = 1 := by clear * - j4 p4 p6 g4 w2966 l2971 w2980 l2983 w2987 l3009; omega
          have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p6 g1 g5 w2876 l2885 w2967 l2972 w2980 l2983 w2987 l3009; omega
          have e6 : v 6 = 1 := by clear * - j6 g6 w2986 w2987 l3008 l3009; omega
          have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p6 g1 g7 w2876 l2885 w2967 l2972 w2980 l2983 w2987 l3009; omega
          have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2876 l2885 w2896 l2964; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
      ·
        have l3010 := L5 (0) (s 3 + q) (by clear * - hs2982; omega) (by clear * - hs2982; omega)
        have l3011 := L5 (0) (s 3 + q - 1) (by clear * - hs2982; omega) (by clear * - hs2982; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p3 g0 g1 w2876 l2885 w2967 l2972 w2980 w2981 l3010 l3011; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2875 l2884 w2967 l2972; omega
        have e2 : v 2 = 1 := by clear * - j2 p3 g2 w2967 l2972 w2980 w2981 l3010 l3011; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p3 g1 g3 w2876 l2885 w2967 l2972 w2980 w2981 l3010 l3011; omega
        have e4 : v 4 = 1 := by clear * - j4 p3 p4 g4 w2966 l2971 w2980 w2981 l3010 l3011; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p3 g1 g5 w2876 l2885 w2967 l2972 w2980 w2981 l3010 l3011; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j6 j7 j8 k7 p1 p2 p3 p6 p7 p8 p0 g1 g6 g8 w2876 l2885 w2967 l2972 w2980 w2981 l3010 l3011; omega
        have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p3 g1 g7 w2876 l2885 w2967 l2972 w2980 w2981 l3010 l3011; omega
        have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2876 l2885 w2896 l2964; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
      ·
        have l3012 := L7 (0) (s 3 + q) (by clear * - hs2982; omega) (by clear * - m7 hs2982; omega)
        have l3013 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs2982; omega) (by clear * - hs2982; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p8 g0 g1 w2876 l2885 w2896 l2964 w2967 l2972 w2980 l3012; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2875 l2884 w2967 l2972; omega
        have e2 : v 2 = 1 := by clear * - j2 p8 g2 w2896 l2964 w2967 l2972 w2980 l3012; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p8 g1 g3 w2876 l2885 w2896 l2964 w2967 l2972 w2980 l3012; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 p8 g4 w2896 l2964 w2966 l2971 w2980 l3012; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p8 g1 g5 w2876 l2885 w2896 l2964 w2967 l2972 w2980 l3012; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j4 j5 j6 k5 p1 p2 p3 p4 p5 p6 p8 g1 g4 g6 w2876 l2885 w2896 l2964 w2967 l2972 w2980 w2981 l3012 l3013; omega
        have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p8 g1 g7 w2876 l2885 w2896 l2964 w2967 l2972 w2980 l3012; omega
        have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2876 l2885 w2896 l2964; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
      ·
        have l3014 := L7 (0) (s 3 + q) (by clear * - hs2982; omega) (by clear * - hs2982; omega)
        have l3015 := L7 (0) (s 3 + q - 1) (by clear * - hs2982; omega) (by clear * - hs2982; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p8 g0 g1 w2876 l2885 w2896 l2964 w2967 l2972 w2980 l3014; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w2875 l2884 w2967 l2972; omega
        have e2 : v 2 = 1 := by clear * - j2 p8 g2 w2896 l2964 w2967 l2972 w2980 l3014; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p8 g1 g3 w2876 l2885 w2896 l2964 w2967 l2972 w2980 l3014; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 p8 g4 w2896 l2964 w2966 l2971 w2980 l3014; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p8 g1 g5 w2876 l2885 w2896 l2964 w2967 l2972 w2980 l3014; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k7 p1 p2 p4 p5 p6 p7 p8 g1 g4 g6 w2876 l2885 w2896 l2964 w2967 l2972 w2980 l3014; omega
        have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p8 g1 g7 w2876 l2885 w2896 l2964 w2967 l2972 w2980 l3014; omega
        have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2876 l2885 w2896 l2964; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
    ·
      have l3016 := L5 (0) (s 2 + q) (by clear * - hs2968; omega) (by clear * - hs2968; omega)
      have l3017 := L5 (0) (s 2 + q - 1) (by clear * - hs2968; omega) (by clear * - hs2968; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w2876 l2885 w2966 w2967 l3016 l3017; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 g1 w2876 l2885 w2966 w2967 l3016 l3017; omega
      have e2 : v 2 = 1 := by clear * - j2 g2 w2966 w2967 l3016 l3017; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w2876 l2885 w2966 w2967 l3016 l3017; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 g1 g4 w2875 w2876 l2884 l2885 w2966 w2967 l3016 l3017; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 g1 g5 w2876 l2885 w2966 w2967 l3016 l3017; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j6 j7 j8 k7 p1 p2 p6 p7 p8 p0 g1 g6 g8 w2876 l2885 w2966 w2967 l3016 l3017; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 g1 g7 w2876 l2885 w2966 w2967 l3016 l3017; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2876 l2885 w2896 l2964; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
    ·
      have l3018 := L6 (0) (s 2 + q) (by clear * - hs2968; omega) (by clear * - m6 hs2968; omega)
      have l3019 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs2968; omega) (by clear * - hs2968; omega)
      have A3020 := loc2t (s 6 + q)
      have w3021 := Wc (s 6) (s 6 + q) (by ring)
      have w3022 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3023 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 8 + 0 * K) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m3 m4 m5 m8 hlast j0 j1 j7 p1 p2 p6 p7 p8 p0 g0 g1 g7 w2876 l2885 w2896 hs2897 l2964 w2967 hs2968 l3019 w3021 w3022 A3020; rcases A3020 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3020
      rcases hs3023 with hs3023 | hs3023 | hs3023
      ·
        have l3024 := L7 (0) (s 6 + q) (by clear * - hs3023; omega) (by clear * - hs3023; omega)
        have l3025 := L7 (0) (s 6 + q - 1) (by clear * - hs3023; omega) (by clear * - hs3023; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p6 p8 g0 g1 w2876 l2885 w2896 l2964 w2967 l3019 w3022 l3025; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p6 p8 g1 w2876 l2885 w2896 l2964 w2967 l3019 w3022 l3025; omega
        have e2 : v 2 = 1 := by clear * - j2 p6 p8 g2 w2896 l2964 w2967 l3019 w3022 l3025; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p6 p8 g1 g3 w2876 l2885 w2896 l2964 w2967 l3019 w3022 l3025; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 p6 p8 g1 g4 w2875 w2876 l2884 l2885 w2896 l2964 w2967 l3019 w3022 l3025; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p6 p8 g1 g5 w2876 l2885 w2896 l2964 w2967 l3019 w3022 l3025; omega
        have e6 : v 6 = 1 := by clear * - j6 p8 g6 w2896 l2964 w2966 l3018 w3022 l3025; omega
        have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p6 p8 g1 g7 w2876 l2885 w2896 l2964 w2967 l3019 w3022 l3025; omega
        have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2876 l2885 w2896 l2964; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
      ·
        have l3026 := L8 (0) (s 6 + q) (by clear * - hs3023; omega) (by clear * - m8 hlast hs3023; omega)
        have l3027 := L7 (0) (s 6 + q - 1) (by clear * - m7 hs3023; omega) (by clear * - hs3023; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p6 p8 g0 g1 w2876 l2885 w2896 l2964 w2967 l3019 w3022 l3027; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p6 p8 g1 w2876 l2885 w2896 l2964 w2967 l3019 w3022 l3027; omega
        have e2 : v 2 = 1 := by clear * - j2 p6 p8 g2 w2896 l2964 w2967 l3019 w3022 l3027; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p6 p8 g1 g3 w2876 l2885 w2896 l2964 w2967 l3019 w3022 l3027; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 k5 p1 p2 p4 p5 p6 p8 g1 g4 w2875 w2876 l2884 l2885 w2896 l2964 w2967 l3019 w3022 l3027; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p6 p8 g1 g5 w2876 l2885 w2896 l2964 w2967 l3019 w3022 l3027; omega
        have e6 : v 6 = 1 := by clear * - j6 p8 g6 w2896 l2964 w2966 l3018 w3022 l3027; omega
        have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p6 p8 g1 g7 w2876 l2885 w2896 l2964 w2967 l3019 w3022 l3027; omega
        have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2876 l2885 w2896 l2964; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
      ·
        have l3028 := L0 (1) (s 6 + q) (by clear * - hs3023; omega) (by clear * - hs3023; omega)
        have l3029 := L0 (1) (s 6 + q - 1) (by clear * - hs3023; omega) (by clear * - hs3023; omega)
        have e0 : v 0 = -1 := by clear * - j0 j7 p7 p8 g0 g7 w2876 l2885 w2896 l2964 w3021 l3028; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 p6 g1 w2967 l3019 w3022 l3029; omega
        have e2 : v 2 = 1 := by clear * - j2 j7 p6 p7 p8 g2 g7 w2896 l2964 w2967 l3019 w3021 w3022 l3028 l3029; omega
        have e3 : v 3 = -1 := by clear * - j0 j7 k3 p7 p8 g3 g7 w2876 l2885 w2896 l2964 w3021 l3028; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 j7 k5 p1 p2 p4 p5 p7 p8 g1 g4 g7 w2875 w2876 l2884 l2885 w2896 l2964 w2967 l3019 w3021 l3028; omega
        have e5 : v 5 = -1 := by clear * - j0 j7 k5 p7 p8 g5 g7 w2876 l2885 w2896 l2964 w3021 l3028; omega
        have e6 : v 6 = 1 := by clear * - j6 g6 w3021 w3022 l3028 l3029; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 p8 g7 w2896 l2964 w2966 l3018; omega
        have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2876 l2885 w2896 l2964; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
    ·
      have l3030 := L7 (0) (s 2 + q) (by clear * - hs2968; omega) (by clear * - hs2968; omega)
      have l3031 := L7 (0) (s 2 + q - 1) (by clear * - hs2968; omega) (by clear * - hs2968; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p8 g0 g1 w2876 l2885 w2896 l2964 w2967 l3031; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p8 g1 w2876 l2885 w2896 l2964 w2967 l3031; omega
      have e2 : v 2 = 1 := by clear * - j2 p8 g2 w2896 l2964 w2967 l3031; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p8 g1 g3 w2876 l2885 w2896 l2964 w2967 l3031; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k7 p1 p2 p4 p5 p6 p7 p8 g1 g4 g6 w2875 w2876 l2884 l2885 w2896 l2964 w2967 l3031; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p2 p8 g1 g5 w2876 l2885 w2896 l2964 w2967 l3031; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j4 j5 j6 j7 k5 k7 p1 p2 p4 p5 p6 p7 p8 g1 g4 g6 w2875 w2876 l2884 l2885 w2896 l2964 w2967 l3031; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p2 p8 g1 g7 w2876 l2885 w2896 l2964 w2967 l3031; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w2876 l2885 w2896 l2964; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11

theorem sub2886 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs2877 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w2875 := Wc (s 0) (s 0 + q) (by ring)
  have w2876 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l2884 := L3 (0) (s 0 + q) (by clear * - hs2877; omega) (by clear * - m3 hs2877; omega)
  have l2885 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2877; omega) (by clear * - hs2877; omega)
  have A2887 := loc2u (s 3 - q)
  have w2888 := Wc (s 3 - q) (s 3) (by ring)
  have w2889 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs2890 : s 3 - q = (s 0 + 0 * K) := by clear * - hs2877; omega
  clear A2887
  have l2891 := L0 (0) (s 3 - q) (by clear * - hs2877; omega) (by clear * - m0 hs2877; omega)
  have l2892 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs2877; omega) (by clear * - hs2877; omega)
  exact sub2893 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs2877 hs2890

theorem sub2873 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A2874 := loc2t (s 0 + q)
  have w2875 := Wc (s 0) (s 0 + q) (by ring)
  have w2876 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2877 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j4 j5 j6 j7 j8 k5 k7 p1 p4 p5 p6 p7 p8 p0 g0 g1 g4 g6 g8 w2875 w2876 A2874; rcases A2874 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2874
  rcases hs2877 with hs2877 | hs2877 | hs2877 | hs2877 | hs2877 | hs2877 | hs2877 | hs2877 | hs2877
  ·
    have l2878 := L0 (0) (s 0 + q) (by clear * - hs2877; omega) (by clear * - hs2877; omega)
    have l2879 := L0 (0) (s 0 + q - 1) (by clear * - hs2877; omega) (by clear * - hs2877; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2876 l2879; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2876 l2879; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w2876 l2879; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2876 l2879; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w2876 l2879; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2876 l2879; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w2876 l2879; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2876 l2879; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w2876 l2879; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
  ·
    have l2880 := L1 (0) (s 0 + q) (by clear * - hs2877; omega) (by clear * - m1 hs2877; omega)
    have l2881 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs2877; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2876 l2881; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2876 l2881; omega
    have e2 : v 2 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k5 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w2875 w2876 l2880 l2881; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2876 l2881; omega
    have e4 : v 4 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k5 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w2875 w2876 l2880 l2881; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2876 l2881; omega
    have e6 : v 6 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k5 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w2875 w2876 l2880 l2881; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2876 l2881; omega
    have e8 : v 8 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k5 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w2875 w2876 l2880 l2881; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
  ·
    have l2882 := L2 (0) (s 0 + q) (by clear * - hs2877; omega) (by clear * - hs2877; omega)
    have l2883 := L2 (0) (s 0 + q - 1) (by clear * - hs2877; omega) (by clear * - hs2877; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2875 w2876 l2882 l2883; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2875 w2876 l2882 l2883; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 k1 p1 p2 g2 w2875 w2876 l2882 l2883; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2875 w2876 l2882 l2883; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w2875 w2876 l2882 l2883; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2875 w2876 l2882 l2883; omega
    have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w2875 w2876 l2882 l2883; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2875 w2876 l2882 l2883; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w2875 w2876 l2882 l2883; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
  ·
    have l2884 := L3 (0) (s 0 + q) (by clear * - hs2877; omega) (by clear * - m3 hs2877; omega)
    have l2885 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2877; omega) (by clear * - hs2877; omega)
    exact sub2886 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs2877
  ·
    have l3032 := L4 (0) (s 0 + q) (by clear * - hs2877; omega) (by clear * - hs2877; omega)
    have l3033 := L4 (0) (s 0 + q - 1) (by clear * - hs2877; omega) (by clear * - hs2877; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2875 w2876 l3032 l3033; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2875 w2876 l3032 l3033; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w2875 w2876 l3032 l3033; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2875 w2876 l3032 l3033; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w2875 w2876 l3032 l3033; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2875 w2876 l3032 l3033; omega
    have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w2875 w2876 l3032 l3033; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2875 w2876 l3032 l3033; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w2875 w2876 l3032 l3033; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
  ·
    have l3034 := L5 (0) (s 0 + q) (by clear * - hs2877; omega) (by clear * - m5 hs2877; omega)
    have l3035 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs2877; omega) (by clear * - hs2877; omega)
    have A3036 := loc2u (s 0 - q)
    have w3037 := Wc (s 0 - q) (s 0) (by ring)
    have w3038 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3039 : ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w2875 hs2877 l3034 w3038 A3036; rcases A3036 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3036
    rcases hs3039 with hs3039 | hs3039 | hs3039
    ·
      have l3040 := L6 (-1) (s 0 - q) (by clear * - hs3039; omega) (by clear * - hs3039; omega)
      have l3041 := L6 (-1) (s 0 - q - 1) (by clear * - hs3039; omega) (by clear * - hs3039; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w3037 w3038 l3040 l3041; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3037 w3038 l3040 l3041; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k5 p1 p2 p3 p4 p5 p6 g2 g4 g6 w3037 w3038 l3040 l3041; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w3037 w3038 l3040 l3041; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k5 p1 p2 p3 p4 p5 p6 g2 g4 g6 w3037 w3038 l3040 l3041; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3037 w3038 l3040 l3041; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 g6 w2875 l3034 w3037 l3040; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3037 w3038 l3040 l3041; omega
      have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w3037 w3038 l3040 l3041; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
    ·
      have l3042 := L7 (-1) (s 0 - q) (by clear * - hs3039; omega) (by clear * - m7 hs3039; omega)
      have l3043 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3039; omega) (by clear * - hs3039; omega)
      have A3044 := loc2t (s 5 + q)
      have w3045 := Wc (s 5) (s 5 + q) (by ring)
      have w3046 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3047 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w2875 hs2877 l3034 hs3039 w3045 A3044; rcases A3044 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3044
      have l3048 := L7 (0) (s 5 + q) (by clear * - hs3047; omega) (by clear * - hs3047; omega)
      have l3049 := L7 (0) (s 5 + q - 1) (by clear * - hs3047; omega) (by clear * - hs3047; omega)
      have A3050 := loc2t (s 1 + q)
      have w3051 := Wc (s 1) (s 1 + q) (by ring)
      have w3052 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3053 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 j1 j5 j7 p1 p7 g1 g5 g7 w2875 hs2877 l3034 hs3039 w3046 hs3047 l3049 w3051 A3050; rcases A3050 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3050
      rcases hs3053 with hs3053 | hs3053 | hs3053
      ·
        have l3054 := L5 (0) (s 1 + q) (by clear * - hs3053; omega) (by clear * - hs3053; omega)
        have l3055 := L5 (0) (s 1 + q - 1) (by clear * - hs3053; omega) (by clear * - hs3053; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p5 g0 g1 w2876 l3035 w3045 w3046 l3048 l3049 w3051 l3054; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 g1 w2875 l3034 w3051 l3054; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 g1 g2 g4 w2876 l3035 w3045 w3046 l3048 l3049 w3051 l3054; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p5 g1 g3 w2876 l3035 w3045 w3046 l3048 l3049 w3051 l3054; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 g1 g2 g4 w2876 l3035 w3045 w3046 l3048 l3049 w3051 l3054; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p5 g1 g5 w2876 l3035 w3045 w3046 l3048 l3049 w3051 l3054; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j6 j7 k7 p1 p5 p6 p7 g1 g6 w2876 l3035 w3045 w3046 l3048 l3049 w3051 l3054; omega
        have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p5 g1 g7 w2876 l3035 w3045 w3046 l3048 l3049 w3051 l3054; omega
        have e8 : v 8 = 1 := by clear * - j8 p5 p8 p0 g8 w2876 l3035 w3046 l3049; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
      ·
        have l3056 := L7 (0) (s 1 + q) (by clear * - hs3053; omega) (by clear * - m1 m2 m3 m4 hs3047; omega)
        have l3057 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs3053; omega) (by clear * - hs3053; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w3038 l3043 w3052 l3057; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p1 g1 w3038 l3043 w3052 l3057; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 g1 g2 g4 w2876 l3035 w3046 l3049 w3051 l3056; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w3038 l3043 w3052 l3057; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 g1 g2 g4 w2876 l3035 w3046 l3049 w3051 l3056; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w3038 l3043 w3052 l3057; omega
        have e6 : v 6 = 1 := by clear * - j6 p1 p6 g6 w2875 l3034 w3052 l3057; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w3038 l3043 w3052 l3057; omega
        have e8 : v 8 = 1 := by clear * - j8 p5 p8 p0 g8 w2876 l3035 w3046 l3049; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
      ·
        have l3058 := L7 (0) (s 1 + q) (by clear * - hs3053; omega) (by clear * - hs3053; omega)
        have l3059 := L7 (0) (s 1 + q - 1) (by clear * - hs3053; omega) (by clear * - hs3053; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p5 g0 g1 w2876 l3035 w3046 l3049 w3051 l3058; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p5 g1 w2876 l3035 w3046 l3049 w3051 l3058; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 g1 g2 g4 w2876 l3035 w3046 l3049 w3051 l3058; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p5 g1 g3 w2876 l3035 w3046 l3049 w3051 l3058; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 g1 g2 g4 w2876 l3035 w3046 l3049 w3051 l3058; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p5 g1 g5 w2876 l3035 w3046 l3049 w3051 l3058; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j6 j7 k7 p1 p5 p6 p7 g1 g6 w2875 w2876 l3034 l3035 w3046 l3049 w3051 l3058; omega
        have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p5 g1 g7 w2876 l3035 w3046 l3049 w3051 l3058; omega
        have e8 : v 8 = 1 := by clear * - j8 p5 p8 p0 g8 w2876 l3035 w3046 l3049; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
    ·
      have l3060 := L8 (-1) (s 0 - q) (by clear * - hs3039; omega) (by clear * - hs3039; omega)
      have l3061 := L8 (-1) (s 0 - q - 1) (by clear * - hs3039; omega) (by clear * - hs3039; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w3037 l3060; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w3037 l3060; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w3037 l3060; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w3037 l3060; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w3037 l3060; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w3037 l3060; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w2875 l3034 w3037 l3060; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w3037 l3060; omega
      have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w2875 l3034 w3037 l3060; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
  ·
    have l3062 := L6 (0) (s 0 + q) (by clear * - hs2877; omega) (by clear * - hs2877; omega)
    have l3063 := L6 (0) (s 0 + q - 1) (by clear * - hs2877; omega) (by clear * - hs2877; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2875 w2876 l3062 l3063; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2875 w2876 l3062 l3063; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k5 p1 p2 p3 p4 p5 p6 g2 g4 g6 w2875 w2876 l3062 l3063; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2875 w2876 l3062 l3063; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k5 p1 p2 p3 p4 p5 p6 g2 g4 g6 w2875 w2876 l3062 l3063; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2875 w2876 l3062 l3063; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k5 p1 p2 p3 p4 p5 p6 g2 g4 g6 w2875 w2876 l3062 l3063; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2875 w2876 l3062 l3063; omega
    have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w2875 w2876 l3062 l3063; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
  ·
    have l3064 := L7 (0) (s 0 + q) (by clear * - hs2877; omega) (by clear * - m7 hs2877; omega)
    have l3065 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs2877; omega) (by clear * - hs2877; omega)
    have A3066 := loc2t (s 1 + q)
    have w3067 := Wc (s 1) (s 1 + q) (by ring)
    have w3068 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3069 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 p1 p0 g0 g1 hs2877 w3067 A3066; rcases A3066 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3066
    have l3070 := L7 (0) (s 1 + q) (by clear * - hs3069; omega) (by clear * - hs3069; omega)
    have l3071 := L7 (0) (s 1 + q - 1) (by clear * - hs3069; omega) (by clear * - hs3069; omega)
    have A3072 := loc2t (s 5 + q)
    have w3073 := Wc (s 5) (s 5 + q) (by ring)
    have w3074 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3075 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j1 j6 j7 k7 p1 p6 p7 p0 g1 g6 hs2877 w3067 hs3069 l3070 w3073 A3072; rcases A3072 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3072
    have l3076 := L7 (0) (s 5 + q) (by clear * - hs3075; omega) (by clear * - hs3075; omega)
    have l3077 := L7 (0) (s 5 + q - 1) (by clear * - hs3075; omega) (by clear * - hs3075; omega)
    have A3078 := loc2t (s 2 + q)
    have w3079 := Wc (s 2) (s 2 + q) (by ring)
    have w3080 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3081 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 hs3069 hs3075; omega
    clear A3078
    have l3082 := L7 (0) (s 2 + q) (by clear * - hs3081; omega) (by clear * - hs3081; omega)
    have l3083 := L7 (0) (s 2 + q - 1) (by clear * - hs3081; omega) (by clear * - hs3081; omega)
    have A3084 := loc2t (s 3 + q)
    have w3085 := Wc (s 3) (s 3 + q) (by ring)
    have w3086 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3087 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 hs3069 hs3075; omega
    clear A3084
    have l3088 := L7 (0) (s 3 + q) (by clear * - hs3087; omega) (by clear * - hs3087; omega)
    have l3089 := L7 (0) (s 3 + q - 1) (by clear * - hs3087; omega) (by clear * - hs3087; omega)
    have A3090 := loc2t (s 4 + q)
    have w3091 := Wc (s 4) (s 4 + q) (by ring)
    have w3092 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3093 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 hs3069 hs3075; omega
    clear A3090
    have l3094 := L7 (0) (s 4 + q) (by clear * - hs3093; omega) (by clear * - hs3093; omega)
    have l3095 := L7 (0) (s 4 + q - 1) (by clear * - hs3093; omega) (by clear * - hs3093; omega)
    have A3096 := loc2t (s 6 + q)
    have w3097 := Wc (s 6) (s 6 + q) (by ring)
    have w3098 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3099 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 8 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j1 j5 p1 p6 p0 g0 g1 g5 hs2877 w3067 hs3069 l3070 w3074 l3077 w3098 A3096; rcases A3096 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3096
    rcases hs3099 with hs3099 | hs3099
    ·
      have l3100 := L7 (0) (s 6 + q) (by clear * - hs3099; omega) (by clear * - hs3099; omega)
      have l3101 := L7 (0) (s 6 + q - 1) (by clear * - hs3099; omega) (by clear * - hs3099; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 g0 g1 w2876 l3065 w3067 l3070 w3097 l3100; omega
      have e1 : v 1 = -1 := by clear * - j1 p1 g1 w2875 l3064 w3067 l3070; omega
      have e2 : v 2 = 1 := by clear * - j2 p2 g2 w3067 l3070 w3079 l3082; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 g1 g3 w2876 l3065 w3067 l3070 w3097 l3100; omega
      have e4 : v 4 = 1 := by clear * - j4 p4 p5 g4 w3074 l3077 w3085 l3088; omega
      have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 g1 g5 w2876 l3065 w3067 l3070 w3097 l3100; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 g6 w3073 l3076 w3097 l3100; omega
      have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 g1 g7 w2876 l3065 w3067 l3070 w3097 l3100; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 p0 g8 w2876 l3065 w3097 l3100; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
    ·
      have l3102 := L8 (0) (s 6 + q) (by clear * - hs3099; omega) (by clear * - hq1 m6 hs2877; omega)
      have l3103 := L7 (0) (s 6 + q - 1) (by clear * - m1 m2 m3 m4 m5 hs3069; omega) (by clear * - hs3099; omega)
      have A3104 := loc2t (s 7 + q)
      have w3105 := Wc (s 7) (s 7 + q) (by ring)
      have w3106 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (clear * - hq1 m1 m2 m3 m4 m6 j0 j1 p1 p0 g0 g1 hs2877 w3067 hs3069 l3070 hs3075 hs3099 w3105 A3104; rcases A3104 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3107 := L8 (0) (s 0 + q) (by clear * - hs2877; omega) (by clear * - hs2877; omega)
    have l3108 := L8 (0) (s 0 + q - 1) (by clear * - hs2877; omega) (by clear * - hs2877; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2875 l3107; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w2875 l3107; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w2875 l3107; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w2875 l3107; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w2875 l3107; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2875 l3107; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w2875 l3107; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2875 l3107; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g8 w2875 l3107; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T11
theorem sub3109 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3110 := loc2t (s 7 + q)
  have w3111 := Wc (s 7) (s 7 + q) (by ring)
  have w3112 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3113 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) ∨ s 7 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) ∨ s 7 + q = (s 4 + 1 * K) ∨ ((s 4 + 1 * K) < s 7 + q ∧ s 7 + q < (s 5 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j6 j7 j8 p1 p3 p6 p7 p8 p0 g0 g1 g3 g6 g7 g8 w3111 w3112 A3110; rcases A3110 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3110
  rcases hs3113 with hs3113 | hs3113 | hs3113 | hs3113 | hs3113 | hs3113
  ·
    have l3114 := L8 (0) (s 7 + q) (by clear * - hs3113; omega) (by clear * - hs3113; omega)
    have l3115 := L8 (0) (s 7 + q - 1) (by clear * - hs3113; omega) (by clear * - hs3113; omega)
    have A3116 := loc2t (s 5 + q)
    have w3117 := Wc (s 5) (s 5 + q) (by ring)
    have w3118 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3119 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j6 j7 p6 p7 g6 g7 w3111 hs3113 l3114 w3117 A3116; rcases A3116 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3116
    have l3120 := L5 (0) (s 5 + q) (by clear * - hs3119; omega) (by clear * - hs3119; omega)
    have l3121 := L5 (0) (s 5 + q - 1) (by clear * - hs3119; omega) (by clear * - hs3119; omega)
    have A3122 := loc2t (s 0 + q)
    have w3123 := Wc (s 0) (s 0 + q) (by ring)
    have w3124 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m4 m6 m7 j6 j7 p6 p7 p0 g6 g7 w3111 hs3113 l3114 hs3119 w3124 A3122; rcases A3122 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3125 := L2 (1) (s 7 + q) (by clear * - hs3113; omega) (by clear * - m2 hs3113; omega)
    have l3126 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs3113; omega) (by clear * - hs3113; omega)
    have A3127 := loc2t (s 0 + q)
    have w3128 := Wc (s 0) (s 0 + q) (by ring)
    have w3129 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3130 : s 0 + q = (s 3 + 0 * K) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j3 j4 j5 j6 j8 k3 k5 p1 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w3111 w3112 hs3113 l3125 l3126 w3128 w3129 A3127; rcases A3127 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3127
    have l3131 := L3 (0) (s 0 + q) (by clear * - hs3130; omega) (by clear * - m3 hs3130; omega)
    have l3132 := L2 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs3113; omega) (by clear * - hs3130; omega)
    have A3133 := loc2t (s 1 + q)
    have w3134 := Wc (s 1) (s 1 + q) (by ring)
    have w3135 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3136 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 j0 j1 j3 j4 j5 j6 j8 k3 k5 p1 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w3111 w3112 l3125 l3126 hs3130 w3134 w3135 A3133; rcases A3133 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3133
    have l3137 := L6 (0) (s 1 + q) (by clear * - hs3136; omega) (by clear * - hs3136; omega)
    have l3138 := L6 (0) (s 1 + q - 1) (by clear * - hs3136; omega) (by clear * - hs3136; omega)
    have A3139 := loc2t (s 2 + q)
    have w3140 := Wc (s 2) (s 2 + q) (by ring)
    have w3141 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m3 m4 m5 m7 m8 hlast j0 j1 j3 j4 j5 j6 j8 k3 k5 p1 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w3111 w3112 hs3113 l3125 l3126 hs3130 hs3136 w3140 A3139; rcases A3139 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3142 := L2 (1) (s 7 + q) (by clear * - hs3113; omega) (by clear * - hs3113; omega)
    have l3143 := L2 (1) (s 7 + q - 1) (by clear * - hs3113; omega) (by clear * - hs3113; omega)
    have A3144 := loc2t (s 1 + q)
    have w3145 := Wc (s 1) (s 1 + q) (by ring)
    have w3146 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3147 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m3 m4 m7 m8 hlast j0 j1 j3 j4 j5 j6 j8 k3 k5 p1 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w3111 w3112 hs3113 l3142 l3143 w3145 w3146 A3144; rcases A3144 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3144
    have l3148 := L5 (0) (s 1 + q) (by clear * - hs3147; omega) (by clear * - hs3147; omega)
    have l3149 := L5 (0) (s 1 + q - 1) (by clear * - hs3147; omega) (by clear * - hs3147; omega)
    have A3150 := loc2t (s 2 + q)
    have w3151 := Wc (s 2) (s 2 + q) (by ring)
    have w3152 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3153 : s 2 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m7 m8 hlast j0 j1 j3 j4 j5 j8 k3 k5 p1 p2 p3 p4 p5 p8 p0 g1 g4 g8 w3111 hs3113 l3142 w3145 hs3147 l3148 w3151 w3152 A3150; rcases A3150 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3150
    have l3154 := L6 (0) (s 2 + q) (by clear * - hs3153; omega) (by clear * - hq1 hs3113; omega)
    have l3155 := L5 (0) (s 2 + q - 1) (by clear * - m1 hs3147; omega) (by clear * - hs3153; omega)
    have A3156 := loc2t (s 3 + q)
    have w3157 := Wc (s 3) (s 3 + q) (by ring)
    have w3158 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3159 : s 3 + q = (s 0 + 1 * K) := by clear * - hq1 m0 m3 m4 m7 m8 hlast j0 j1 j4 j5 j8 k5 p1 p3 p4 p5 p8 p0 g1 g4 g8 w3111 hs3113 l3142 w3145 hs3147 l3148 hs3153 w3157 w3158 A3156; rcases A3156 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3156
    have l3160 := L0 (1) (s 3 + q) (by clear * - hs3159; omega) (by clear * - hq1 m3 m4 hs3147; omega)
    have l3161 := L8 (0) (s 3 + q - 1) (by clear * - m8 hlast hs3159; omega) (by clear * - hs3159; omega)
    have A3162 := loc2t (s 0 + q)
    have w3163 := Wc (s 0) (s 0 + q) (by ring)
    have w3164 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m3 m4 m7 m8 hlast j0 j1 j3 j4 j5 j8 k3 k5 p1 p3 p4 p5 p8 p0 g1 g4 g8 w3111 hs3113 l3142 w3145 hs3147 l3148 hs3159 w3163 A3162; rcases A3162 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3165 := L3 (1) (s 7 + q) (by clear * - hs3113; omega) (by clear * - hs3113; omega)
    have l3166 := L3 (1) (s 7 + q - 1) (by clear * - hs3113; omega) (by clear * - hs3113; omega)
    have A3167 := loc2t (s 0 + q)
    have w3168 := Wc (s 0) (s 0 + q) (by ring)
    have w3169 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m4 m7 m8 hlast j0 j4 j5 j6 j7 j8 k5 p4 p5 p6 p7 p8 p0 g4 g6 g7 g8 w3111 hs3113 l3165 w3168 A3167; rcases A3167 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3170 := L4 (1) (s 7 + q) (by clear * - hs3113; omega) (by clear * - m4 hs3113; omega)
    have l3171 := L3 (1) (s 7 + q - 1) (by clear * - m3 hs3113; omega) (by clear * - hs3113; omega)
    have A3172 := loc2t (s 0 + q)
    have w3173 := Wc (s 0) (s 0 + q) (by ring)
    have w3174 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3175 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m7 m8 hlast j0 j4 j5 j6 k5 p4 p5 p6 p7 g4 g6 w3112 hs3113 l3171 w3173 w3174 A3172; rcases A3172 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3172
    have l3176 := L5 (0) (s 0 + q) (by clear * - hs3175; omega) (by clear * - m5 hs3175; omega)
    have l3177 := L4 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs3113; omega) (by clear * - hs3175; omega)
    have A3178 := loc2t (s 1 + q)
    have w3179 := Wc (s 1) (s 1 + q) (by ring)
    have w3180 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m7 m8 hlast j0 j1 j5 j6 j8 k5 p1 p5 p6 p8 p0 g1 g6 g8 w3111 hs3113 l3170 hs3175 w3179 A3178; rcases A3178 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3181 := L4 (1) (s 7 + q) (by clear * - hs3113; omega) (by clear * - hs3113; omega)
    have l3182 := L4 (1) (s 7 + q - 1) (by clear * - hs3113; omega) (by clear * - hs3113; omega)
    have A3183 := loc2t (s 0 + q)
    have w3184 := Wc (s 0) (s 0 + q) (by ring)
    have w3185 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3186 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m7 m8 hlast j0 j5 j6 j7 k5 p5 p6 p7 g6 g7 w3111 hs3113 l3181 w3184 w3185 A3183; rcases A3183 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3183
    have l3187 := L5 (0) (s 0 + q) (by clear * - hs3186; omega) (by clear * - m5 hs3186; omega)
    have l3188 := L4 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs3113; omega) (by clear * - hs3186; omega)
    have A3189 := loc2t (s 1 + q)
    have w3190 := Wc (s 1) (s 1 + q) (by ring)
    have w3191 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m7 j0 j1 j5 j6 j8 k5 p1 p5 p6 p8 p0 g1 g6 g8 w3111 hs3113 l3181 hs3186 w3190 A3189; rcases A3189 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3192 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3193 := loc2t (s 0 + q)
  have w3194 := Wc (s 0) (s 0 + q) (by ring)
  have w3195 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3196 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g6 g7 g8 w3194 w3195 A3193; rcases A3193 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3193
  rcases hs3196 with hs3196 | hs3196
  ·
    have l3197 := L3 (0) (s 0 + q) (by clear * - hs3196; omega) (by clear * - m3 hs3196; omega)
    have l3198 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3196; omega) (by clear * - hs3196; omega)
    have A3199 := loc2t (s 3 + q)
    have w3200 := Wc (s 3) (s 3 + q) (by ring)
    have w3201 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3202 : s 3 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 j0 j4 j5 j6 j7 j8 k5 p3 p4 p5 p6 p7 p8 p0 g4 g6 g7 g8 w3194 w3195 hs3196 l3197 l3198 w3200 w3201 A3199; rcases A3199 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3199
    have l3203 := L5 (0) (s 3 + q) (by clear * - hs3202; omega) (by clear * - m5 hs3202; omega)
    have l3204 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs3202; omega) (by clear * - hs3202; omega)
    have A3205 := loc2t (s 1 + q)
    have w3206 := Wc (s 1) (s 1 + q) (by ring)
    have w3207 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3208 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j1 j4 p1 p4 g1 g4 w3194 hs3196 l3197 hs3202 w3206 A3205; rcases A3205 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3205
    have l3209 := L3 (0) (s 1 + q) (by clear * - hs3208; omega) (by clear * - hs3208; omega)
    have l3210 := L3 (0) (s 1 + q - 1) (by clear * - hs3208; omega) (by clear * - hs3208; omega)
    have A3211 := loc2t (s 2 + q)
    have w3212 := Wc (s 2) (s 2 + q) (by ring)
    have w3213 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3214 : s 2 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m5 m6 m7 m8 hlast j1 j6 j7 j8 p1 p2 p6 p7 p8 p0 g1 g6 g7 g8 w3194 w3195 l3197 l3198 w3200 hs3202 l3203 hs3208 w3212 w3213 A3211; rcases A3211 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3211
    have l3215 := L4 (0) (s 2 + q) (by clear * - hs3214; omega) (by clear * - m4 hs3214; omega)
    have l3216 := L3 (0) (s 2 + q - 1) (by clear * - m1 hs3208; omega) (by clear * - hs3214; omega)
    have A3217 := loc2t (s 5 + q)
    have w3218 := Wc (s 5) (s 5 + q) (by ring)
    have w3219 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3220 : s 5 + q = (s 1 + 1 * K) := by clear * - hA m4 m5 m6 m7 m8 hlast j6 j7 j8 p3 p5 p6 p7 p8 p0 g6 g7 g8 w3195 hs3196 l3198 w3201 hs3202 l3204 hs3208 w3218 w3219 A3217; rcases A3217 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3217
    have l3221 := L1 (1) (s 5 + q) (by clear * - hs3220; omega) (by clear * - m1 hs3220; omega)
    have l3222 := L0 (1) (s 5 + q - 1) (by clear * - m0 hs3220; omega) (by clear * - hs3220; omega)
    have A3223 := loc2t (s 4 + q)
    have w3224 := Wc (s 4) (s 4 + q) (by ring)
    have w3225 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3226 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hA m1 m4 m5 m6 m7 m8 hlast j6 j7 j8 p4 p6 p7 p8 g6 g7 g8 hs3196 w3200 hs3202 l3203 hs3214 hs3220 w3225 A3223; rcases A3223 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3223
    have l3227 := L0 (1) (s 4 + q) (by clear * - hs3226; omega) (by clear * - hs3226; omega)
    have l3228 := L0 (1) (s 4 + q - 1) (by clear * - hs3226; omega) (by clear * - hs3226; omega)
    have A3229 := loc2t (s 6 + q)
    have w3230 := Wc (s 6) (s 6 + q) (by ring)
    have w3231 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3232 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - m5 m6 m7 m8 hlast j7 j8 p7 p8 p0 g7 g8 w3195 hs3196 l3198 hs3208 hs3220 hs3226 w3230 A3229; rcases A3229 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3229
    have l3233 := L1 (1) (s 6 + q) (by clear * - hs3232; omega) (by clear * - hs3232; omega)
    have l3234 := L1 (1) (s 6 + q - 1) (by clear * - hs3232; omega) (by clear * - hs3232; omega)
    have A3235 := loc2t (s 7 + q)
    have w3236 := Wc (s 7) (s 7 + q) (by ring)
    have w3237 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3238 : s 7 + q = (s 2 + 1 * K) := by clear * - m2 m5 m6 m7 m8 hlast j0 j1 j4 j5 j6 j7 k5 p1 p4 p5 p6 p7 g1 g4 g6 g7 w3194 w3195 l3197 l3198 w3200 l3203 hs3208 hs3220 hs3226 w3230 l3233 w3236 w3237 A3235; rcases A3235 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3235
    have l3239 := L2 (1) (s 7 + q) (by clear * - hs3238; omega) (by clear * - m7 m8 hlast hs3196; omega)
    have l3240 := L1 (1) (s 7 + q - 1) (by clear * - m5 m6 hs3220; omega) (by clear * - hs3238; omega)
    have A3241 := loc2t (s 8 + q)
    have w3242 := Wc (s 8) (s 8 + q) (by ring)
    have w3243 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs3244 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 hlast hs3196 hs3238; omega
    clear A3241
    have l3245 := L2 (1) (s 8 + q) (by clear * - hs3244; omega) (by clear * - hs3244; omega)
    have l3246 := L2 (1) (s 8 + q - 1) (by clear * - hs3244; omega) (by clear * - hs3244; omega)
    have A3247 := loc2u (s 0 - q)
    have w3248 := Wc (s 0 - q) (s 0) (by ring)
    have w3249 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - m5 m6 m7 m8 hlast j0 j1 j4 j5 j6 k5 p1 p4 p5 p6 g1 g4 g6 w3194 l3197 hs3202 hs3220 hs3226 w3230 l3233 hs3244 w3248 w3249 A3247; rcases A3247 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3250 := L5 (0) (s 0 + q) (by clear * - hs3196; omega) (by clear * - m5 hs3196; omega)
    have l3251 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3196; omega) (by clear * - hs3196; omega)
    have A3252 := loc2t (s 1 + q)
    have w3253 := Wc (s 1) (s 1 + q) (by ring)
    have w3254 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3255 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j6 j7 j8 p1 p6 p7 p8 g1 g6 g7 g8 w3194 hs3196 l3250 w3253 A3252; rcases A3252 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3252
    have l3256 := L5 (0) (s 1 + q) (by clear * - hs3255; omega) (by clear * - hs3255; omega)
    have l3257 := L5 (0) (s 1 + q - 1) (by clear * - hs3255; omega) (by clear * - hs3255; omega)
    have A3258 := loc2t (s 5 + q)
    have w3259 := Wc (s 5) (s 5 + q) (by ring)
    have w3260 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 j6 j7 j8 p5 p6 p7 p8 p0 g6 g7 g8 w3195 hs3196 l3251 hs3255 w3259 w3260 A3258; rcases A3258 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3261 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3262 := loc2t (s 5 + q)
  have w3263 := Wc (s 5) (s 5 + q) (by ring)
  have w3264 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs3265 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ ((s 2 + 1 * K) < s 5 + q ∧ s 5 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 j6 j7 j8 k3 p1 p3 p4 p5 p6 p7 p8 p0 g0 g1 g4 g5 g6 g7 g8 w3263 w3264 A3262; rcases A3262 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3262
  rcases hs3265 with hs3265 | hs3265
  ·
    have l3266 := L6 (0) (s 5 + q) (by clear * - hs3265; omega) (by clear * - hs3265; omega)
    have l3267 := L6 (0) (s 5 + q - 1) (by clear * - hs3265; omega) (by clear * - hs3265; omega)
    have A3268 := loc2t (s 2 + q)
    have w3269 := Wc (s 2) (s 2 + q) (by ring)
    have w3270 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3271 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m7 m8 hlast j0 j1 j2 j3 j5 j7 j8 k3 p1 p2 p3 p5 p7 p8 p0 g0 g1 g2 g5 g7 g8 w3264 hs3265 l3267 w3269 w3270 A3268; rcases A3268 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3268
    have l3272 := L3 (0) (s 2 + q) (by clear * - hs3271; omega) (by clear * - hs3271; omega)
    have l3273 := L3 (0) (s 2 + q - 1) (by clear * - hs3271; omega) (by clear * - hs3271; omega)
    have A3274 := loc2t (s 3 + q)
    have w3275 := Wc (s 3) (s 3 + q) (by ring)
    have w3276 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3277 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by clear * - hA m0 m1 m4 m7 m8 hlast j0 j1 j4 j5 j7 j8 p1 p2 p4 p5 p7 p8 p0 g0 g1 g4 g5 g7 g8 hs3265 w3270 hs3271 l3273 w3275 A3274; rcases A3274 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3274
    have l3278 := L3 (0) (s 3 + q) (by clear * - hs3277; omega) (by clear * - hs3277; omega)
    have l3279 := L3 (0) (s 3 + q - 1) (by clear * - hs3277; omega) (by clear * - hs3277; omega)
    have A3280 := loc2t (s 0 + q)
    have w3281 := Wc (s 0) (s 0 + q) (by ring)
    have w3282 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m7 m8 hlast j0 j1 j7 j8 p1 p2 p7 p8 p0 g0 g1 g7 g8 hs3265 w3270 l3273 hs3277 w3281 w3282 A3280; rcases A3280 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3283 := L2 (1) (s 5 + q) (by clear * - hs3265; omega) (by clear * - hs3265; omega)
    have l3284 := L2 (1) (s 5 + q - 1) (by clear * - hs3265; omega) (by clear * - hs3265; omega)
    have A3285 := loc2t (s 0 + q)
    have w3286 := Wc (s 0) (s 0 + q) (by ring)
    have w3287 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m5 m6 m7 m8 hlast j0 j3 j4 j5 j6 j7 j8 k3 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w3263 hs3265 l3283 w3286 A3285; rcases A3285 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3288 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3289 := loc2t (s 0 + q)
  have w3290 := Wc (s 0) (s 0 + q) (by ring)
  have w3291 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3292 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3290 w3291 A3289; rcases A3289 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3289
  rcases hs3292 with hs3292 | hs3292 | hs3292 | hs3292 | hs3292 | hs3292 | hs3292 | hs3292 | hs3292
  ·
    have l3293 := L0 (0) (s 0 + q) (by clear * - hs3292; omega) (by clear * - hs3292; omega)
    have l3294 := L0 (0) (s 0 + q - 1) (by clear * - hs3292; omega) (by clear * - hs3292; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3291 l3294; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3291 l3294; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3291 l3294; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w3291 l3294; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3291 l3294; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3291 l3294; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w3291 l3294; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3291 l3294; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3291 l3294; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T12
  ·
    have l3295 := L1 (0) (s 0 + q) (by clear * - hs3292; omega) (by clear * - m1 hs3292; omega)
    have l3296 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs3292; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3291 l3296; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3291 l3296; omega
    have e2 : v 2 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k6 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3290 w3291 l3295 l3296; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w3291 l3296; omega
    have e4 : v 4 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k6 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3290 w3291 l3295 l3296; omega
    have e5 : v 5 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k6 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3290 w3291 l3295 l3296; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w3291 l3296; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3291 l3296; omega
    have e8 : v 8 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k6 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3290 w3291 l3295 l3296; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T12
  ·
    have l3297 := L2 (0) (s 0 + q) (by clear * - hs3292; omega) (by clear * - hs3292; omega)
    have l3298 := L2 (0) (s 0 + q - 1) (by clear * - hs3292; omega) (by clear * - hs3292; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3290 w3291 l3297 l3298; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3290 w3291 l3297 l3298; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 k1 p1 p2 g2 w3290 w3291 l3297 l3298; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w3290 w3291 l3297 l3298; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g8 w3290 w3291 l3297 l3298; omega
    have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g8 w3290 w3291 l3297 l3298; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w3290 w3291 l3297 l3298; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3290 w3291 l3297 l3298; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k6 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g8 w3290 w3291 l3297 l3298; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T12
  ·
    have l3299 := L3 (0) (s 0 + q) (by clear * - hs3292; omega) (by clear * - m3 hs3292; omega)
    have l3300 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3292; omega) (by clear * - hs3292; omega)
    have A3301 := loc2u (s 3 - q)
    have w3302 := Wc (s 3 - q) (s 3) (by ring)
    have w3303 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs3304 : s 3 - q = (s 0 + 0 * K) := by clear * - hs3292; omega
    clear A3301
    have l3305 := L0 (0) (s 3 - q) (by clear * - hs3292; omega) (by clear * - m0 hs3292; omega)
    have l3306 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs3292; omega) (by clear * - hs3292; omega)
    have A3307 := loc2u (s 5 - q)
    have w3308 := Wc (s 5 - q) (s 5) (by ring)
    have w3309 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs3310 : ((s 2 + 0 * K) < s 5 - q ∧ s 5 - q < (s 3 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 k3 p1 p3 p4 p5 g1 g4 g5 w3291 hs3292 l3300 w3308 w3309 A3307; rcases A3307 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3307
    have l3311 := L2 (0) (s 5 - q) (by clear * - hs3310; omega) (by clear * - hs3310; omega)
    have l3312 := L2 (0) (s 5 - q - 1) (by clear * - hs3310; omega) (by clear * - hs3310; omega)
    have A3313 := loc2t (s 1 + q)
    have w3314 := Wc (s 1) (s 1 + q) (by ring)
    have w3315 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3316 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m3 m5 m6 m7 m8 hlast j1 j4 p1 p4 g1 g4 w3290 hs3292 l3299 hs3310 w3314 A3313; rcases A3313 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3313
    have l3317 := L3 (0) (s 1 + q) (by clear * - hs3316; omega) (by clear * - hs3316; omega)
    have l3318 := L3 (0) (s 1 + q - 1) (by clear * - hs3316; omega) (by clear * - hs3316; omega)
    have A3319 := loc2t (s 2 + q)
    have w3320 := Wc (s 2) (s 2 + q) (by ring)
    have w3321 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3322 : s 2 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m5 m6 m7 m8 hlast j1 j4 j5 p1 p2 p4 p5 g1 g4 g5 w3290 l3299 w3308 hs3310 l3311 w3320 w3321 A3319; rcases A3319 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3319
    have l3323 := L4 (0) (s 2 + q) (by clear * - hs3322; omega) (by clear * - hs3310; omega)
    have l3324 := L3 (0) (s 2 + q - 1) (by clear * - m1 hs3316; omega) (by clear * - hs3322; omega)
    have A3325 := loc2t (s 8 + q)
    have w3326 := Wc (s 8) (s 8 + q) (by ring)
    have w3327 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs3328 : s 8 + q = (s 2 + 1 * K) := by clear * - m0 m4 m5 m6 m7 m8 hlast j0 j1 j3 j6 j7 k3 p1 p3 p6 p7 p8 p0 g1 g6 g7 w3308 hs3310 l3311 w3314 hs3316 l3317 w3326 w3327 A3325; rcases A3325 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3325
    have l3329 := L2 (1) (s 8 + q) (by clear * - hs3328; omega) (by clear * - m2 hs3328; omega)
    have l3330 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs3328; omega) (by clear * - hs3328; omega)
    have A3331 := loc2t (s 4 + q)
    have w3332 := Wc (s 4) (s 4 + q) (by ring)
    have w3333 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3334 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hA m0 m1 m5 m6 m7 j0 j1 j3 j4 j5 k3 p1 p3 p4 p5 p0 g1 g4 g5 w3291 hs3292 l3300 w3308 hs3310 l3311 hs3322 hs3328 w3332 w3333 A3331; rcases A3331 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3331
    have l3335 := L0 (1) (s 4 + q) (by clear * - hs3334; omega) (by clear * - hs3334; omega)
    have l3336 := L0 (1) (s 4 + q - 1) (by clear * - hs3334; omega) (by clear * - hs3334; omega)
    have A3337 := loc2t (s 5 + q)
    have w3338 := Wc (s 5) (s 5 + q) (by ring)
    have w3339 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m1 m4 m5 m6 m7 j1 j4 j5 p1 p4 p5 g1 g4 g5 w3290 hs3292 l3299 hs3310 hs3328 hs3334 w3338 A3337; rcases A3337 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3340 := L4 (0) (s 0 + q) (by clear * - hs3292; omega) (by clear * - hs3292; omega)
    have l3341 := L4 (0) (s 0 + q - 1) (by clear * - hs3292; omega) (by clear * - hs3292; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3290 w3291 l3340 l3341; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3290 w3291 l3340 l3341; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w3290 w3291 l3340 l3341; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w3290 w3291 l3340 l3341; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 g2 g4 w3290 w3291 l3340 l3341; omega
    have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w3290 w3291 l3340 l3341; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w3290 w3291 l3340 l3341; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3290 w3291 l3340 l3341; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w3290 w3291 l3340 l3341; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T12
  ·
    have l3342 := L6 (0) (s 0 + q) (by clear * - hs3292; omega) (by clear * - m6 hs3292; omega)
    have l3343 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3292; omega) (by clear * - hs3292; omega)
    have A3344 := loc2u (s 0 - q)
    have w3345 := Wc (s 0 - q) (s 0) (by ring)
    have w3346 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3347 : ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j7 p7 g0 g7 w3290 hs3292 l3342 w3346 A3344; rcases A3344 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3344
    rcases hs3347 with hs3347 | hs3347 | hs3347
    ·
      have l3348 := L6 (-1) (s 0 - q) (by clear * - hs3347; omega) (by clear * - hs3347; omega)
      have l3349 := L6 (-1) (s 0 - q - 1) (by clear * - hs3347; omega) (by clear * - hs3347; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w3290 l3342 w3346 l3349; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3290 l3342 w3346 l3349; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 p1 p2 p3 p4 p5 g2 g4 g5 w3290 w3291 l3342 l3343 w3346 l3349; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w3290 l3342 w3346 l3349; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 p1 p2 p3 p4 p5 g2 g4 g5 w3290 w3291 l3342 l3343 w3346 l3349; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 p1 p2 p3 p4 p5 g2 g4 g5 w3290 w3291 l3342 l3343 w3346 l3349; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w3290 l3342 w3346 l3349; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3290 l3342 w3346 l3349; omega
      have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w3290 l3342 w3346 l3349; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T12
    ·
      have l3350 := L7 (-1) (s 0 - q) (by clear * - hs3347; omega) (by clear * - m7 hs3347; omega)
      have l3351 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3347; omega) (by clear * - hs3347; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w3290 l3342 w3346 l3351; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3290 l3342 w3346 l3351; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 p1 p2 p3 p4 p5 g2 g4 g5 w3290 w3291 l3342 l3343 w3346 l3351; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w3290 l3342 w3346 l3351; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 p1 p2 p3 p4 p5 g2 g4 g5 w3290 w3291 l3342 l3343 w3346 l3351; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 p1 p2 p3 p4 p5 g2 g4 g5 w3290 w3291 l3342 l3343 w3346 l3351; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w3290 l3342 w3346 l3351; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3290 l3342 w3346 l3351; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 p0 g8 w3290 l3342 w3345 w3346 l3350 l3351; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T12
    ·
      have l3352 := L8 (-1) (s 0 - q) (by clear * - hs3347; omega) (by clear * - hs3347; omega)
      have l3353 := L8 (-1) (s 0 - q - 1) (by clear * - hs3347; omega) (by clear * - hs3347; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w3345 l3352; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w3345 l3352; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 p1 p2 p3 p4 p5 p0 g2 g4 g5 w3291 l3343 w3345 l3352; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w3345 l3352; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 p1 p2 p3 p4 p5 p0 g2 g4 g5 w3291 l3343 w3345 l3352; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 p1 p2 p3 p4 p5 p0 g2 g4 g5 w3291 l3343 w3345 l3352; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w3345 l3352; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w3345 l3352; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3345 l3352; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T12
  ·
    have l3354 := L6 (0) (s 0 + q) (by clear * - hs3292; omega) (by clear * - hs3292; omega)
    have l3355 := L6 (0) (s 0 + q - 1) (by clear * - hs3292; omega) (by clear * - hs3292; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3290 w3291 l3354 l3355; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3290 w3291 l3354 l3355; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k6 p1 p2 p3 p4 p5 p6 g2 g4 g5 w3290 w3291 l3354 l3355; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w3290 w3291 l3354 l3355; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k6 p1 p2 p3 p4 p5 p6 g2 g4 g5 w3290 w3291 l3354 l3355; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k6 p1 p2 p3 p4 p5 p6 g2 g4 g5 w3290 w3291 l3354 l3355; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w3290 w3291 l3354 l3355; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3290 w3291 l3354 l3355; omega
    have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w3290 w3291 l3354 l3355; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T12
  ·
    have l3356 := L7 (0) (s 0 + q) (by clear * - hs3292; omega) (by clear * - m7 hs3292; omega)
    have l3357 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3292; omega) (by clear * - hs3292; omega)
    have A3358 := loc2t (s 1 + q)
    have w3359 := Wc (s 1) (s 1 + q) (by ring)
    have w3360 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3361 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 p1 p0 g0 g1 hs3292 w3359 A3358; rcases A3358 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3358
    have l3362 := L7 (0) (s 1 + q) (by clear * - hs3361; omega) (by clear * - hs3361; omega)
    have l3363 := L7 (0) (s 1 + q - 1) (by clear * - hs3361; omega) (by clear * - hs3361; omega)
    have A3364 := loc2t (s 6 + q)
    have w3365 := Wc (s 6) (s 6 + q) (by ring)
    have w3366 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3367 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j6 j7 p7 g6 g7 hs3292 hs3361 w3366 A3364; rcases A3364 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3364
    have l3368 := L8 (0) (s 6 + q) (by clear * - hs3367; omega) (by clear * - hs3367; omega)
    have l3369 := L8 (0) (s 6 + q - 1) (by clear * - hs3367; omega) (by clear * - hs3367; omega)
    have A3370 := loc2t (s 3 + q)
    have w3371 := Wc (s 3) (s 3 + q) (by ring)
    have w3372 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3373 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j4 j5 p4 p5 p6 g4 g5 hs3292 hs3361 w3366 l3369 w3371 A3370; rcases A3370 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3370
    have l3374 := L7 (0) (s 3 + q) (by clear * - hs3373; omega) (by clear * - hs3373; omega)
    have l3375 := L7 (0) (s 3 + q - 1) (by clear * - hs3373; omega) (by clear * - hs3373; omega)
    have A3376 := loc2t (s 2 + q)
    have w3377 := Wc (s 2) (s 2 + q) (by ring)
    have w3378 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3379 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 hs3361 hs3373; omega
    clear A3376
    have l3380 := L7 (0) (s 2 + q) (by clear * - hs3379; omega) (by clear * - hs3379; omega)
    have l3381 := L7 (0) (s 2 + q - 1) (by clear * - hs3379; omega) (by clear * - hs3379; omega)
    have A3382 := loc2t (s 7 + q)
    have w3383 := Wc (s 7) (s 7 + q) (by ring)
    have w3384 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j4 j5 p4 p5 p6 g4 g5 hs3292 hs3361 w3366 hs3367 l3369 w3371 l3374 w3383 A3382; rcases A3382 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3385 := L8 (0) (s 0 + q) (by clear * - hs3292; omega) (by clear * - hs3292; omega)
    have l3386 := L8 (0) (s 0 + q - 1) (by clear * - hs3292; omega) (by clear * - hs3292; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w3290 l3385; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w3290 l3385; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3290 l3385; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w3290 l3385; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3290 l3385; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3290 l3385; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w3290 l3385; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w3290 l3385; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g8 w3290 l3385; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T12
theorem sub3387 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3388 := loc2t (s 2 + q)
  have w3389 := Wc (s 2) (s 2 + q) (by ring)
  have w3390 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs3391 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j6 j8 k6 p1 p2 p6 p8 p0 g1 g2 g6 g8 w3389 w3390 A3388; rcases A3388 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3388
  rcases hs3391 with hs3391 | hs3391 | hs3391 | hs3391 | hs3391 | hs3391 | hs3391 | hs3391
  ·
    have l3392 := L3 (0) (s 2 + q) (by clear * - hs3391; omega) (by clear * - hs3391; omega)
    have l3393 := L3 (0) (s 2 + q - 1) (by clear * - hs3391; omega) (by clear * - hs3391; omega)
    have A3394 := loc2t (s 7 + q)
    have w3395 := Wc (s 7) (s 7 + q) (by ring)
    have w3396 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3397 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j3 j7 j8 k3 p1 p2 p3 p8 p0 g0 g1 g7 g8 w3390 hs3391 l3393 w3395 w3396 A3394; rcases A3394 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3394
    have l3398 := L8 (0) (s 7 + q) (by clear * - hs3397; omega) (by clear * - hs3397; omega)
    have l3399 := L8 (0) (s 7 + q - 1) (by clear * - hs3397; omega) (by clear * - hs3397; omega)
    have A3400 := loc2t (s 3 + q)
    have w3401 := Wc (s 3) (s 3 + q) (by ring)
    have w3402 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3403 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m4 m5 m6 m7 j0 j1 j4 j5 j7 p1 p2 p4 p5 p7 p0 g0 g1 g4 g5 g7 w3390 hs3391 l3393 w3396 hs3397 l3399 w3401 A3400; rcases A3400 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3400
    have l3404 := L3 (0) (s 3 + q) (by clear * - hs3403; omega) (by clear * - hs3403; omega)
    have l3405 := L3 (0) (s 3 + q - 1) (by clear * - hs3403; omega) (by clear * - hs3403; omega)
    have A3406 := loc2t (s 0 + q)
    have w3407 := Wc (s 0) (s 0 + q) (by ring)
    have w3408 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m6 m7 j0 j1 k1 p1 p2 g1 w3390 l3393 hs3397 hs3403 w3408 A3406; rcases A3406 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3409 := L4 (0) (s 2 + q) (by clear * - hs3391; omega) (by clear * - m4 hs3391; omega)
    have l3410 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs3391; omega) (by clear * - hs3391; omega)
    have A3411 := loc2t (s 7 + q)
    have w3412 := Wc (s 7) (s 7 + q) (by ring)
    have w3413 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3414 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j7 j8 k3 p1 p2 p3 p8 p0 g0 g1 g7 g8 w3390 hs3391 l3410 w3412 w3413 A3411; rcases A3411 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3411
    have l3415 := L8 (0) (s 7 + q) (by clear * - hs3414; omega) (by clear * - hs3414; omega)
    have l3416 := L8 (0) (s 7 + q - 1) (by clear * - hs3414; omega) (by clear * - hs3414; omega)
    have A3417 := loc2t (s 3 + q)
    have w3418 := Wc (s 3) (s 3 + q) (by ring)
    have w3419 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j4 j5 j7 p1 p2 p4 p5 p7 p0 g0 g1 g4 g5 g7 w3390 hs3391 l3410 w3413 hs3414 l3416 w3418 A3417; rcases A3417 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3420 := L4 (0) (s 2 + q) (by clear * - hs3391; omega) (by clear * - hs3391; omega)
    have l3421 := L4 (0) (s 2 + q - 1) (by clear * - hs3391; omega) (by clear * - hs3391; omega)
    have A3422 := loc2t (s 0 + q)
    have w3423 := Wc (s 0) (s 0 + q) (by ring)
    have w3424 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w3390 hs3391 l3421 w3424 A3422; rcases A3422 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3425 := L5 (0) (s 2 + q) (by clear * - hs3391; omega) (by clear * - m5 hs3391; omega)
    have l3426 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs3391; omega) (by clear * - hs3391; omega)
    have A3427 := loc2t (s 0 + q)
    have w3428 := Wc (s 0) (s 0 + q) (by ring)
    have w3429 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w3390 hs3391 l3426 w3429 A3427; rcases A3427 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3430 := L5 (0) (s 2 + q) (by clear * - hs3391; omega) (by clear * - hs3391; omega)
    have l3431 := L5 (0) (s 2 + q - 1) (by clear * - hs3391; omega) (by clear * - hs3391; omega)
    have A3432 := loc2t (s 0 + q)
    have w3433 := Wc (s 0) (s 0 + q) (by ring)
    have w3434 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 k3 p1 p2 p3 p4 p5 g1 g2 g4 g5 w3390 hs3391 l3431 w3434 A3432; rcases A3432 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3435 := L6 (0) (s 2 + q) (by clear * - hs3391; omega) (by clear * - hs3391; omega)
    have l3436 := L6 (0) (s 2 + q - 1) (by clear * - hs3391; omega) (by clear * - hs3391; omega)
    have A3437 := loc2t (s 0 + q)
    have w3438 := Wc (s 0) (s 0 + q) (by ring)
    have w3439 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3440 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m7 j0 j1 j2 j3 j4 j5 j6 k3 k6 p1 p2 p3 p4 p5 p6 g1 g2 g4 g5 w3389 w3390 hs3391 l3435 l3436 w3438 w3439 A3437; rcases A3437 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3437
    have l3441 := L6 (0) (s 0 + q) (by clear * - hs3440; omega) (by clear * - m0 m1 hs3391; omega)
    have l3442 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3440; omega) (by clear * - hs3440; omega)
    have A3443 := loc2t (s 1 + q)
    have w3444 := Wc (s 1) (s 1 + q) (by ring)
    have w3445 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3446 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 hs3391 hs3440; omega
    clear A3443
    have l3447 := L6 (0) (s 1 + q) (by clear * - hs3446; omega) (by clear * - hs3446; omega)
    have l3448 := L6 (0) (s 1 + q - 1) (by clear * - hs3446; omega) (by clear * - hs3446; omega)
    have A3449 := loc2t (s 3 + q)
    have w3450 := Wc (s 3) (s 3 + q) (by ring)
    have w3451 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3452 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m2 m3 m4 m5 j0 j1 j4 j5 j6 j8 k6 p1 p2 p4 p5 p6 p8 p0 g1 g4 g5 g8 w3390 hs3391 l3436 hs3440 hs3446 w3450 A3449; rcases A3449 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3449
    have l3453 := L6 (0) (s 3 + q) (by clear * - hs3452; omega) (by clear * - hs3452; omega)
    have l3454 := L6 (0) (s 3 + q - 1) (by clear * - hs3452; omega) (by clear * - hs3452; omega)
    have A3455 := loc2t (s 4 + q)
    have w3456 := Wc (s 4) (s 4 + q) (by ring)
    have w3457 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3458 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m7 j0 j1 j5 j6 j8 k6 p1 p2 p5 p6 p8 p0 g1 g5 g8 w3390 l3436 hs3440 hs3446 w3456 A3455; rcases A3455 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3455
    have l3459 := L6 (0) (s 4 + q) (by clear * - hs3458; omega) (by clear * - hs3458; omega)
    have l3460 := L6 (0) (s 4 + q - 1) (by clear * - hs3458; omega) (by clear * - hs3458; omega)
    have A3461 := loc2t (s 5 + q)
    have w3462 := Wc (s 5) (s 5 + q) (by ring)
    have w3463 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m7 j0 j1 j4 j5 j6 j8 k6 p1 p2 p4 p5 p6 p8 p0 g1 g4 g5 g8 w3390 l3436 hs3440 hs3446 w3450 l3453 w3462 w3463 A3461; rcases A3461 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3464 := L7 (0) (s 2 + q) (by clear * - hs3391; omega) (by clear * - m7 hs3391; omega)
    have l3465 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs3391; omega) (by clear * - hs3391; omega)
    have A3466 := loc2t (s 3 + q)
    have w3467 := Wc (s 3) (s 3 + q) (by ring)
    have w3468 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3469 : s 3 + q = (s 0 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j4 j5 j6 j8 k6 p1 p2 p3 p4 p5 p6 p8 p0 g1 g4 g5 g8 w3389 w3390 hs3391 l3464 l3465 w3467 w3468 A3466; rcases A3466 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3466
    have l3470 := L0 (1) (s 3 + q) (by clear * - hs3469; omega) (by clear * - m0 hs3469; omega)
    have l3471 := L8 (0) (s 3 + q - 1) (by clear * - m8 hlast hs3469; omega) (by clear * - hs3469; omega)
    have A3472 := loc2t (s 0 + q)
    have w3473 := Wc (s 0) (s 0 + q) (by ring)
    have w3474 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 j6 j8 k3 k6 p1 p2 p3 p4 p5 p6 p8 p0 g1 g4 g5 g8 w3389 w3390 l3464 l3465 hs3469 w3473 w3474 A3472; rcases A3472 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3475 := L0 (1) (s 2 + q) (by clear * - hs3391; omega) (by clear * - hs3391; omega)
    have l3476 := L0 (1) (s 2 + q - 1) (by clear * - hs3391; omega) (by clear * - hs3391; omega)
    have A3477 := loc2t (s 7 + q)
    have w3478 := Wc (s 7) (s 7 + q) (by ring)
    have w3479 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j8 p1 p8 p0 g0 g1 g8 hs3391 w3478 A3477; rcases A3477 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3480 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3481 := loc2t (s 0 + q)
  have w3482 := Wc (s 0) (s 0 + q) (by ring)
  have w3483 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3484 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g7 g8 w3482 w3483 A3481; rcases A3481 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3481
  rcases hs3484 with hs3484 | hs3484
  ·
    have l3485 := L3 (0) (s 0 + q) (by clear * - hs3484; omega) (by clear * - m3 hs3484; omega)
    have l3486 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3484; omega) (by clear * - hs3484; omega)
    have A3487 := loc2t (s 3 + q)
    have w3488 := Wc (s 3) (s 3 + q) (by ring)
    have w3489 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3490 : s 3 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j4 j5 j6 j7 j8 k6 p3 p4 p5 p6 p7 p8 p0 g4 g5 g7 g8 w3482 w3483 hs3484 l3485 l3486 w3488 w3489 A3487; rcases A3487 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3487
    have l3491 := L6 (0) (s 3 + q) (by clear * - hs3490; omega) (by clear * - m6 hs3490; omega)
    have l3492 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs3490; omega) (by clear * - hs3490; omega)
    have A3493 := loc2t (s 1 + q)
    have w3494 := Wc (s 1) (s 1 + q) (by ring)
    have w3495 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3496 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m6 m7 m8 hlast j1 j4 j5 p1 p4 p5 g1 g4 g5 w3482 hs3484 l3485 hs3490 w3494 A3493; rcases A3493 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3493
    have l3497 := L3 (0) (s 1 + q) (by clear * - hs3496; omega) (by clear * - hs3496; omega)
    have l3498 := L3 (0) (s 1 + q - 1) (by clear * - hs3496; omega) (by clear * - hs3496; omega)
    have A3499 := loc2t (s 2 + q)
    have w3500 := Wc (s 2) (s 2 + q) (by ring)
    have w3501 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3502 : s 2 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m4 m6 m7 m8 hlast j1 j4 j5 p1 p2 p3 p4 p5 g1 g4 g5 w3482 l3485 w3489 hs3490 l3492 hs3496 w3500 w3501 A3499; rcases A3499 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3499
    have l3503 := L4 (0) (s 2 + q) (by clear * - hs3502; omega) (by clear * - m4 hs3502; omega)
    have l3504 := L3 (0) (s 2 + q - 1) (by clear * - m1 hs3496; omega) (by clear * - hs3502; omega)
    have A3505 := loc2t (s 6 + q)
    have w3506 := Wc (s 6) (s 6 + q) (by ring)
    have w3507 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m4 m5 m6 m7 m8 hlast j0 j3 j4 j5 k3 p3 p4 p5 p6 g4 g5 w3483 hs3484 l3486 w3488 w3489 hs3490 l3491 l3492 hs3496 w3506 w3507 A3505; rcases A3505 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3508 := L6 (0) (s 0 + q) (by clear * - hs3484; omega) (by clear * - m6 hs3484; omega)
    have l3509 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3484; omega) (by clear * - hs3484; omega)
    have A3510 := loc2t (s 1 + q)
    have w3511 := Wc (s 1) (s 1 + q) (by ring)
    have w3512 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3513 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j7 j8 p1 p7 p8 g1 g7 g8 w3482 hs3484 l3508 w3511 A3510; rcases A3510 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3510
    have l3514 := L6 (0) (s 1 + q) (by clear * - hs3513; omega) (by clear * - hs3513; omega)
    have l3515 := L6 (0) (s 1 + q - 1) (by clear * - hs3513; omega) (by clear * - hs3513; omega)
    have A3516 := loc2t (s 6 + q)
    have w3517 := Wc (s 6) (s 6 + q) (by ring)
    have w3518 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j7 j8 p6 p7 p8 p0 g7 g8 w3483 hs3484 l3509 hs3513 w3517 w3518 A3516; rcases A3516 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3519 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3520 := loc2t (s 6 + q)
  have w3521 := Wc (s 6) (s 6 + q) (by ring)
  have w3522 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs3523 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 j6 j7 j8 k3 p1 p3 p4 p5 p6 p7 p8 p0 g0 g1 g4 g5 g6 g7 g8 w3521 w3522 A3520; rcases A3520 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3520
  rcases hs3523 with hs3523 | hs3523
  ·
    have l3524 := L7 (0) (s 6 + q) (by clear * - hs3523; omega) (by clear * - hs3523; omega)
    have l3525 := L7 (0) (s 6 + q - 1) (by clear * - hs3523; omega) (by clear * - hs3523; omega)
    have A3526 := loc2t (s 3 + q)
    have w3527 := Wc (s 3) (s 3 + q) (by ring)
    have w3528 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3529 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m8 hlast j4 j5 j6 p4 p5 p6 g4 g5 g6 w3521 hs3523 l3524 w3527 A3526; rcases A3526 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3526
    have l3530 := L3 (0) (s 3 + q) (by clear * - hs3529; omega) (by clear * - hs3529; omega)
    have l3531 := L3 (0) (s 3 + q - 1) (by clear * - hs3529; omega) (by clear * - hs3529; omega)
    have A3532 := loc2t (s 0 + q)
    have w3533 := Wc (s 0) (s 0 + q) (by ring)
    have w3534 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m6 m8 hlast j0 j4 j5 j6 j8 k8 p4 p5 p6 p8 p0 g4 g5 g6 w3521 hs3523 l3524 hs3529 w3533 w3534 A3532; rcases A3532 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3535 := L2 (1) (s 6 + q) (by clear * - hs3523; omega) (by clear * - hs3523; omega)
    have l3536 := L2 (1) (s 6 + q - 1) (by clear * - hs3523; omega) (by clear * - hs3523; omega)
    have A3537 := loc2t (s 0 + q)
    have w3538 := Wc (s 0) (s 0 + q) (by ring)
    have w3539 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m6 m7 m8 hlast j0 j3 j4 j5 j6 j7 j8 k3 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w3521 hs3523 l3535 w3538 A3537; rcases A3537 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3540 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3541 := loc2t (s 0 + q)
  have w3542 := Wc (s 0) (s 0 + q) (by ring)
  have w3543 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3544 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g6 g8 w3542 w3543 A3541; rcases A3541 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3541
  rcases hs3544 with hs3544 | hs3544
  ·
    have l3545 := L3 (0) (s 0 + q) (by clear * - hs3544; omega) (by clear * - m3 hs3544; omega)
    have l3546 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3544; omega) (by clear * - hs3544; omega)
    have A3547 := loc2t (s 3 + q)
    have w3548 := Wc (s 3) (s 3 + q) (by ring)
    have w3549 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3550 : s 3 + q = (s 7 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j4 j5 j6 j7 j8 k7 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g8 w3542 w3543 hs3544 l3545 l3546 w3548 w3549 A3547; rcases A3547 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3547
    have l3551 := L7 (0) (s 3 + q) (by clear * - hs3550; omega) (by clear * - m7 hs3550; omega)
    have l3552 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs3550; omega) (by clear * - hs3550; omega)
    have A3553 := loc2t (s 1 + q)
    have w3554 := Wc (s 1) (s 1 + q) (by ring)
    have w3555 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3556 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m7 m8 hlast j1 j4 j5 j6 p1 p4 p5 p6 g1 g4 g5 g6 w3542 hs3544 l3545 hs3550 w3554 A3553; rcases A3553 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3553
    have l3557 := L3 (0) (s 1 + q) (by clear * - hs3556; omega) (by clear * - hs3556; omega)
    have l3558 := L3 (0) (s 1 + q - 1) (by clear * - hs3556; omega) (by clear * - hs3556; omega)
    have A3559 := loc2t (s 2 + q)
    have w3560 := Wc (s 2) (s 2 + q) (by ring)
    have w3561 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m7 m8 hlast j1 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g4 g5 g6 w3542 l3545 w3549 hs3550 l3552 w3560 w3561 A3559; rcases A3559 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3562 := L7 (0) (s 0 + q) (by clear * - hs3544; omega) (by clear * - m7 hs3544; omega)
    have l3563 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3544; omega) (by clear * - hs3544; omega)
    have A3564 := loc2t (s 1 + q)
    have w3565 := Wc (s 1) (s 1 + q) (by ring)
    have w3566 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3567 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j7 j8 k7 p1 p7 p8 g1 g8 w3543 hs3544 l3563 w3565 A3564; rcases A3564 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3564
    have l3568 := L7 (0) (s 1 + q) (by clear * - hs3567; omega) (by clear * - hs3567; omega)
    have l3569 := L7 (0) (s 1 + q - 1) (by clear * - hs3567; omega) (by clear * - hs3567; omega)
    have A3570 := loc2t (s 3 + q)
    have w3571 := Wc (s 3) (s 3 + q) (by ring)
    have w3572 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3573 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j1 j4 j5 j6 j7 k7 p1 p4 p5 p6 p7 p0 g1 g4 g5 g6 hs3544 w3565 hs3567 l3568 w3571 A3570; rcases A3570 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3570
    have l3574 := L7 (0) (s 3 + q) (by clear * - hs3573; omega) (by clear * - hs3573; omega)
    have l3575 := L7 (0) (s 3 + q - 1) (by clear * - hs3573; omega) (by clear * - hs3573; omega)
    have A3576 := loc2t (s 2 + q)
    have w3577 := Wc (s 2) (s 2 + q) (by ring)
    have w3578 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3579 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 hs3567 hs3573; omega
    clear A3576
    have l3580 := L7 (0) (s 2 + q) (by clear * - hs3579; omega) (by clear * - hs3579; omega)
    have l3581 := L7 (0) (s 2 + q - 1) (by clear * - hs3579; omega) (by clear * - hs3579; omega)
    have A3582 := loc2t (s 4 + q)
    have w3583 := Wc (s 4) (s 4 + q) (by ring)
    have w3584 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3585 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j1 j5 j6 j7 k7 p1 p5 p6 p7 p0 g1 g5 g6 hs3544 w3565 hs3567 l3568 w3583 A3582; rcases A3582 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3582
    have l3586 := L7 (0) (s 4 + q) (by clear * - hs3585; omega) (by clear * - hs3585; omega)
    have l3587 := L7 (0) (s 4 + q - 1) (by clear * - hs3585; omega) (by clear * - hs3585; omega)
    have A3588 := loc2t (s 5 + q)
    have w3589 := Wc (s 5) (s 5 + q) (by ring)
    have w3590 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j1 j4 j5 j6 j7 k7 p1 p4 p5 p6 p7 p0 g1 g4 g5 g6 hs3544 w3565 hs3567 l3568 w3571 l3574 w3589 A3588; rcases A3588 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3591 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3592 := loc2t (s 0 + q)
  have w3593 := Wc (s 0) (s 0 + q) (by ring)
  have w3594 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3595 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g6 g7 w3593 w3594 A3592; rcases A3592 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3592
  have l3596 := L3 (0) (s 0 + q) (by clear * - hs3595; omega) (by clear * - m3 hs3595; omega)
  have l3597 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3595; omega) (by clear * - hs3595; omega)
  have A3598 := loc2t (s 1 + q)
  have w3599 := Wc (s 1) (s 1 + q) (by ring)
  have w3600 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs3601 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 j0 j1 j4 j5 j6 j7 j8 k8 p1 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g7 w3593 hs3595 l3596 w3599 A3598; rcases A3598 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3598
  have l3602 := L3 (0) (s 1 + q) (by clear * - hs3601; omega) (by clear * - hs3601; omega)
  have l3603 := L3 (0) (s 1 + q - 1) (by clear * - hs3601; omega) (by clear * - hs3601; omega)
  have A3604 := loc2t (s 2 + q)
  have w3605 := Wc (s 2) (s 2 + q) (by ring)
  have w3606 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs3607 : s 2 + q = (s 4 + 0 * K) := by clear * - m1 m2 m4 m5 m6 m7 m8 hlast j0 j1 j4 j5 j6 j7 j8 k8 p1 p2 p4 p5 p6 p7 p8 p0 g1 g4 g5 g6 g7 w3593 w3594 hs3595 l3596 l3597 hs3601 w3605 w3606 A3604; rcases A3604 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3604
  have l3608 := L4 (0) (s 2 + q) (by clear * - hs3607; omega) (by clear * - m4 hs3607; omega)
  have l3609 := L3 (0) (s 2 + q - 1) (by clear * - m1 hs3601; omega) (by clear * - hs3607; omega)
  have A3610 := loc2t (s 3 + q)
  have w3611 := Wc (s 3) (s 3 + q) (by ring)
  have w3612 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - hq1 m2 j0 j4 j5 j6 j7 j8 k8 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 w3593 hs3595 l3596 hs3601 hs3607 w3611 A3610; rcases A3610 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3613 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3614 := loc2t (s 0 + q)
  have w3615 := Wc (s 0) (s 0 + q) (by ring)
  have w3616 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3617 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hA m0 m1 m2 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g4 g5 g6 g7 g8 w3615 w3616 A3614; rcases A3614 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3614
  have l3618 := L3 (0) (s 0 + q) (by clear * - hs3617; omega) (by clear * - m3 hs3617; omega)
  have l3619 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3617; omega) (by clear * - hs3617; omega)
  have A3620 := loc2t (s 1 + q)
  have w3621 := Wc (s 1) (s 1 + q) (by ring)
  have w3622 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs3623 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 j1 j4 j5 j6 j7 j8 p1 p4 p5 p6 p7 p8 g1 g4 g5 g6 g7 g8 w3615 hs3617 l3618 w3621 A3620; rcases A3620 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3620
  have l3624 := L3 (0) (s 1 + q) (by clear * - hs3623; omega) (by clear * - hs3623; omega)
  have l3625 := L3 (0) (s 1 + q - 1) (by clear * - hs3623; omega) (by clear * - hs3623; omega)
  have A3626 := loc2t (s 2 + q)
  have w3627 := Wc (s 2) (s 2 + q) (by ring)
  have w3628 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - m0 m1 m2 m4 m5 m6 m7 m8 hlast j4 j5 j6 j7 j8 p2 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w3616 l3619 w3621 hs3623 l3624 w3627 w3628 A3626; rcases A3626 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
