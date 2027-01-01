import Collatz.Community.Ledger.J10CycleWordsLoc3

/-!
# `J = 10` cycle words: generated case analysis, part 13

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+--+-+--+, -+--+-+-+- of the labels `(v 0, …, v 9)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J10CycleWords

set_option maxHeartbeats 4000000

theorem sub1010355 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1010323 : s 0 + q = (s 2 + 0 * K))
    (hs1010335 : s 2 - q = (s 0 + 0 * K))
    (hs1010342 : s 9 + q = (s 1 + 1 * K))
    (hs1010352 : s 1 - q = (s 9 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1010321 := Wc (s 0) (s 0 + q) (by ring)
  have w1010322 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1010329 := L2 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m2 hs1010323; omega)
  have l1010330 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1010323; omega) (by clear * - hs1010323; omega)
  have w1010333 := Wc (s 2 - q) (s 2) (by ring)
  have w1010334 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1010336 := L0 (0) (s 2 - q) (by clear * - hs1010323; omega) (by clear * - m0 hs1010323; omega)
  have l1010337 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1010323; omega) (by clear * - hs1010323; omega)
  have w1010340 := Wc (s 9) (s 9 + q) (by ring)
  have w1010341 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1010346 := L1 (1) (s 9 + q) (by clear * - hs1010342; omega) (by clear * - m1 hs1010342; omega)
  have l1010347 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1010342; omega) (by clear * - hs1010342; omega)
  have w1010350 := Wc (s 1 - q) (s 1) (by ring)
  have w1010351 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l1010353 := L9 (-1) (s 1 - q) (by clear * - hs1010342; omega) (by clear * - m1 hs1010323; omega)
  have l1010354 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1010342; omega) (by clear * - hs1010342; omega)
  have A1010356 := loc2t (s 6 + q)
  have w1010357 := Wc (s 6) (s 6 + q) (by ring)
  have w1010358 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1010359 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010356 (by clear * - hq1 hq2; omega) (by clear * - m6 m7 m8 hs1010342; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w1010358 hR; omega); (next => clear * - j6 g6 w1010358 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w1010357 w1010358 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1010357 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p0 g1 g6 w1010322 l1010330 w1010357 w1010358 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1010341 l1010347 w1010357 hR; omega)
  clear A1010356
  rcases hs1010359 with hs1010359 | hs1010359 | hs1010359
  ·
    have l1010360 := L7 (0) (s 6 + q) (by clear * - hs1010359; omega) (by clear * - hs1010359; omega)
    have l1010361 := L7 (0) (s 6 + q - 1) (by clear * - hs1010359; omega) (by clear * - hs1010359; omega)
    have A1010362 := loc2t (s 1 + q)
    have w1010363 := Wc (s 1) (s 1 + q) (by ring)
    have w1010364 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1010365 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010362 (by clear * - hA m1 m2 m3 m4 m5 m8 hs1010342 hs1010359; omega) (by clear * - m1 m2 m3 m4 m5 hs1010359; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j8 p1 p8 p9 g6 g8 w1010341 l1010347 w1010358 l1010361 w1010364 hR; omega); (next => clear * - j1 j6 g1 g6 w1010358 l1010361 w1010363 w1010364 hR; omega); (next => clear * - hR; omega)
    clear A1010362
    have l1010366 := L7 (0) (s 1 + q) (by clear * - hs1010365; omega) (by clear * - hs1010365; omega)
    have l1010367 := L7 (0) (s 1 + q - 1) (by clear * - hs1010365; omega) (by clear * - hs1010365; omega)
    have A1010368 := loc2t (s 2 + q)
    have w1010369 := Wc (s 2) (s 2 + q) (by ring)
    have w1010370 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1010371 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs1010359 hs1010365; omega
    clear A1010368
    have l1010372 := L7 (0) (s 2 + q) (by clear * - hs1010371; omega) (by clear * - hs1010371; omega)
    have l1010373 := L7 (0) (s 2 + q - 1) (by clear * - hs1010371; omega) (by clear * - hs1010371; omega)
    have A1010374 := loc2t (s 3 + q)
    have w1010375 := Wc (s 3) (s 3 + q) (by ring)
    have w1010376 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010374 (by clear * - m1 m2 hs1010365; omega) (by clear * - m3 m4 m5 hs1010359; omega); clear * - j1 j3 p1 p3 g1 g3 w1010321 l1010329 w1010363 l1010366 w1010375 hR; omega)
  ·
    have l1010377 := L9 (0) (s 6 + q) (by clear * - hs1010359; omega) (by clear * - m1 hs1010323 hs1010342 hs1010359; omega)
    have l1010378 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1010359; omega) (by clear * - hs1010359; omega)
    have A1010379 := loc2t (s 4 + q)
    have w1010380 := Wc (s 4) (s 4 + q) (by ring)
    have w1010381 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1010382 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010379 (by clear * - hA m2 m3 m6 m7 m8 m9 hlast hs1010323 hs1010359; omega) (by clear * - m4 m5 hs1010359; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j3 p3 p4 p0 g0 g3 w1010321 l1010329 w1010357 l1010377 w1010381 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w1010321 l1010329 w1010357 l1010377 w1010381 hR; omega); (next => clear * - j3 j8 p3 p4 p8 p9 g3 g8 w1010321 l1010329 w1010341 l1010347 w1010381 hR; omega); (next => clear * - j3 j8 p3 p4 p8 p9 g3 g8 w1010321 l1010329 w1010341 l1010347 w1010381 hR; omega); (next => clear * - hR; omega)
    clear A1010379
    have l1010383 := L8 (0) (s 4 + q) (by clear * - hs1010382; omega) (by clear * - hs1010382; omega)
    have l1010384 := L8 (0) (s 4 + q - 1) (by clear * - hs1010382; omega) (by clear * - hs1010382; omega)
    have A1010385 := loc2t (s 1 + q)
    have w1010386 := Wc (s 1) (s 1 + q) (by ring)
    have w1010387 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1010388 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010385 (by clear * - hA m1 m2 m3 hs1010342 hs1010359 hs1010382; omega) (by clear * - m1 m2 m3 hs1010382; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j7 j8 p1 p7 p8 p9 g7 g8 w1010341 l1010347 w1010387 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w1010386 w1010387 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1010321 l1010329 w1010381 l1010384 w1010386 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1010321 l1010329 w1010381 l1010384 w1010386 hR; omega)
    clear A1010385
    have l1010389 := L7 (0) (s 1 + q) (by clear * - hs1010388; omega) (by clear * - hs1010388; omega)
    have l1010390 := L7 (0) (s 1 + q - 1) (by clear * - hs1010388; omega) (by clear * - hs1010388; omega)
    have A1010391 := loc2t (s 5 + q)
    have w1010392 := Wc (s 5) (s 5 + q) (by ring)
    have w1010393 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1010394 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by clear * - m4 m5 hs1010359 hs1010382; omega
    clear A1010391
    have l1010395 := L8 (0) (s 5 + q) (by clear * - hs1010394; omega) (by clear * - hs1010394; omega)
    have l1010396 := L8 (0) (s 5 + q - 1) (by clear * - hs1010394; omega) (by clear * - hs1010394; omega)
    have A1010397 := loc2t (s 7 + q)
    have w1010398 := Wc (s 7) (s 7 + q) (by ring)
    have w1010399 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1010400 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) ∨ s 7 + q = (s 0 + 1 * K) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010397 (by clear * - m6 hs1010359; omega) (by clear * - hs1010352 hs1010388 hs1010394; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p1 g1 g7 w1010386 l1010389 w1010399 hR; omega)
    clear A1010397
    rcases hs1010400 with hs1010400 | hs1010400
    ·
      have l1010401 := L9 (0) (s 7 + q) (by clear * - hs1010400; omega) (by clear * - hs1010400; omega)
      have l1010402 := L9 (0) (s 7 + q - 1) (by clear * - hs1010400; omega) (by clear * - hs1010400; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1010387 l1010390 w1010398 l1010401; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1010386 w1010387 l1010389 l1010390; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w1010387 l1010390 w1010398 l1010401; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w1010387 l1010390 w1010398 l1010401; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w1010380 w1010381 l1010383 l1010384; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1010387 l1010390 w1010398 l1010401; omega
      have e6 : v 6 = 2 := by clear * - j1 j3 j5 j6 j7 p1 p3 p4 p5 p6 p7 p9 p0 g1 g3 g5 g7 w1010321 w1010322 l1010329 l1010330 w1010341 l1010347 w1010357 w1010358 l1010377 l1010378 w1010380 w1010381 l1010383 l1010384 w1010387 l1010390 w1010398 l1010401; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w1010387 l1010390 w1010398 l1010401; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1010387 l1010390 w1010398 l1010401; omega
      have e9 : v 9 = 1 := by clear * - j9 p1 g9 w1010341 l1010347 w1010387 l1010390 w1010398 l1010401; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
    ·
      have l1010403 := L0 (1) (s 7 + q) (by clear * - hs1010400; omega) (by clear * - hs1010342 hs1010388 hs1010394; omega)
      have l1010404 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs1010400; omega) (by clear * - hs1010400; omega)
      have A1010405 := loc2t (s 8 + q)
      have w1010406 := Wc (s 8) (s 8 + q) (by ring)
      have w1010407 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1010408 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by clear * - hA m2 m3 m4 hs1010323 hs1010342 hs1010388 hs1010394; omega
      clear A1010405
      have l1010409 := L0 (1) (s 8 + q) (by clear * - hs1010408; omega) (by clear * - hs1010408; omega)
      have l1010410 := L0 (1) (s 8 + q - 1) (by clear * - hs1010408; omega) (by clear * - hs1010408; omega)
      have A1010411 := loc2u (s 0 - q)
      have w1010412 := Wc (s 0 - q) (s 0) (by ring)
      have w1010413 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      have hs1010414 : s 0 - q = (s 7 - 1 * K) := by clear * - hs1010400; omega
      clear A1010411
      have l1010415 := L7 (-1) (s 0 - q) (by clear * - hs1010400; omega) (by clear * - hs1010408; omega)
      have l1010416 := L6 (-1) (s 0 - q - 1) (by clear * - m9 hlast hs1010359; omega) (by clear * - hs1010400; omega)
      have A1010417 := loc2u (s 3 - q)
      have w1010418 := Wc (s 3 - q) (s 3) (by ring)
      have w1010419 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs1010420 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - hA m1 m2 m3 m4 hs1010323 hs1010342 hs1010394; omega
      clear A1010417
      have l1010421 := L0 (0) (s 3 - q) (by clear * - hs1010420; omega) (by clear * - hs1010420; omega)
      have l1010422 := L0 (0) (s 3 - q - 1) (by clear * - hs1010420; omega) (by clear * - hs1010420; omega)
      have A1010423 := loc2u (s 4 - q)
      have w1010424 := Wc (s 4 - q) (s 4) (by ring)
      have w1010425 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs1010426 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by clear * - hA m3 m4 m9 hlast hs1010342 hs1010394 hs1010420; omega
      clear A1010423
      have l1010427 := L0 (0) (s 4 - q) (by clear * - hs1010426; omega) (by clear * - hs1010426; omega)
      have l1010428 := L0 (0) (s 4 - q - 1) (by clear * - hs1010426; omega) (by clear * - hs1010426; omega)
      have A1010429 := loc2u (s 5 - q)
      have w1010430 := Wc (s 5 - q) (s 5) (by ring)
      have w1010431 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs1010432 : ((s 0 + 0 * K) < s 5 - q ∧ s 5 - q < (s 1 + 0 * K)) := by clear * - hA m1 m2 m3 m4 hs1010323 hs1010342 hs1010394; omega
      clear A1010429
      have l1010433 := L0 (0) (s 5 - q) (by clear * - hs1010432; omega) (by clear * - hs1010432; omega)
      have l1010434 := L0 (0) (s 5 - q - 1) (by clear * - hs1010432; omega) (by clear * - hs1010432; omega)
      have A1010435 := loc2u (s 6 - q)
      have w1010436 := Wc (s 6 - q) (s 6) (by ring)
      have w1010437 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010435 (by clear * - m3 m4 m5 hs1010420; omega) (by clear * - m6 hs1010388; omega); clear * - j1 j7 p1 p7 g1 g7 w1010386 l1010389 w1010436 hR; omega)
  ·
    have l1010438 := L9 (0) (s 6 + q) (by clear * - hs1010359; omega) (by clear * - hs1010359; omega)
    have l1010439 := L9 (0) (s 6 + q - 1) (by clear * - hs1010359; omega) (by clear * - hs1010359; omega)
    have A1010440 := loc2t (s 4 + q)
    have w1010441 := Wc (s 4) (s 4 + q) (by ring)
    have w1010442 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1010443 : s 4 + q = (s 9 + 0 * K) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010440 (by clear * - hA m2 m3 m6 m7 m8 hs1010323 hs1010359; omega) (by clear * - m4 m5 hs1010359; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 p3 p4 p0 g0 g3 w1010321 l1010329 w1010357 l1010438 w1010442 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w1010321 l1010329 w1010357 l1010438 w1010442 hR; omega); (next => clear * - j0 j3 j5 p3 p4 p5 p6 p0 g0 g3 g5 w1010321 l1010329 w1010358 l1010439 w1010441 w1010442 hR; omega); (next => clear * - j0 j3 j6 j7 k7 p3 p4 p7 p0 g3 g6 w1010321 l1010329 w1010358 l1010439 w1010442 hR; omega); (next => clear * - j0 j3 j5 p3 p4 p5 p6 p0 g0 g3 g5 w1010321 l1010329 w1010358 l1010439 w1010441 w1010442 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w1010321 l1010329 w1010442 hR; omega)
    clear A1010440
    have l1010444 := L9 (0) (s 4 + q) (by clear * - hs1010443; omega) (by clear * - m4 m5 hs1010359; omega)
    have l1010445 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs1010443; omega) (by clear * - hs1010443; omega)
    have A1010446 := loc2t (s 1 + q)
    have w1010447 := Wc (s 1) (s 1 + q) (by ring)
    have w1010448 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1010449 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010446 (by clear * - hA m2 m3 hs1010323 hs1010342 hs1010359 hs1010443; omega) (by clear * - hq1 hs1010342; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j6 p0 g1 g6 w1010322 l1010330 w1010358 l1010439 w1010448 hR; omega); (next => clear * - j1 j6 p0 g1 g6 w1010322 l1010330 w1010358 l1010439 w1010448 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1010321 l1010329 w1010442 l1010445 w1010447 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1010321 l1010329 w1010442 l1010445 w1010447 hR; omega)
    clear A1010446
    have l1010450 := L7 (0) (s 1 + q) (by clear * - hs1010449; omega) (by clear * - hs1010449; omega)
    have l1010451 := L7 (0) (s 1 + q - 1) (by clear * - hs1010449; omega) (by clear * - hs1010449; omega)
    have A1010452 := loc2t (s 5 + q)
    have w1010453 := Wc (s 5) (s 5 + q) (by ring)
    have w1010454 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1010455 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m4 m5 hs1010359 hs1010443; omega
    clear A1010452
    have l1010456 := L9 (0) (s 5 + q) (by clear * - hs1010455; omega) (by clear * - hs1010455; omega)
    have l1010457 := L9 (0) (s 5 + q - 1) (by clear * - hs1010455; omega) (by clear * - hs1010455; omega)
    have A1010458 := loc2t (s 7 + q)
    have w1010459 := Wc (s 7) (s 7 + q) (by ring)
    have w1010460 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1010461 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) ∨ s 7 + q = (s 0 + 1 * K) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010458 (by clear * - m5 m6 hs1010455; omega) (by clear * - hq1 hs1010449; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p7 p0 g1 g6 w1010322 l1010330 w1010358 l1010439 w1010460 hR; omega)
    clear A1010458
    rcases hs1010461 with hs1010461 | hs1010461
    ·
      have l1010462 := L9 (0) (s 7 + q) (by clear * - hs1010461; omega) (by clear * - hs1010461; omega)
      have l1010463 := L9 (0) (s 7 + q - 1) (by clear * - hs1010461; omega) (by clear * - hs1010461; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1010448 l1010451 w1010459 l1010462; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1010447 w1010448 l1010450 l1010451; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w1010448 l1010451 w1010459 l1010462; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w1010448 l1010451 w1010459 l1010462; omega
      have e4 : v 4 = 2 := by clear * - j1 j3 j4 j5 p1 p3 p4 p5 p6 p9 p0 g1 g3 g5 w1010321 w1010322 l1010329 l1010330 w1010341 l1010347 w1010358 l1010439 w1010441 w1010442 l1010444 l1010445 w1010448 l1010451 w1010459 l1010462; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1010448 l1010451 w1010459 l1010462; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w1010357 w1010358 l1010438 l1010439; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w1010448 l1010451 w1010459 l1010462; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1010448 l1010451 w1010459 l1010462; omega
      have e9 : v 9 = 1 := by clear * - j9 p1 g9 w1010341 l1010347 w1010448 l1010451 w1010459 l1010462; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have l1010464 := L0 (1) (s 7 + q) (by clear * - hs1010461; omega) (by clear * - m8 hs1010342 hs1010449; omega)
      have l1010465 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs1010461; omega) (by clear * - hs1010461; omega)
      have A1010466 := loc2t (s 8 + q)
      have w1010467 := Wc (s 8) (s 8 + q) (by ring)
      have w1010468 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1010469 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by clear * - hA m2 m3 m8 hs1010323 hs1010342 hs1010443 hs1010449; omega
      clear A1010466
      have l1010470 := L0 (1) (s 8 + q) (by clear * - hs1010469; omega) (by clear * - hs1010469; omega)
      have l1010471 := L0 (1) (s 8 + q - 1) (by clear * - hs1010469; omega) (by clear * - hs1010469; omega)
      have A1010472 := loc2u (s 0 - q)
      have w1010473 := Wc (s 0 - q) (s 0) (by ring)
      have w1010474 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      have hs1010475 : s 0 - q = (s 7 - 1 * K) := by clear * - hs1010461; omega
      clear A1010472
      have l1010476 := L7 (-1) (s 0 - q) (by clear * - hs1010475; omega) (by clear * - hs1010469; omega)
      have l1010477 := L6 (-1) (s 0 - q - 1) (by clear * - hs1010359; omega) (by clear * - hs1010475; omega)
      have A1010478 := loc2u (s 3 - q)
      have w1010479 := Wc (s 3 - q) (s 3) (by ring)
      have w1010480 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs1010481 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - m2 m3 m4 m5 m6 hs1010323 hs1010449; omega
      clear A1010478
      have l1010482 := L0 (0) (s 3 - q) (by clear * - hs1010481; omega) (by clear * - hs1010481; omega)
      have l1010483 := L0 (0) (s 3 - q - 1) (by clear * - hs1010481; omega) (by clear * - hs1010481; omega)
      have A1010484 := loc2u (s 4 - q)
      have w1010485 := Wc (s 4 - q) (s 4) (by ring)
      have w1010486 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010484 (by clear * - m3 hs1010481; omega) (by clear * - m4 m5 m6 hs1010449; omega); clear * - j1 j5 p1 p5 p6 p0 g1 g5 w1010322 l1010330 w1010358 l1010439 w1010485 hR; omega)

theorem sub1010348 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1010323 : s 0 + q = (s 2 + 0 * K))
    (hs1010335 : s 2 - q = (s 0 + 0 * K))
    (hs1010342 : s 9 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1010321 := Wc (s 0) (s 0 + q) (by ring)
  have w1010322 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1010329 := L2 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m2 hs1010323; omega)
  have l1010330 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1010323; omega) (by clear * - hs1010323; omega)
  have w1010333 := Wc (s 2 - q) (s 2) (by ring)
  have w1010334 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1010336 := L0 (0) (s 2 - q) (by clear * - hs1010323; omega) (by clear * - m0 hs1010323; omega)
  have l1010337 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1010323; omega) (by clear * - hs1010323; omega)
  have w1010340 := Wc (s 9) (s 9 + q) (by ring)
  have w1010341 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1010346 := L1 (1) (s 9 + q) (by clear * - hs1010342; omega) (by clear * - m1 hs1010342; omega)
  have l1010347 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1010342; omega) (by clear * - hs1010342; omega)
  have A1010349 := loc2u (s 1 - q)
  have w1010350 := Wc (s 1 - q) (s 1) (by ring)
  have w1010351 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs1010352 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1010342; omega
  clear A1010349
  have l1010353 := L9 (-1) (s 1 - q) (by clear * - hs1010342; omega) (by clear * - m1 hs1010323; omega)
  have l1010354 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1010342; omega) (by clear * - hs1010342; omega)
  exact sub1010355 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1010323 hs1010335 hs1010342 hs1010352

theorem sub1010338 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1010323 : s 0 + q = (s 2 + 0 * K))
    (hs1010335 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1010321 := Wc (s 0) (s 0 + q) (by ring)
  have w1010322 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1010329 := L2 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m2 hs1010323; omega)
  have l1010330 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1010323; omega) (by clear * - hs1010323; omega)
  have w1010333 := Wc (s 2 - q) (s 2) (by ring)
  have w1010334 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1010336 := L0 (0) (s 2 - q) (by clear * - hs1010323; omega) (by clear * - m0 hs1010323; omega)
  have l1010337 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1010323; omega) (by clear * - hs1010323; omega)
  have A1010339 := loc2t (s 9 + q)
  have w1010340 := Wc (s 9) (s 9 + q) (by ring)
  have w1010341 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1010342 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) ∨ s 9 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010339 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs1010323; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1010341 hR; omega); (next => clear * - j9 g9 w1010341 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1010339
  rcases hs1010342 with hs1010342 | hs1010342 | hs1010342
  ·
    have l1010343 := L0 (1) (s 9 + q) (by clear * - hs1010342; omega) (by clear * - hs1010342; omega)
    have l1010344 := L0 (1) (s 9 + q - 1) (by clear * - hs1010342; omega) (by clear * - hs1010342; omega)
    rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g9 w1010340 l1010343; omega) with h1010345 | h1010345
    ·
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010340 l1010343; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w1010322 l1010330 w1010340 l1010343; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010340 l1010343; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010340 l1010343; omega
      have e4 : v 4 = 1 := by clear * - h1010345; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010340 l1010343; omega
      have e6 : v 6 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g8 g9 w1010321 l1010329 w1010340 w1010341 l1010343 l1010344 h1010345; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010340 l1010343; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010340 l1010343; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1010340 w1010341 l1010343 l1010344; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
    ·
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010340 l1010343; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w1010322 l1010330 w1010340 l1010343; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010340 l1010343; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010340 l1010343; omega
      have e4 : v 4 = 2 := by clear * - h1010345; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010340 l1010343; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g9 w1010340 l1010343 h1010345; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010340 l1010343; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010340 l1010343; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1010340 w1010341 l1010343 l1010344; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
  ·
    have l1010346 := L1 (1) (s 9 + q) (by clear * - hs1010342; omega) (by clear * - m1 hs1010342; omega)
    have l1010347 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1010342; omega) (by clear * - hs1010342; omega)
    exact sub1010348 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1010323 hs1010335 hs1010342
  ·
    have l1010487 := L1 (1) (s 9 + q) (by clear * - hs1010342; omega) (by clear * - hs1010342; omega)
    have l1010488 := L1 (1) (s 9 + q - 1) (by clear * - hs1010342; omega) (by clear * - hs1010342; omega)
    have A1010489 := loc2u (s 6 - q)
    have w1010490 := Wc (s 6 - q) (s 6) (by ring)
    have w1010491 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1010492 : ((s 4 + 0 * K) < s 6 - q ∧ s 6 - q < (s 5 + 0 * K)) := by have hR := rU_22_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010489 (by clear * - m2 m3 m4 m5 hs1010323; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j7 j8 p1 p7 p8 p9 g1 g7 g8 w1010341 l1010488 w1010490 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1010341 l1010488 w1010490 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1010341 l1010488 w1010490 hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1010321 l1010329 w1010490 w1010491 hR; omega); (next => clear * - j1 j7 j8 p1 p7 p8 p9 g1 g7 g8 w1010321 l1010329 w1010341 l1010488 w1010490 hR; omega); (next => clear * - j3 j6 p3 g3 g6 w1010490 w1010491 hR; omega); (next => clear * - j1 j3 j7 j8 p1 p3 p7 p8 p9 g1 g3 g7 g8 w1010321 l1010329 w1010341 l1010488 w1010490 hR; omega); (next => clear * - j0 j3 j5 j7 j8 k5 p3 p5 p6 p7 p8 p9 g3 g7 g8 w1010321 w1010322 l1010329 l1010330 w1010341 l1010488 w1010490 w1010491 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 p6 g6 w1010490 hR; omega); (next => clear * - j6 p6 g6 w1010490 hR; omega)
    clear A1010489
    have l1010493 := L4 (0) (s 6 - q) (by clear * - hs1010492; omega) (by clear * - hs1010492; omega)
    have l1010494 := L4 (0) (s 6 - q - 1) (by clear * - hs1010492; omega) (by clear * - hs1010492; omega)
    have A1010495 := loc2t (s 1 + q)
    have w1010496 := Wc (s 1) (s 1 + q) (by ring)
    have w1010497 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1010498 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010495 (by clear * - m0 hs1010323; omega) (by clear * - m2 m3 hs1010342 hs1010492; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1010321 l1010329 w1010496 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1010321 l1010329 w1010496 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1010341 l1010488 w1010490 l1010493 w1010496 hR; omega); (next => clear * - j1 j7 j8 p7 p8 p9 g1 g7 g8 w1010341 l1010488 w1010490 l1010493 w1010497 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1010496 w1010497 hR; omega); (next => clear * - j1 j7 j8 p6 p7 p8 p9 g1 g7 g8 w1010341 l1010488 w1010490 w1010491 l1010493 l1010494 w1010497 hR; omega)
    clear A1010495
    have l1010499 := L2 (0) (s 1 + q) (by clear * - hs1010498; omega) (by clear * - hs1010498; omega)
    have l1010500 := L2 (0) (s 1 + q - 1) (by clear * - hs1010498; omega) (by clear * - hs1010498; omega)
    have A1010501 := loc2t (s 2 + q)
    have w1010502 := Wc (s 2) (s 2 + q) (by ring)
    have w1010503 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010501 (by clear * - hA m6 m7 m8 hs1010342 hs1010492 hs1010498; omega) (by clear * - m2 m3 hs1010492; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j7 j8 p1 p7 p8 p9 g1 g7 g8 w1010321 l1010329 w1010341 l1010488 w1010490 l1010493 w1010502 hR; omega); (next => clear * - j1 j7 j8 p1 p6 p7 p8 p9 g1 g7 g8 w1010321 l1010329 w1010341 l1010488 w1010490 w1010491 l1010493 l1010494 w1010502 hR; omega); (next => clear * - j1 j7 j8 p1 p6 p7 p8 p9 g1 g7 g8 w1010321 l1010329 w1010341 l1010488 w1010490 w1010491 l1010493 l1010494 w1010502 hR; omega))

theorem sub1010331 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1010323 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1010321 := Wc (s 0) (s 0 + q) (by ring)
  have w1010322 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1010329 := L2 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m2 hs1010323; omega)
  have l1010330 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1010323; omega) (by clear * - hs1010323; omega)
  have A1010332 := loc2u (s 2 - q)
  have w1010333 := Wc (s 2 - q) (s 2) (by ring)
  have w1010334 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs1010335 : s 2 - q = (s 0 + 0 * K) := by clear * - hs1010323; omega
  clear A1010332
  have l1010336 := L0 (0) (s 2 - q) (by clear * - hs1010323; omega) (by clear * - m0 hs1010323; omega)
  have l1010337 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1010323; omega) (by clear * - hs1010323; omega)
  exact sub1010338 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1010323 hs1010335

theorem sub1010569 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1010323 : s 0 + q = (s 3 + 0 * K))
    (hs1010514 : s 3 - q = (s 0 + 0 * K))
    (hs1010521 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1010321 := Wc (s 0) (s 0 + q) (by ring)
  have w1010322 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1010508 := L3 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m3 hs1010323; omega)
  have l1010509 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1010323; omega) (by clear * - hs1010323; omega)
  have w1010512 := Wc (s 3 - q) (s 3) (by ring)
  have w1010513 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1010515 := L0 (0) (s 3 - q) (by clear * - hs1010323; omega) (by clear * - m0 hs1010323; omega)
  have l1010516 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1010323; omega) (by clear * - hs1010323; omega)
  have w1010519 := Wc (s 9) (s 9 + q) (by ring)
  have w1010520 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1010567 := L2 (1) (s 9 + q) (by clear * - hs1010521; omega) (by clear * - hs1010521; omega)
  have l1010568 := L2 (1) (s 9 + q - 1) (by clear * - hs1010521; omega) (by clear * - hs1010521; omega)
  have A1010570 := loc2t (s 1 + q)
  have w1010571 := Wc (s 1) (s 1 + q) (by ring)
  have w1010572 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1010573 : s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010570 (by clear * - m0 hs1010323; omega) (by clear * - hq1 m1 hs1010521; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1010571 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1010571 w1010572 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 j8 p1 p3 p7 p8 p9 g3 g7 g8 w1010321 l1010508 w1010520 l1010568 w1010572 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w1010571 w1010572 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p8 g1 g8 w1010571 w1010572 hR; omega); (next => clear * - j2 j9 p2 p9 p0 g2 g9 w1010322 l1010509 w1010571 hR; omega)
  clear A1010570
  rcases hs1010573 with hs1010573 | hs1010573 | hs1010573 | hs1010573 | hs1010573
  ·
    have l1010574 := L4 (0) (s 1 + q) (by clear * - hs1010573; omega) (by clear * - m4 hs1010573; omega)
    have l1010575 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs1010323; omega) (by clear * - hs1010573; omega)
    have A1010576 := loc2u (s 1 - q)
    have w1010577 := Wc (s 1 - q) (s 1) (by ring)
    have w1010578 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1010579 : ((s 4 - 1 * K) < s 1 - q ∧ s 1 - q < (s 5 - 1 * K)) ∨ ((s 5 - 1 * K) < s 1 - q ∧ s 1 - q < (s 6 - 1 * K)) ∨ s 1 - q = (s 6 - 1 * K) ∨ ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by have hR := rU_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010576 (by clear * - hq1 hs1010573; omega) (by clear * - m1 hs1010521; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1010577 w1010578 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 j8 p1 p3 p7 p8 p9 g3 g7 g8 w1010321 l1010508 w1010520 l1010568 w1010578 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w1010577 w1010578 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p8 g1 g8 w1010577 w1010578 hR; omega); (next => clear * - j2 j9 p2 p9 p0 g2 g9 w1010322 l1010509 w1010577 hR; omega)
    clear A1010576
    rcases hs1010579 with hs1010579 | hs1010579 | hs1010579 | hs1010579
    ·
      have l1010580 := L4 (-1) (s 1 - q) (by clear * - hs1010579; omega) (by clear * - hs1010579; omega)
      have l1010581 := L4 (-1) (s 1 - q - 1) (by clear * - hs1010579; omega) (by clear * - hs1010579; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w1010322 l1010509 w1010571 l1010574 w1010578 l1010581; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1010571 l1010574 w1010578 l1010581; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w1010322 l1010509 w1010571 l1010574 w1010578 l1010581; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w1010322 l1010509 w1010571 l1010574 w1010578 l1010581; omega
      have e4 : v 4 = 1 := by clear * - j4 p1 p4 g4 w1010321 l1010508 w1010578 l1010581; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w1010322 l1010509 w1010571 l1010574 w1010578 l1010581; omega
      have e6 : v 6 = 2 := by clear * - j0 j2 j5 j6 j7 j8 j9 k5 k7 k8 p1 p2 p5 p6 p7 p8 p9 p0 g2 g5 g7 g8 g9 w1010322 l1010509 w1010520 l1010568 w1010571 l1010574 w1010578 l1010581; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w1010322 l1010509 w1010571 l1010574 w1010578 l1010581; omega
      have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 g2 g8 w1010322 l1010509 w1010571 l1010574 w1010578 l1010581; omega
      have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1010322 l1010509 w1010520 l1010568; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
    ·
      have l1010582 := L5 (-1) (s 1 - q) (by clear * - hs1010579; omega) (by clear * - hs1010579; omega)
      have l1010583 := L5 (-1) (s 1 - q - 1) (by clear * - hs1010579; omega) (by clear * - hs1010579; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w1010322 l1010509 w1010577 w1010578 l1010582 l1010583; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1010577 w1010578 l1010582 l1010583; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w1010322 l1010509 w1010577 w1010578 l1010582 l1010583; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w1010322 l1010509 w1010577 w1010578 l1010582 l1010583; omega
      have e4 : v 4 = 2 := by clear * - j2 j3 j4 j5 p1 p2 p3 p4 p5 g2 g3 g5 w1010321 l1010508 w1010571 l1010574 w1010577 w1010578 l1010582 l1010583; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w1010322 l1010509 w1010577 w1010578 l1010582 l1010583; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j6 j7 j8 j9 k7 k8 p1 p2 p6 p7 p8 p9 p0 g2 g6 g9 w1010322 l1010509 w1010577 w1010578 l1010582 l1010583; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w1010322 l1010509 w1010577 w1010578 l1010582 l1010583; omega
      have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 g2 g8 w1010322 l1010509 w1010577 w1010578 l1010582 l1010583; omega
      have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1010322 l1010509 w1010520 l1010568; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have l1010584 := L6 (-1) (s 1 - q) (by clear * - hs1010579; omega) (by clear * - m6 hs1010579; omega)
      have l1010585 := L5 (-1) (s 1 - q - 1) (by clear * - m5 hs1010579; omega) (by clear * - hs1010579; omega)
      have A1010586 := loc2t (s 6 + q)
      have w1010587 := Wc (s 6) (s 6 + q) (by ring)
      have w1010588 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1010589 : s 6 + q = (s 1 + 1 * K) := by clear * - hs1010579; omega
      clear A1010586
      have l1010590 := L1 (1) (s 6 + q) (by clear * - hs1010589; omega) (by clear * - m1 hs1010579; omega)
      have l1010591 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs1010579; omega) (by clear * - hs1010579; omega)
      have A1010592 := loc2u (s 0 - q)
      have w1010593 := Wc (s 0 - q) (s 0) (by ring)
      have w1010594 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      have hs1010595 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) ∨ ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) := by have hR := rU_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010592 (by clear * - hq1 hs1010323; omega) (by clear * - m0 hs1010579; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j9 p3 p0 g3 g9 w1010520 l1010568 w1010594 hR; omega); (next => clear * - j0 j2 j3 p2 p3 g0 g2 g3 w1010571 l1010574 w1010593 w1010594 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1010592
      rcases hs1010595 with hs1010595 | hs1010595 | hs1010595
      ·
        have l1010596 := L4 (-1) (s 0 - q) (by clear * - hs1010595; omega) (by clear * - hs1010595; omega)
        have l1010597 := L4 (-1) (s 0 - q - 1) (by clear * - hs1010595; omega) (by clear * - hs1010595; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1010593 w1010594 l1010596 l1010597; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1010571 l1010574 w1010593 l1010596; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010593 w1010594 l1010596 l1010597; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010593 w1010594 l1010596 l1010597; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 g4 w1010321 l1010508 w1010593 l1010596; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010593 w1010594 l1010596 l1010597; omega
        have e6 : v 6 = 2 := by clear * - j3 j5 j6 j7 j8 p1 p3 p5 p6 p7 p8 p9 g3 g5 g7 g8 w1010321 l1010508 w1010520 l1010568 w1010571 l1010574 w1010577 w1010578 l1010584 l1010585 w1010593 l1010596; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010593 w1010594 l1010596 l1010597; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010593 w1010594 l1010596 l1010597; omega
        have e9 : v 9 = 1 := by clear * - j3 j9 p3 p0 g3 g9 w1010321 l1010508 w1010520 l1010568 w1010593 w1010594 l1010596 l1010597; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
      ·
        have l1010598 := L5 (-1) (s 0 - q) (by clear * - hs1010595; omega) (by clear * - m0 hs1010579; omega)
        have l1010599 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs1010595; omega) (by clear * - hs1010595; omega)
        have A1010600 := loc2t (s 5 + q)
        have w1010601 := Wc (s 5) (s 5 + q) (by ring)
        have w1010602 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        have hs1010603 : s 5 + q = (s 0 + 1 * K) := by clear * - hs1010595; omega
        clear A1010600
        have l1010604 := L0 (1) (s 5 + q) (by clear * - hs1010595; omega) (by clear * - m5 hs1010579; omega)
        have l1010605 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs1010595; omega) (by clear * - hs1010595; omega)
        have A1010606 := loc2u (s 4 - q)
        have w1010607 := Wc (s 4 - q) (s 4) (by ring)
        have w1010608 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
        have hs1010609 : s 4 - q = (s 1 + 0 * K) := by clear * - hs1010573; omega
        clear A1010606
        have l1010610 := L1 (0) (s 4 - q) (by clear * - hs1010573; omega) (by clear * - m1 hs1010573; omega)
        have l1010611 := L0 (0) (s 4 - q - 1) (by clear * - m3 hs1010323; omega) (by clear * - hs1010573; omega)
        have A1010612 := loc2u (s 6 - q)
        have w1010613 := Wc (s 6 - q) (s 6) (by ring)
        have w1010614 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
        have hs1010615 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by have hR := rU_24_27 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010612 (by clear * - m4 m5 hs1010573; omega) (by clear * - hA m4 hs1010323 hs1010573 hs1010579 hs1010595; omega); rcases hR with hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j6 p2 g2 g6 w1010613 w1010614 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1010520 l1010568 w1010613 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1010577 l1010584 w1010613 hR; omega)
        clear A1010612
        have l1010616 := L1 (0) (s 6 - q) (by clear * - hs1010615; omega) (by clear * - hs1010615; omega)
        have l1010617 := L1 (0) (s 6 - q - 1) (by clear * - hs1010615; omega) (by clear * - hs1010615; omega)
        have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 p6 g0 g2 w1010322 l1010509 w1010578 l1010585 w1010614 l1010617; omega
        have e1 : v 1 = 1 := by clear * - j1 p6 g1 w1010578 l1010585 w1010614 l1010617; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 p6 g2 w1010322 l1010509 w1010578 l1010585 w1010614 l1010617; omega
        have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 p6 g2 g3 w1010322 l1010509 w1010578 l1010585 w1010614 l1010617; omega
        have e4 : v 4 = 2 := by clear * - j2 j3 j4 j5 p1 p2 p3 p4 p5 p6 g2 g3 g5 w1010321 l1010508 w1010571 l1010574 w1010578 l1010585 w1010614 l1010617; omega
        have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 p6 g2 g5 w1010322 l1010509 w1010578 l1010585 w1010614 l1010617; omega
        have e6 : v 6 = 1 := by clear * - j6 g6 w1010577 l1010584 w1010614 l1010617; omega
        have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 p6 g2 g7 w1010322 l1010509 w1010578 l1010585 w1010614 l1010617; omega
        have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 p6 g2 g8 w1010322 l1010509 w1010578 l1010585 w1010614 l1010617; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1010322 l1010509 w1010520 l1010568; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
      ·
        have l1010618 := L5 (-1) (s 0 - q) (by clear * - hs1010595; omega) (by clear * - hs1010595; omega)
        have l1010619 := L5 (-1) (s 0 - q - 1) (by clear * - hs1010595; omega) (by clear * - hs1010595; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1010578 l1010585 w1010594 l1010619; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j9 k2 p1 p2 p0 g1 g9 w1010520 l1010568 w1010578 l1010585 w1010594 l1010619; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w1010578 l1010585 w1010594 l1010619; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w1010578 l1010585 w1010594 l1010619; omega
        have e4 : v 4 = 2 := by clear * - j0 j3 j4 j5 j9 k5 p1 p3 p4 p5 p0 g3 g5 g9 w1010321 l1010508 w1010520 l1010568 w1010578 l1010585 w1010594 l1010619; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w1010578 l1010585 w1010594 l1010619; omega
        have e6 : v 6 = 1 := by clear * - j0 j2 j6 j9 k2 p1 p2 p6 p0 g6 g9 w1010520 l1010568 w1010577 w1010578 l1010584 l1010585 w1010594 l1010619; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w1010578 l1010585 w1010594 l1010619; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1010578 l1010585 w1010594 l1010619; omega
        have e9 : v 9 = 1 := by clear * - j3 j9 p1 p3 p0 g3 g9 w1010321 l1010508 w1010520 l1010568 w1010578 l1010585 w1010594 l1010619; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have l1010620 := L7 (-1) (s 1 - q) (by clear * - hs1010579; omega) (by clear * - hs1010579; omega)
      have l1010621 := L7 (-1) (s 1 - q - 1) (by clear * - hs1010579; omega) (by clear * - hs1010579; omega)
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j4 p1 p4 g4 w1010321 l1010508 w1010571 l1010574 w1010577 w1010578 l1010620 l1010621; omega) with h1010622 | h1010622
      ·
        have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w1010322 l1010509 w1010577 w1010578 l1010620 l1010621; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1010577 w1010578 l1010620 l1010621; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w1010322 l1010509 w1010577 w1010578 l1010620 l1010621; omega
        have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w1010322 l1010509 w1010577 w1010578 l1010620 l1010621; omega
        have e4 : v 4 = 1 := by clear * - h1010622; omega
        have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w1010322 l1010509 w1010577 w1010578 l1010620 l1010621; omega
        have e6 : v 6 = 2 := by clear * - j0 j3 j4 j5 j6 j7 j8 k5 k7 p1 p3 p4 p5 p6 p7 p8 p9 g3 g5 g7 g8 w1010321 w1010322 l1010508 l1010509 w1010520 l1010568 w1010578 l1010621 h1010622; omega
        have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w1010322 l1010509 w1010577 w1010578 l1010620 l1010621; omega
        have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 g2 g8 w1010322 l1010509 w1010577 w1010578 l1010620 l1010621; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1010322 l1010509 w1010520 l1010568; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
      ·
        have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w1010322 l1010509 w1010577 w1010578 l1010620 l1010621; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1010577 w1010578 l1010620 l1010621; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w1010322 l1010509 w1010577 w1010578 l1010620 l1010621; omega
        have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w1010322 l1010509 w1010577 w1010578 l1010620 l1010621; omega
        have e4 : v 4 = 2 := by clear * - h1010622; omega
        have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w1010322 l1010509 w1010577 w1010578 l1010620 l1010621; omega
        have e6 : v 6 = 1 := by clear * - j0 j2 j4 j5 j6 j7 k5 k7 p1 p2 p4 p5 p6 p7 g2 g6 w1010321 w1010322 l1010508 l1010509 w1010577 w1010578 l1010620 l1010621 h1010622; omega
        have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w1010322 l1010509 w1010577 w1010578 l1010620 l1010621; omega
        have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 g2 g8 w1010322 l1010509 w1010577 w1010578 l1010620 l1010621; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1010322 l1010509 w1010520 l1010568; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
  ·
    have l1010623 := L4 (0) (s 1 + q) (by clear * - hs1010573; omega) (by clear * - hs1010573; omega)
    have l1010624 := L4 (0) (s 1 + q - 1) (by clear * - hs1010573; omega) (by clear * - hs1010573; omega)
    have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w1010322 l1010509 w1010571 w1010572 l1010623 l1010624; omega
    have e1 : v 1 = 1 := by clear * - j1 g1 w1010571 w1010572 l1010623 l1010624; omega
    have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w1010322 l1010509 w1010571 w1010572 l1010623 l1010624; omega
    have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w1010322 l1010509 w1010571 w1010572 l1010623 l1010624; omega
    have e4 : v 4 = 1 := by clear * - j4 p1 p4 g4 w1010321 l1010508 w1010572 l1010624; omega
    have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w1010322 l1010509 w1010571 w1010572 l1010623 l1010624; omega
    have e6 : v 6 = 2 := by clear * - j0 j2 j5 j6 j7 j8 j9 k5 k7 k8 p1 p2 p5 p6 p7 p8 p9 p0 g2 g5 g7 g8 g9 w1010322 l1010509 w1010520 l1010568 w1010571 w1010572 l1010623 l1010624; omega
    have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w1010322 l1010509 w1010571 w1010572 l1010623 l1010624; omega
    have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 g2 g8 w1010322 l1010509 w1010571 w1010572 l1010623 l1010624; omega
    have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1010322 l1010509 w1010520 l1010568; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
  ·
    have l1010625 := L5 (0) (s 1 + q) (by clear * - hs1010573; omega) (by clear * - hs1010573; omega)
    have l1010626 := L5 (0) (s 1 + q - 1) (by clear * - hs1010573; omega) (by clear * - hs1010573; omega)
    have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w1010322 l1010509 w1010571 w1010572 l1010625 l1010626; omega
    have e1 : v 1 = 1 := by clear * - j1 g1 w1010571 w1010572 l1010625 l1010626; omega
    have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w1010322 l1010509 w1010571 w1010572 l1010625 l1010626; omega
    have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w1010322 l1010509 w1010571 w1010572 l1010625 l1010626; omega
    have e4 : v 4 = 2 := by clear * - j0 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 g2 g3 g5 w1010321 w1010322 l1010508 l1010509 w1010571 w1010572 l1010625 l1010626; omega
    have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w1010322 l1010509 w1010571 w1010572 l1010625 l1010626; omega
    have e6 : v 6 = 1 := by clear * - j0 j2 j6 j7 j8 j9 k7 k8 p1 p2 p6 p7 p8 p9 p0 g2 g6 g9 w1010322 l1010509 w1010571 w1010572 l1010625 l1010626; omega
    have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w1010322 l1010509 w1010571 w1010572 l1010625 l1010626; omega
    have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 g2 g8 w1010322 l1010509 w1010571 w1010572 l1010625 l1010626; omega
    have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1010322 l1010509 w1010520 l1010568; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
  ·
    have l1010627 := L6 (0) (s 1 + q) (by clear * - hs1010573; omega) (by clear * - m6 hs1010573; omega)
    have l1010628 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs1010573; omega) (by clear * - hs1010573; omega)
    have A1010629 := loc2t (s 6 + q)
    have w1010630 := Wc (s 6) (s 6 + q) (by ring)
    have w1010631 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1010632 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010629 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1010573; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w1010631 hR; omega); (next => clear * - j6 g6 w1010631 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w1010630 w1010631 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1010630 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 p0 g0 g6 w1010630 w1010631 hR; omega); (next => clear * - j3 j7 j8 p3 p7 p8 p9 g3 g7 g8 w1010321 l1010508 w1010520 l1010568 w1010630 hR; omega)
    clear A1010629
    rcases hs1010632 with hs1010632 | hs1010632 | hs1010632
    ·
      have l1010633 := L7 (0) (s 6 + q) (by clear * - hs1010632; omega) (by clear * - hs1010632; omega)
      have l1010634 := L7 (0) (s 6 + q - 1) (by clear * - hs1010632; omega) (by clear * - hs1010632; omega)
      have e0 : v 0 = -1 := by clear * - j0 j8 p1 p6 p8 p9 g0 g8 w1010322 l1010509 w1010520 l1010568 w1010572 l1010628 w1010631 l1010634; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j8 k2 p1 p2 p6 p8 p9 g1 g8 w1010322 l1010509 w1010520 l1010568 w1010572 l1010628 w1010631 l1010634; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 p6 g2 w1010322 l1010509 w1010571 w1010572 l1010627 l1010628 w1010630 w1010631 l1010633 l1010634; omega
      have e3 : v 3 = -1 := by clear * - j3 j8 p1 p3 p6 p8 p9 g3 g8 w1010321 l1010508 w1010520 l1010568 w1010572 l1010628 w1010631 l1010634; omega
      have e4 : v 4 = 2 := by clear * - j0 j3 j4 j5 j8 k5 p1 p3 p4 p5 p6 p8 p9 g3 g5 g8 w1010321 w1010322 l1010508 l1010509 w1010520 l1010568 w1010572 l1010628 w1010631 l1010634; omega
      have e5 : v 5 = -1 := by clear * - j0 j8 k5 p1 p6 p8 p9 g5 g8 w1010322 l1010509 w1010520 l1010568 w1010572 l1010628 w1010631 l1010634; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w1010630 w1010631 l1010633 l1010634; omega
      have e7 : v 7 = -1 := by clear * - j7 p7 g7 w1010630 l1010633; omega
      have e8 : v 8 = -1 := by clear * - j0 j8 k8 p1 p6 p8 p9 g8 w1010322 l1010509 w1010520 l1010568 w1010572 l1010628 w1010631 l1010634; omega
      have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1010322 l1010509 w1010520 l1010568; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have l1010635 := L9 (0) (s 6 + q) (by clear * - hs1010632; omega) (by clear * - hs1010323 hs1010521 hs1010632; omega)
      have l1010636 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1010632; omega) (by clear * - hs1010632; omega)
      have A1010637 := loc2t (s 4 + q)
      have w1010638 := Wc (s 4) (s 4 + q) (by ring)
      have w1010639 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1010640 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010637 (by clear * - hA m3 m6 m7 m8 hs1010521 hs1010632; omega) (by clear * - m4 m5 hs1010632; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1010571 l1010627 w1010639 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1010571 l1010627 w1010639 hR; omega); (next => clear * - j3 j8 p3 p4 p8 p9 g3 g8 w1010520 l1010568 w1010639 hR; omega); (next => clear * - j4 j8 p8 g4 g8 w1010638 w1010639 hR; omega); (next => clear * - hR; omega)
      clear A1010637
      have l1010641 := L8 (0) (s 4 + q) (by clear * - hs1010640; omega) (by clear * - hs1010640; omega)
      have l1010642 := L8 (0) (s 4 + q - 1) (by clear * - hs1010640; omega) (by clear * - hs1010640; omega)
      have A1010643 := loc2t (s 5 + q)
      have w1010644 := Wc (s 5) (s 5 + q) (by ring)
      have w1010645 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1010646 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by clear * - m4 m5 hs1010632 hs1010640; omega
      clear A1010643
      have l1010647 := L8 (0) (s 5 + q) (by clear * - hs1010646; omega) (by clear * - hs1010646; omega)
      have l1010648 := L8 (0) (s 5 + q - 1) (by clear * - hs1010646; omega) (by clear * - hs1010646; omega)
      have A1010649 := loc2u (s 0 - q)
      have w1010650 := Wc (s 0 - q) (s 0) (by ring)
      have w1010651 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      have hs1010652 : s 0 - q = (s 7 - 1 * K) ∨ ((s 7 - 1 * K) < s 0 - q ∧ s 0 - q < (s 8 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010649 (by clear * - hs1010323 hs1010521 hs1010632; omega) (by clear * - m0 m1 hs1010521; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j7 j8 p3 p7 p8 p9 g3 g7 g8 w1010321 l1010508 w1010520 l1010568 w1010650 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p7 p8 p0 g7 g8 w1010630 l1010635 w1010651 hR; omega)
      clear A1010649
      rcases hs1010652 with hs1010652 | hs1010652 | hs1010652
      ·
        have l1010653 := L7 (-1) (s 0 - q) (by clear * - hs1010652; omega) (by clear * - m7 hs1010652; omega)
        have l1010654 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1010652; omega) (by clear * - hs1010652; omega)
        have e0 : v 0 = -1 := by clear * - j0 j8 p8 p9 g0 g8 w1010322 l1010509 w1010520 l1010568 w1010650 l1010653; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j8 k2 p1 p2 p8 p9 g1 g8 w1010322 l1010509 w1010520 l1010568 w1010650 l1010653; omega
        have e2 : v 2 = -1 := by clear * - j0 j8 k2 p8 p9 g2 g8 w1010322 l1010509 w1010520 l1010568 w1010650 l1010653; omega
        have e3 : v 3 = -1 := by clear * - j3 p3 p4 p9 g3 w1010520 l1010568 w1010639 l1010642; omega
        have e4 : v 4 = 1 := by clear * - j4 g4 w1010638 w1010639 l1010641 l1010642; omega
        have e5 : v 5 = -1 := by clear * - j5 p5 p6 g5 w1010631 l1010636 w1010638 l1010641; omega
        have e6 : v 6 = 2 := by clear * - j5 j6 j7 j8 p5 p6 p7 p8 p9 p0 g5 g7 g8 w1010322 l1010509 w1010520 l1010568 w1010630 w1010631 l1010635 l1010636 w1010638 l1010641; omega
        have e7 : v 7 = -1 := by clear * - j7 j8 p7 p8 p9 p0 g7 g8 w1010322 l1010509 w1010520 l1010568 w1010630 l1010635; omega
        have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 p9 g8 w1010322 l1010509 w1010520 l1010568 w1010650 l1010653; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1010322 l1010509 w1010520 l1010568; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
      ·
        have l1010655 := L7 (-1) (s 0 - q) (by clear * - hs1010652; omega) (by clear * - hs1010652; omega)
        have l1010656 := L7 (-1) (s 0 - q - 1) (by clear * - hs1010652; omega) (by clear * - hs1010652; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1010650 w1010651 l1010655 l1010656; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j8 k2 p1 p2 p8 p9 g1 g8 w1010322 l1010509 w1010520 l1010568 w1010650 l1010655; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010650 w1010651 l1010655 l1010656; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010650 w1010651 l1010655 l1010656; omega
        have e4 : v 4 = 1 := by clear * - j4 g4 w1010638 w1010639 l1010641 l1010642; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010650 w1010651 l1010655 l1010656; omega
        have e6 : v 6 = 2 := by clear * - j5 j6 j7 j8 p5 p6 p7 p8 p9 p0 g5 g7 g8 w1010322 l1010509 w1010520 l1010568 w1010630 w1010631 l1010635 l1010636 w1010638 l1010641; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010650 w1010651 l1010655 l1010656; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010650 w1010651 l1010655 l1010656; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1010322 l1010509 w1010520 l1010568; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
      ·
        have l1010657 := L8 (-1) (s 0 - q) (by clear * - hs1010652; omega) (by clear * - m0 m1 hs1010521; omega)
        have l1010658 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1010652; omega) (by clear * - hs1010652; omega)
        have A1010659 := loc2t (s 3 + q)
        have w1010660 := Wc (s 3) (s 3 + q) (by ring)
        have w1010661 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs1010662 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - hA m3 m4 m6 m7 hs1010323 hs1010632 hs1010646 hs1010652; omega
        clear A1010659
        have l1010663 := L8 (0) (s 3 + q) (by clear * - hs1010662; omega) (by clear * - hs1010662; omega)
        have l1010664 := L8 (0) (s 3 + q - 1) (by clear * - hs1010662; omega) (by clear * - hs1010662; omega)
        have A1010665 := loc2t (s 7 + q)
        have w1010666 := Wc (s 7) (s 7 + q) (by ring)
        have w1010667 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs1010668 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by clear * - m6 m7 hs1010632 hs1010652; omega
        clear A1010665
        have l1010669 := L9 (0) (s 7 + q) (by clear * - hs1010668; omega) (by clear * - hs1010668; omega)
        have l1010670 := L9 (0) (s 7 + q - 1) (by clear * - hs1010668; omega) (by clear * - hs1010668; omega)
        have A1010671 := loc2t (s 8 + q)
        have w1010672 := Wc (s 8) (s 8 + q) (by ring)
        have w1010673 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
        have hs1010674 : s 8 + q = (s 0 + 1 * K) := by clear * - hs1010652; omega
        clear A1010671
        have l1010675 := L0 (1) (s 8 + q) (by clear * - hs1010652; omega) (by clear * - m0 hs1010652; omega)
        have l1010676 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1010652; omega) (by clear * - hs1010652; omega)
        have A1010677 := loc2u (s 1 - q)
        have w1010678 := Wc (s 1 - q) (s 1) (by ring)
        have w1010679 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        exfalso; (have hR := rU_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010677 (by clear * - m0 hs1010652; omega) (by clear * - m1 hs1010521; omega); clear * - j2 j3 p2 p3 p4 g2 g3 w1010639 l1010642 w1010678 hR; omega)
    ·
      have l1010680 := L9 (0) (s 6 + q) (by clear * - hs1010632; omega) (by clear * - hs1010632; omega)
      have l1010681 := L9 (0) (s 6 + q - 1) (by clear * - hs1010632; omega) (by clear * - hs1010632; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p6 p0 g0 w1010572 l1010628 w1010631 l1010681; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j7 j8 k2 p1 p2 p6 p7 p8 p9 p0 g1 g7 g8 w1010520 l1010568 w1010572 l1010628 w1010630 w1010631 l1010680 l1010681; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p6 p0 g2 w1010572 l1010628 w1010631 l1010681; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p6 p0 g3 w1010572 l1010628 w1010631 l1010681; omega
      have e4 : v 4 = 2 := by clear * - j0 j3 j4 j5 j7 j8 k5 p1 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 w1010321 l1010508 w1010520 l1010568 w1010572 l1010628 w1010630 w1010631 l1010680 l1010681; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p6 p0 g5 w1010572 l1010628 w1010631 l1010681; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w1010630 w1010631 l1010680 l1010681; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p6 p0 g7 w1010572 l1010628 w1010631 l1010681; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p1 p6 p0 g8 w1010572 l1010628 w1010631 l1010681; omega
      have e9 : v 9 = 1 := by clear * - j3 j9 p1 p3 p6 g3 g9 w1010321 l1010508 w1010520 l1010568 w1010572 l1010628 w1010631 l1010681; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
  ·
    have l1010682 := L7 (0) (s 1 + q) (by clear * - hs1010573; omega) (by clear * - hs1010573; omega)
    have l1010683 := L7 (0) (s 1 + q - 1) (by clear * - hs1010573; omega) (by clear * - hs1010573; omega)
    rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j2 j4 j5 j6 j7 k5 k7 p1 p2 p4 p5 p6 p7 g2 g4 g6 w1010321 w1010322 l1010508 l1010509 w1010571 w1010572 l1010682 l1010683; omega) with h1010684 | h1010684
    ·
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w1010322 l1010509 w1010571 w1010572 l1010682 l1010683; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1010571 w1010572 l1010682 l1010683; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w1010322 l1010509 w1010571 w1010572 l1010682 l1010683; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w1010322 l1010509 w1010571 w1010572 l1010682 l1010683; omega
      have e4 : v 4 = 1 := by clear * - h1010684; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w1010322 l1010509 w1010571 w1010572 l1010682 l1010683; omega
      have e6 : v 6 = 2 := by clear * - j0 j3 j4 j5 j6 j7 j8 k5 k7 p1 p3 p4 p5 p6 p7 p8 p9 g3 g5 g7 g8 w1010321 w1010322 l1010508 l1010509 w1010520 l1010568 w1010572 l1010683 h1010684; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w1010322 l1010509 w1010571 w1010572 l1010682 l1010683; omega
      have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 g2 g8 w1010322 l1010509 w1010571 w1010572 l1010682 l1010683; omega
      have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1010322 l1010509 w1010520 l1010568; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
    ·
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w1010322 l1010509 w1010571 w1010572 l1010682 l1010683; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1010571 w1010572 l1010682 l1010683; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w1010322 l1010509 w1010571 w1010572 l1010682 l1010683; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w1010322 l1010509 w1010571 w1010572 l1010682 l1010683; omega
      have e4 : v 4 = 2 := by clear * - h1010684; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w1010322 l1010509 w1010571 w1010572 l1010682 l1010683; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j4 j5 j6 j7 k5 k7 p1 p2 p4 p5 p6 p7 g2 g6 w1010321 w1010322 l1010508 l1010509 w1010571 w1010572 l1010682 l1010683 h1010684; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w1010322 l1010509 w1010571 w1010572 l1010682 l1010683; omega
      have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 g2 g8 w1010322 l1010509 w1010571 w1010572 l1010682 l1010683; omega
      have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1010322 l1010509 w1010520 l1010568; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60

theorem sub1010517 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1010323 : s 0 + q = (s 3 + 0 * K))
    (hs1010514 : s 3 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1010321 := Wc (s 0) (s 0 + q) (by ring)
  have w1010322 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1010508 := L3 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m3 hs1010323; omega)
  have l1010509 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1010323; omega) (by clear * - hs1010323; omega)
  have w1010512 := Wc (s 3 - q) (s 3) (by ring)
  have w1010513 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1010515 := L0 (0) (s 3 - q) (by clear * - hs1010323; omega) (by clear * - m0 hs1010323; omega)
  have l1010516 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1010323; omega) (by clear * - hs1010323; omega)
  have A1010518 := loc2t (s 9 + q)
  have w1010519 := Wc (s 9) (s 9 + q) (by ring)
  have w1010520 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1010521 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) ∨ s 9 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by have hR := rT_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010518 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs1010323; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1010520 hR; omega); (next => clear * - j9 g9 w1010520 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j9 p2 p0 g2 g9 w1010322 l1010509 w1010520 hR; omega); (next => clear * - j2 j9 p2 p0 g2 g9 w1010322 l1010509 w1010520 hR; omega); (next => clear * - hR; omega)
  clear A1010518
  rcases hs1010521 with hs1010521 | hs1010521 | hs1010521
  ·
    have l1010522 := L0 (1) (s 9 + q) (by clear * - hs1010521; omega) (by clear * - hs1010521; omega)
    have l1010523 := L0 (1) (s 9 + q - 1) (by clear * - hs1010521; omega) (by clear * - hs1010521; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 k2 p1 p2 p0 g1 w1010322 l1010509 w1010519 l1010522; omega) with h1010524 | h1010524
    ·
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j4 j5 j6 j7 j8 j9 k5 k7 k8 p1 p2 p4 p5 p6 p7 p8 p9 p0 g2 g4 g6 g9 w1010321 w1010322 l1010508 l1010509 h1010524; omega) with h1010525 | h1010525
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010519 l1010522; omega
        have e1 : v 1 = 1 := by clear * - h1010524; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010519 l1010522; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010519 l1010522; omega
        have e4 : v 4 = 1 := by clear * - h1010525; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010519 l1010522; omega
        have e6 : v 6 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g3 g5 g7 g8 g9 w1010321 w1010322 l1010508 l1010509 w1010520 l1010523 h1010524 h1010525; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010519 l1010522; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010519 l1010522; omega
        have e9 : v 9 = 1 := by clear * - j1 j2 j9 p1 p2 p0 g2 g9 w1010322 l1010509 w1010520 l1010523 h1010524; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010519 l1010522; omega
        have e1 : v 1 = 1 := by clear * - h1010524; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010519 l1010522; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010519 l1010522; omega
        have e4 : v 4 = 2 := by clear * - h1010525; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010519 l1010522; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j4 j5 j6 j7 j8 j9 k5 k7 k8 p1 p2 p4 p5 p6 p7 p8 p9 p0 g2 g6 g9 w1010321 w1010322 l1010508 l1010509 h1010524 h1010525; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010519 l1010522; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010519 l1010522; omega
        have e9 : v 9 = 1 := by clear * - j1 j2 j9 p1 p2 p0 g2 g9 w1010322 l1010509 w1010520 l1010523 h1010524; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010519 l1010522; omega
      have e1 : v 1 = 2 := by clear * - h1010524; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010519 l1010522; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010519 l1010522; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010519 l1010522 h1010524; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010519 l1010522; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010519 l1010522 h1010524; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010519 l1010522; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010519 l1010522; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1010519 w1010520 l1010522 l1010523; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
  ·
    have l1010526 := L1 (1) (s 9 + q) (by clear * - hs1010521; omega) (by clear * - m1 hs1010521; omega)
    have l1010527 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1010521; omega) (by clear * - hs1010521; omega)
    have A1010528 := loc2u (s 1 - q)
    have w1010529 := Wc (s 1 - q) (s 1) (by ring)
    have w1010530 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1010531 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1010521; omega
    clear A1010528
    have l1010532 := L9 (-1) (s 1 - q) (by clear * - hs1010531; omega) (by clear * - m1 m2 hs1010323; omega)
    have l1010533 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1010521; omega) (by clear * - hs1010521; omega)
    have A1010534 := loc2u (s 2 - q)
    have w1010535 := Wc (s 2 - q) (s 2) (by ring)
    have w1010536 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1010537 : ((s 9 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by clear * - m1 m2 hs1010323 hs1010521; omega
    clear A1010534
    have l1010538 := L9 (-1) (s 2 - q) (by clear * - hs1010537; omega) (by clear * - hs1010537; omega)
    have l1010539 := L9 (-1) (s 2 - q - 1) (by clear * - hs1010537; omega) (by clear * - hs1010537; omega)
    have A1010540 := loc2t (s 1 + q)
    have w1010541 := Wc (s 1) (s 1 + q) (by ring)
    have w1010542 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1010543 : s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010540 (by clear * - m0 hs1010323; omega) (by clear * - hq1 hs1010531; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1010541 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1010541 w1010542 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p1 p7 p8 p9 g7 g8 w1010520 l1010527 w1010542 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w1010541 w1010542 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p8 g1 g8 w1010541 w1010542 hR; omega); (next => clear * - j2 j9 p2 p9 p0 g2 g9 w1010322 l1010509 w1010541 hR; omega)
    clear A1010540
    rcases hs1010543 with hs1010543 | hs1010543 | hs1010543 | hs1010543 | hs1010543
    ·
      have l1010544 := L4 (0) (s 1 + q) (by clear * - hs1010543; omega) (by clear * - m4 hs1010543; omega)
      have l1010545 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs1010543; omega) (by clear * - hs1010543; omega)
      have A1010546 := loc2t (s 4 + q)
      have w1010547 := Wc (s 4) (s 4 + q) (by ring)
      have w1010548 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1010549 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010546 (by clear * - hA m4 m5 m6 m7 m8 hs1010521 hs1010543; omega) (by clear * - m4 m5 m6 m7 m8 hs1010521; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1010519 l1010526 w1010548 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1010519 l1010526 w1010548 hR; omega); (next => clear * - hR; omega)
      clear A1010546
      have l1010550 := L0 (1) (s 4 + q) (by clear * - hs1010549; omega) (by clear * - hs1010549; omega)
      have l1010551 := L0 (1) (s 4 + q - 1) (by clear * - hs1010549; omega) (by clear * - hs1010549; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p2 g0 g2 w1010322 l1010509 w1010541 l1010544 w1010547 l1010550; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1010541 l1010544 w1010547 l1010550; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p0 g2 w1010322 l1010509 w1010519 l1010526; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p2 g2 g3 w1010322 l1010509 w1010541 l1010544 w1010547 l1010550; omega
      have e4 : v 4 = 1 := by clear * - j4 p4 g4 w1010321 l1010508 w1010547 l1010550; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p2 g2 g5 w1010322 l1010509 w1010541 l1010544 w1010547 l1010550; omega
      have e6 : v 6 = 2 := by clear * - j0 j2 j5 j6 j7 j8 j9 k5 k7 k8 p2 p5 p6 p7 p8 p9 p0 g2 g5 g7 g8 g9 w1010322 l1010509 w1010520 l1010527 w1010541 l1010544 w1010547 l1010550; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p2 g2 g7 w1010322 l1010509 w1010541 l1010544 w1010547 l1010550; omega
      have e8 : v 8 = -1 := by clear * - j0 j2 k8 p2 g2 g8 w1010322 l1010509 w1010541 l1010544 w1010547 l1010550; omega
      have e9 : v 9 = 1 := by clear * - j2 j9 p2 p0 g2 g9 w1010322 l1010509 w1010520 l1010527 w1010541 l1010544 w1010547 l1010550; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
    ·
      have l1010552 := L4 (0) (s 1 + q) (by clear * - hs1010543; omega) (by clear * - hs1010543; omega)
      have l1010553 := L4 (0) (s 1 + q - 1) (by clear * - hs1010543; omega) (by clear * - hs1010543; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w1010322 l1010509 w1010541 w1010542 l1010552 l1010553; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1010541 w1010542 l1010552 l1010553; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p0 g2 w1010322 l1010509 w1010519 l1010526; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w1010322 l1010509 w1010541 w1010542 l1010552 l1010553; omega
      have e4 : v 4 = 1 := by clear * - j4 p1 p4 g4 w1010321 l1010508 w1010542 l1010553; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w1010322 l1010509 w1010541 w1010542 l1010552 l1010553; omega
      have e6 : v 6 = 2 := by clear * - j0 j2 j5 j6 j7 j8 j9 k5 k7 k8 p1 p2 p5 p6 p7 p8 p9 p0 g2 g5 g7 g8 g9 w1010322 l1010509 w1010520 l1010527 w1010541 w1010542 l1010552 l1010553; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w1010322 l1010509 w1010541 w1010542 l1010552 l1010553; omega
      have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 g2 g8 w1010322 l1010509 w1010541 w1010542 l1010552 l1010553; omega
      have e9 : v 9 = 1 := by clear * - j2 j9 p1 p2 p0 g2 g9 w1010322 l1010509 w1010520 l1010527 w1010541 w1010542 l1010552 l1010553; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
    ·
      have l1010554 := L5 (0) (s 1 + q) (by clear * - hs1010543; omega) (by clear * - hs1010543; omega)
      have l1010555 := L5 (0) (s 1 + q - 1) (by clear * - hs1010543; omega) (by clear * - hs1010543; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w1010322 l1010509 w1010541 w1010542 l1010554 l1010555; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1010541 w1010542 l1010554 l1010555; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p0 g2 w1010322 l1010509 w1010519 l1010526; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w1010322 l1010509 w1010541 w1010542 l1010554 l1010555; omega
      have e4 : v 4 = 2 := by clear * - j0 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 g2 g3 g5 w1010321 w1010322 l1010508 l1010509 w1010541 w1010542 l1010554 l1010555; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w1010322 l1010509 w1010541 w1010542 l1010554 l1010555; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j6 j7 j8 j9 k7 k8 p1 p2 p6 p7 p8 p9 p0 g2 g6 g9 w1010322 l1010509 w1010541 w1010542 l1010554 l1010555; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w1010322 l1010509 w1010541 w1010542 l1010554 l1010555; omega
      have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 g2 g8 w1010322 l1010509 w1010541 w1010542 l1010554 l1010555; omega
      have e9 : v 9 = 1 := by clear * - j2 j9 p1 p2 p0 g2 g9 w1010322 l1010509 w1010520 l1010527 w1010541 w1010542 l1010554 l1010555; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have l1010556 := L6 (0) (s 1 + q) (by clear * - hs1010543; omega) (by clear * - m6 hs1010543; omega)
      have l1010557 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs1010543; omega) (by clear * - hs1010543; omega)
      have A1010558 := loc2t (s 6 + q)
      have w1010559 := Wc (s 6) (s 6 + q) (by ring)
      have w1010560 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1010561 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010558 (by clear * - hA m1 m2 m3 m4 m5 hs1010531 hs1010543; omega) (by clear * - m6 m7 m8 hs1010531; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1010519 l1010526 w1010559 w1010560 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1010520 l1010527 w1010559 hR; omega)
      clear A1010558
      have l1010562 := L9 (0) (s 6 + q) (by clear * - hs1010561; omega) (by clear * - hs1010561; omega)
      have l1010563 := L9 (0) (s 6 + q - 1) (by clear * - hs1010561; omega) (by clear * - hs1010561; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p6 p0 g0 w1010542 l1010557 w1010560 l1010563; omega
      have e1 : v 1 = 1 := by clear * - j1 p6 g1 w1010519 l1010526 w1010542 l1010557 w1010560 l1010563; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p6 p0 g2 w1010542 l1010557 w1010560 l1010563; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p6 p0 g3 w1010542 l1010557 w1010560 l1010563; omega
      have e4 : v 4 = 2 := by clear * - j0 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 p6 p0 g2 g3 g5 w1010321 l1010508 w1010519 l1010526 w1010542 l1010557 w1010560 l1010563; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p6 p0 g5 w1010542 l1010557 w1010560 l1010563; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w1010519 l1010526 w1010541 l1010556 w1010560 l1010563; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p6 p0 g7 w1010542 l1010557 w1010560 l1010563; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p1 p6 p0 g8 w1010542 l1010557 w1010560 l1010563; omega
      have e9 : v 9 = 1 := by clear * - j9 p1 p6 g9 w1010520 l1010527 w1010542 l1010557 w1010560 l1010563; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have l1010564 := L7 (0) (s 1 + q) (by clear * - hs1010543; omega) (by clear * - hs1010543; omega)
      have l1010565 := L7 (0) (s 1 + q - 1) (by clear * - hs1010543; omega) (by clear * - hs1010543; omega)
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j2 j4 j5 j6 j7 k5 k7 p1 p2 p4 p5 p6 p7 g2 g4 g6 w1010321 w1010322 l1010508 l1010509 w1010541 w1010542 l1010564 l1010565; omega) with h1010566 | h1010566
      ·
        have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w1010322 l1010509 w1010541 w1010542 l1010564 l1010565; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1010541 w1010542 l1010564 l1010565; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p0 g2 w1010322 l1010509 w1010519 l1010526; omega
        have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w1010322 l1010509 w1010541 w1010542 l1010564 l1010565; omega
        have e4 : v 4 = 1 := by clear * - h1010566; omega
        have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w1010322 l1010509 w1010541 w1010542 l1010564 l1010565; omega
        have e6 : v 6 = 2 := by clear * - j0 j2 j3 j4 j5 j6 j7 k5 k7 p1 p2 p3 p4 p5 p6 p7 g2 g3 g5 g7 w1010321 w1010322 l1010508 l1010509 w1010541 w1010542 l1010564 l1010565 h1010566; omega
        have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w1010322 l1010509 w1010541 w1010542 l1010564 l1010565; omega
        have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 g2 g8 w1010322 l1010509 w1010541 w1010542 l1010564 l1010565; omega
        have e9 : v 9 = 1 := by clear * - j2 j9 p1 p2 p0 g2 g9 w1010322 l1010509 w1010520 l1010527 w1010541 w1010542 l1010564 l1010565; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
      ·
        have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w1010322 l1010509 w1010541 w1010542 l1010564 l1010565; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1010541 w1010542 l1010564 l1010565; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p0 g2 w1010322 l1010509 w1010519 l1010526; omega
        have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w1010322 l1010509 w1010541 w1010542 l1010564 l1010565; omega
        have e4 : v 4 = 2 := by clear * - h1010566; omega
        have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w1010322 l1010509 w1010541 w1010542 l1010564 l1010565; omega
        have e6 : v 6 = 1 := by clear * - j0 j2 j4 j5 j6 j7 k5 k7 p1 p2 p4 p5 p6 p7 g2 g6 w1010321 w1010322 l1010508 l1010509 w1010541 w1010542 l1010564 l1010565 h1010566; omega
        have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w1010322 l1010509 w1010541 w1010542 l1010564 l1010565; omega
        have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 g2 g8 w1010322 l1010509 w1010541 w1010542 l1010564 l1010565; omega
        have e9 : v 9 = 1 := by clear * - j2 j9 p1 p2 p0 g2 g9 w1010322 l1010509 w1010520 l1010527 w1010541 w1010542 l1010564 l1010565; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
  ·
    have l1010567 := L2 (1) (s 9 + q) (by clear * - hs1010521; omega) (by clear * - hs1010521; omega)
    have l1010568 := L2 (1) (s 9 + q - 1) (by clear * - hs1010521; omega) (by clear * - hs1010521; omega)
    exact sub1010569 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1010323 hs1010514 hs1010521

theorem sub1010510 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1010323 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1010321 := Wc (s 0) (s 0 + q) (by ring)
  have w1010322 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1010508 := L3 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m3 hs1010323; omega)
  have l1010509 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1010323; omega) (by clear * - hs1010323; omega)
  have A1010511 := loc2u (s 3 - q)
  have w1010512 := Wc (s 3 - q) (s 3) (by ring)
  have w1010513 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs1010514 : s 3 - q = (s 0 + 0 * K) := by clear * - hs1010323; omega
  clear A1010511
  have l1010515 := L0 (0) (s 3 - q) (by clear * - hs1010323; omega) (by clear * - m0 hs1010323; omega)
  have l1010516 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1010323; omega) (by clear * - hs1010323; omega)
  exact sub1010517 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1010323 hs1010514

theorem sub1010718 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1010323 : s 0 + q = (s 5 + 0 * K))
    (hs1010696 : s 5 - q = (s 0 + 0 * K))
    (hs1010703 : s 0 - q = (s 7 - 1 * K))
    (hs1010715 : s 7 + q = (s 0 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1010321 := Wc (s 0) (s 0 + q) (by ring)
  have w1010322 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1010690 := L5 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m5 hs1010323; omega)
  have l1010691 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1010323; omega) (by clear * - hs1010323; omega)
  have w1010694 := Wc (s 5 - q) (s 5) (by ring)
  have w1010695 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have l1010697 := L0 (0) (s 5 - q) (by clear * - hs1010323; omega) (by clear * - m0 hs1010323; omega)
  have l1010698 := L9 (-1) (s 5 - q - 1) (by clear * - m9 hlast hs1010323; omega) (by clear * - hs1010323; omega)
  have w1010701 := Wc (s 0 - q) (s 0) (by ring)
  have w1010702 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1010709 := L7 (-1) (s 0 - q) (by clear * - hs1010703; omega) (by clear * - m7 hs1010703; omega)
  have l1010710 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1010703; omega) (by clear * - hs1010703; omega)
  have w1010713 := Wc (s 7) (s 7 + q) (by ring)
  have w1010714 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l1010716 := L0 (1) (s 7 + q) (by clear * - hs1010703; omega) (by clear * - m0 hs1010703; omega)
  have l1010717 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs1010703; omega) (by clear * - hs1010703; omega)
  have A1010719 := loc2t (s 5 + q)
  have w1010720 := Wc (s 5) (s 5 + q) (by ring)
  have w1010721 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs1010722 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) ∨ s 5 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010719 (by clear * - hA m0 m1 m2 m3 m4 hs1010323 hs1010703; omega) (by clear * - m5 m6 hs1010703; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j8 p8 p0 g0 g5 g8 w1010701 l1010709 w1010720 w1010721 hR; omega); (next => clear * - hR; omega)
  clear A1010719
  rcases hs1010722 with hs1010722 | hs1010722 | hs1010722 | hs1010722
  ·
    have l1010723 := L7 (0) (s 5 + q) (by clear * - hs1010722; omega) (by clear * - hs1010722; omega)
    have l1010724 := L7 (0) (s 5 + q - 1) (by clear * - hs1010722; omega) (by clear * - hs1010722; omega)
    have A1010725 := loc2u (s 8 - q)
    have w1010726 := Wc (s 8 - q) (s 8) (by ring)
    have w1010727 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs1010728 : ((s 5 + 0 * K) < s 8 - q ∧ s 8 - q < (s 6 + 0 * K)) := by have hR := rU_32_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010725 (by clear * - hs1010722; omega) (by clear * - m8 m9 hlast hs1010703; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 j8 p6 p8 g6 g8 w1010720 l1010723 w1010726 hR; omega); (next => clear * - j6 j8 p6 p8 g6 g8 w1010720 l1010723 w1010726 hR; omega)
    clear A1010725
    have l1010729 := L5 (0) (s 8 - q) (by clear * - hs1010722; omega) (by clear * - hs1010728; omega)
    have l1010730 := L5 (0) (s 8 - q - 1) (by clear * - hs1010722; omega) (by clear * - hs1010728; omega)
    have A1010731 := loc2t (s 6 + q)
    have w1010732 := Wc (s 6) (s 6 + q) (by ring)
    have w1010733 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1010734 : s 6 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010731 (by clear * - hs1010728; omega) (by clear * - m6 hs1010715; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j8 p6 p8 g6 g8 w1010720 l1010723 w1010732 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A1010731
    rcases hs1010734 with hs1010734 | hs1010734
    ·
      have l1010735 := L9 (0) (s 6 + q) (by clear * - hs1010734; omega) (by clear * - m6 hs1010703; omega)
      have l1010736 := L8 (0) (s 6 + q - 1) (by clear * - hs1010728; omega) (by clear * - hs1010734; omega)
      have A1010737 := loc2u (s 9 - q)
      have w1010738 := Wc (s 9 - q) (s 9) (by ring)
      have w1010739 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
      have hs1010740 : s 9 - q = (s 6 + 0 * K) := by clear * - hs1010734; omega
      clear A1010737
      have l1010741 := L6 (0) (s 9 - q) (by clear * - hs1010734; omega) (by clear * - m9 hlast hs1010703; omega)
      have l1010742 := L5 (0) (s 9 - q - 1) (by clear * - m8 hs1010722; omega) (by clear * - hs1010734; omega)
      have A1010743 := loc2t (s 9 + q)
      have w1010744 := Wc (s 9) (s 9 + q) (by ring)
      have w1010745 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      have hs1010746 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) ∨ s 9 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) ∨ s 9 + q = (s 4 + 1 * K) := by have hR := rT_22_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010743 (by clear * - m7 m8 hs1010703; omega) (by clear * - m9 hlast hs1010323; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p8 p9 g1 g8 w1010701 l1010709 w1010745 hR; omega); (next => clear * - j2 j5 j8 p2 p5 p8 p9 p0 g2 g5 g8 w1010322 l1010691 w1010720 l1010723 w1010744 w1010745 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j6 j8 p3 p6 p8 p9 p0 g3 g6 g8 w1010702 l1010710 w1010720 l1010723 w1010744 w1010745 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j8 p5 p8 p9 g5 g8 w1010720 l1010723 w1010745 hR; omega)
      clear A1010743
      rcases hs1010746 with hs1010746 | hs1010746 | hs1010746 | hs1010746 | hs1010746
      ·
        have l1010747 := L0 (1) (s 9 + q) (by clear * - hs1010746; omega) (by clear * - hs1010746; omega)
        have l1010748 := L0 (1) (s 9 + q - 1) (by clear * - hs1010746; omega) (by clear * - hs1010746; omega)
        rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p5 p0 g1 g4 w1010701 l1010709 w1010721 l1010724 w1010744 l1010747; omega) with h1010749 | h1010749
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010744 l1010747; omega
          have e1 : v 1 = 1 := by clear * - h1010749; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010744 l1010747; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010744 l1010747; omega
          have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j8 k2 k3 p1 p2 p3 p4 p5 p8 p9 p0 g2 g3 g5 g8 w1010701 l1010709 w1010720 w1010721 l1010723 l1010724 w1010744 w1010745 l1010747 l1010748 h1010749; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010744 l1010747; omega
          have e6 : v 6 = 1 := by clear * - j0 j6 j7 k7 p6 p7 p0 g6 w1010720 l1010723 w1010744 l1010747; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010744 l1010747; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010744 l1010747; omega
          have e9 : v 9 = 1 := by clear * - j9 g9 w1010744 w1010745 l1010747 l1010748; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010744 l1010747; omega
          have e1 : v 1 = 2 := by clear * - h1010749; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010744 l1010747; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010744 l1010747; omega
          have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p5 p0 g4 w1010701 l1010709 w1010721 l1010724 w1010744 l1010747 h1010749; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010744 l1010747; omega
          have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j6 k2 k3 p1 p2 p3 p4 p5 p6 p0 g4 g6 w1010702 l1010710 w1010720 w1010721 l1010723 l1010724 w1010744 l1010747 h1010749; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010744 l1010747; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010744 l1010747; omega
          have e9 : v 9 = 1 := by clear * - j9 g9 w1010744 w1010745 l1010747 l1010748; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
      ·
        have l1010750 := L1 (1) (s 9 + q) (by clear * - hs1010746; omega) (by clear * - m1 hs1010746; omega)
        have l1010751 := L0 (1) (s 9 + q - 1) (by clear * - m7 m8 hs1010703; omega) (by clear * - hs1010746; omega)
        have A1010752 := loc2t (s 1 + q)
        have w1010753 := Wc (s 1) (s 1 + q) (by ring)
        have w1010754 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs1010755 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m8 hs1010323 hs1010703 hs1010722 hs1010746; omega
        clear A1010752
        have l1010756 := L7 (0) (s 1 + q) (by clear * - hs1010755; omega) (by clear * - hs1010755; omega)
        have l1010757 := L7 (0) (s 1 + q - 1) (by clear * - hs1010755; omega) (by clear * - hs1010755; omega)
        have A1010758 := loc2t (s 2 + q)
        have w1010759 := Wc (s 2) (s 2 + q) (by ring)
        have w1010760 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
        have hs1010761 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 hs1010722 hs1010755; omega
        clear A1010758
        have l1010762 := L7 (0) (s 2 + q) (by clear * - hs1010761; omega) (by clear * - hs1010761; omega)
        have l1010763 := L7 (0) (s 2 + q - 1) (by clear * - hs1010761; omega) (by clear * - hs1010761; omega)
        have A1010764 := loc2t (s 3 + q)
        have w1010765 := Wc (s 3) (s 3 + q) (by ring)
        have w1010766 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010764 (by clear * - m1 m2 hs1010755; omega) (by clear * - m3 m4 hs1010722; omega); clear * - j2 j3 p2 p3 g2 g3 w1010753 l1010756 w1010765 hR; omega)
      ·
        have l1010767 := L2 (1) (s 9 + q) (by clear * - hs1010746; omega) (by clear * - hs1010746; omega)
        have l1010768 := L2 (1) (s 9 + q - 1) (by clear * - hs1010746; omega) (by clear * - hs1010746; omega)
        have e0 : v 0 = -1 := by clear * - j0 j8 p8 p9 p0 g0 g8 w1010701 l1010709 w1010744 w1010745 l1010767 l1010768; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j8 k2 p1 p2 p8 p9 p0 g1 g8 w1010701 l1010709 w1010744 w1010745 l1010767 l1010768; omega
        have e2 : v 2 = -1 := by clear * - j0 j8 k2 p8 p9 p0 g2 g8 w1010701 l1010709 w1010744 w1010745 l1010767 l1010768; omega
        have e3 : v 3 = -1 := by clear * - j0 j8 k3 p8 p9 p0 g3 g8 w1010701 l1010709 w1010744 w1010745 l1010767 l1010768; omega
        have e4 : v 4 = 2 := by clear * - j0 j3 j4 j5 j8 k3 p3 p4 p5 p8 p9 p0 g3 g5 g8 w1010701 l1010709 w1010720 w1010721 l1010723 l1010724 w1010744 w1010745 l1010767 l1010768; omega
        have e5 : v 5 = -1 := by clear * - j5 g5 w1010720 w1010721 l1010723 l1010724; omega
        have e6 : v 6 = 1 := by clear * - j6 j8 p6 p8 p9 p0 g6 g8 w1010702 l1010710 w1010720 l1010723 w1010744 w1010745 l1010767 l1010768; omega
        have e7 : v 7 = -1 := by clear * - j0 j8 k7 p8 p9 p0 g7 g8 w1010701 l1010709 w1010744 w1010745 l1010767 l1010768; omega
        have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1010720 l1010723 w1010726 l1010729; omega
        have e9 : v 9 = 1 := by clear * - j9 g9 w1010744 w1010745 l1010767 l1010768; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
      ·
        have l1010769 := L3 (1) (s 9 + q) (by clear * - hs1010746; omega) (by clear * - hs1010746; omega)
        have l1010770 := L3 (1) (s 9 + q - 1) (by clear * - hs1010746; omega) (by clear * - hs1010746; omega)
        have e0 : v 0 = -1 := by clear * - j0 j4 p4 p5 p0 g0 g4 w1010701 l1010709 w1010721 l1010724 w1010744 l1010769; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p5 p0 g2 g3 g4 w1010701 l1010709 w1010721 l1010724 w1010744 l1010769; omega
        have e2 : v 2 = -1 := by clear * - j0 j4 k2 p4 p5 p0 g2 g4 w1010701 l1010709 w1010721 l1010724 w1010744 l1010769; omega
        have e3 : v 3 = -1 := by clear * - j0 j4 k3 p4 p5 p0 g3 g4 w1010701 l1010709 w1010721 l1010724 w1010744 l1010769; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 p0 g4 w1010322 l1010691 w1010744 l1010769; omega
        have e5 : v 5 = -1 := by clear * - j0 j4 k5 p4 p5 p0 g4 g5 w1010701 l1010709 w1010721 l1010724 w1010744 l1010769; omega
        have e6 : v 6 = 1 := by clear * - j4 j6 p4 p5 p6 p0 g4 g6 w1010702 l1010710 w1010720 w1010721 l1010723 l1010724 w1010744 l1010769; omega
        have e7 : v 7 = -1 := by clear * - j0 j4 k7 p4 p5 p0 g4 g7 w1010701 l1010709 w1010721 l1010724 w1010744 l1010769; omega
        have e8 : v 8 = -1 := by clear * - j0 j4 k8 p4 p5 p0 g4 g8 w1010701 l1010709 w1010721 l1010724 w1010744 l1010769; omega
        have e9 : v 9 = 1 := by clear * - j4 j9 p4 p5 p9 g4 g9 w1010720 w1010721 l1010723 l1010724 w1010726 l1010729 w1010744 l1010769; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
      ·
        have l1010771 := L4 (1) (s 9 + q) (by clear * - hs1010746; omega) (by clear * - m4 hs1010746; omega)
        have l1010772 := L3 (1) (s 9 + q - 1) (by clear * - m3 hs1010746; omega) (by clear * - hs1010746; omega)
        have A1010773 := loc2t (s 4 + q)
        have w1010774 := Wc (s 4) (s 4 + q) (by ring)
        have w1010775 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
        have hs1010776 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hA m4 m8 hs1010323 hs1010703 hs1010722 hs1010746; omega
        clear A1010773
        have l1010777 := L7 (0) (s 4 + q) (by clear * - hs1010776; omega) (by clear * - hs1010776; omega)
        have l1010778 := L7 (0) (s 4 + q - 1) (by clear * - hs1010776; omega) (by clear * - hs1010776; omega)
        have A1010779 := loc2t (s 1 + q)
        have w1010780 := Wc (s 1) (s 1 + q) (by ring)
        have w1010781 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs1010782 : s 1 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010779 (by clear * - m0 hs1010323; omega) (by clear * - m1 m2 m3 m4 hs1010722; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 j5 p2 p3 p4 g2 g3 g5 w1010721 l1010724 w1010775 l1010778 w1010780 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1010775 l1010778 w1010780 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1010775 l1010778 w1010780 hR; omega)
        clear A1010779
        rcases hs1010782 with hs1010782 | hs1010782
        ·
          have l1010783 := L6 (0) (s 1 + q) (by clear * - hs1010782; omega) (by clear * - m6 hs1010782; omega)
          have l1010784 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs1010323; omega) (by clear * - hs1010782; omega)
          have A1010785 := loc2u (s 1 - q)
          have w1010786 := Wc (s 1 - q) (s 1) (by ring)
          have w1010787 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
          exfalso; (have hR := rU_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010785 (by clear * - m0 hs1010715; omega) (by clear * - hA m6 hs1010323 hs1010715 hs1010722 hs1010782; omega); clear * - j2 j3 p2 p3 p4 g2 g3 w1010775 l1010778 w1010786 hR; omega)
        ·
          have l1010788 := L6 (0) (s 1 + q) (by clear * - hs1010782; omega) (by clear * - hs1010782; omega)
          have l1010789 := L6 (0) (s 1 + q - 1) (by clear * - hs1010782; omega) (by clear * - hs1010782; omega)
          have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1010702 l1010710 w1010781 l1010789; omega
          have e1 : v 1 = 1 := by clear * - j1 g1 w1010780 w1010781 l1010788 l1010789; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w1010702 l1010710 w1010781 l1010789; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w1010702 l1010710 w1010781 l1010789; omega
          have e4 : v 4 = 1 := by clear * - j4 p5 g4 w1010721 l1010724 w1010775 l1010778; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w1010702 l1010710 w1010781 l1010789; omega
          have e6 : v 6 = 1 := by clear * - j6 p1 p6 g6 w1010321 l1010690 w1010781 l1010789; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w1010702 l1010710 w1010781 l1010789; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1010702 l1010710 w1010781 l1010789; omega
          have e9 : v 9 = 2 := by clear * - j0 j2 j3 j8 j9 p1 p2 p3 p4 p5 p8 p9 p0 g0 g2 g3 g8 w1010322 l1010691 w1010720 w1010721 l1010723 l1010724 w1010726 l1010729 w1010775 l1010778 w1010780 w1010781 l1010788 l1010789; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T55
    ·
      have l1010790 := L9 (0) (s 6 + q) (by clear * - hs1010734; omega) (by clear * - hs1010734; omega)
      have l1010791 := L9 (0) (s 6 + q - 1) (by clear * - hs1010734; omega) (by clear * - hs1010734; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p5 p6 p0 g1 g4 w1010321 l1010690 w1010701 l1010709 w1010721 l1010724 w1010733 l1010791; omega) with h1010792 | h1010792
      ·
        have e0 : v 0 = -1 := by clear * - j0 p6 p0 g0 w1010321 l1010690 w1010733 l1010791; omega
        have e1 : v 1 = 1 := by clear * - h1010792; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p6 p0 g2 w1010321 l1010690 w1010733 l1010791; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p6 p0 g3 w1010321 l1010690 w1010733 l1010791; omega
        have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 p6 p0 g2 g3 g5 w1010321 l1010690 w1010720 w1010721 l1010723 l1010724 w1010733 l1010791 h1010792; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p6 p0 g5 w1010321 l1010690 w1010733 l1010791; omega
        have e6 : v 6 = 1 := by clear * - j6 p0 g6 w1010702 l1010710 w1010733 l1010791; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p6 p0 g7 w1010321 l1010690 w1010733 l1010791; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p6 p0 g8 w1010321 l1010690 w1010733 l1010791; omega
        have e9 : v 9 = 1 := by clear * - j9 p6 p9 g9 w1010726 l1010729 w1010733 l1010791; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
      ·
        have e0 : v 0 = -1 := by clear * - j0 p6 p0 g0 w1010321 l1010690 w1010733 l1010791; omega
        have e1 : v 1 = 2 := by clear * - h1010792; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p6 p0 g2 w1010321 l1010690 w1010733 l1010791; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p6 p0 g3 w1010321 l1010690 w1010733 l1010791; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p5 p6 p0 g4 w1010321 l1010690 w1010701 l1010709 w1010721 l1010724 w1010733 l1010791 h1010792; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p6 p0 g5 w1010321 l1010690 w1010733 l1010791; omega
        have e6 : v 6 = 1 := by clear * - j6 p0 g6 w1010702 l1010710 w1010733 l1010791; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p6 p0 g7 w1010321 l1010690 w1010733 l1010791; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p6 p0 g8 w1010321 l1010690 w1010733 l1010791; omega
        have e9 : v 9 = 1 := by clear * - j9 p6 p9 g9 w1010726 l1010729 w1010733 l1010791; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
  ·
    have l1010793 := L8 (0) (s 5 + q) (by clear * - hs1010722; omega) (by clear * - m8 hs1010722; omega)
    have l1010794 := L7 (0) (s 5 + q - 1) (by clear * - hA m0 m1 m2 m3 m4 hs1010323 hs1010703; omega) (by clear * - hs1010722; omega)
    have A1010795 := loc2t (s 6 + q)
    have w1010796 := Wc (s 6) (s 6 + q) (by ring)
    have w1010797 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1010798 : s 6 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010795 (by clear * - m5 hs1010722; omega) (by clear * - m6 hs1010715; omega); rcases hR with hR | hR | hR; (next => clear * - j7 j8 p7 p8 g7 g8 w1010796 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A1010795
    rcases hs1010798 with hs1010798 | hs1010798
    ·
      have l1010799 := L9 (0) (s 6 + q) (by clear * - hs1010798; omega) (by clear * - m6 hs1010703; omega)
      have l1010800 := L8 (0) (s 6 + q - 1) (by clear * - m5 hs1010722; omega) (by clear * - hs1010798; omega)
      have A1010801 := loc2u (s 8 - q)
      have w1010802 := Wc (s 8 - q) (s 8) (by ring)
      have w1010803 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
      have hs1010804 : s 8 - q = (s 5 + 0 * K) := by clear * - hs1010722; omega
      clear A1010801
      have l1010805 := L5 (0) (s 8 - q) (by clear * - hs1010722; omega) (by clear * - m5 hs1010722; omega)
      have l1010806 := L4 (0) (s 8 - q - 1) (by clear * - m4 hs1010722; omega) (by clear * - hs1010722; omega)
      have A1010807 := loc2u (s 9 - q)
      have w1010808 := Wc (s 9 - q) (s 9) (by ring)
      have w1010809 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
      have hs1010810 : s 9 - q = (s 6 + 0 * K) := by clear * - hs1010798; omega
      clear A1010807
      have l1010811 := L6 (0) (s 9 - q) (by clear * - hs1010798; omega) (by clear * - m9 hlast hs1010703; omega)
      have l1010812 := L5 (0) (s 9 - q - 1) (by clear * - m8 hs1010722; omega) (by clear * - hs1010798; omega)
      have A1010813 := loc2t (s 9 + q)
      have w1010814 := Wc (s 9) (s 9 + q) (by ring)
      have w1010815 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      have hs1010816 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) ∨ s 9 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) ∨ s 9 + q = (s 4 + 1 * K) ∨ ((s 4 + 1 * K) < s 9 + q ∧ s 9 + q < (s 5 + 1 * K)) := by have hR := rT_22_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010813 (by clear * - m7 m8 hs1010703; omega) (by clear * - m9 hlast hs1010323; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p8 p9 g1 g8 w1010701 l1010709 w1010815 hR; omega); (next => clear * - j0 j2 j8 p2 p8 p9 p0 g0 g2 g8 w1010701 l1010709 w1010814 w1010815 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j8 p3 p8 p9 p0 g0 g3 g8 w1010701 l1010709 w1010814 w1010815 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1010813
      rcases hs1010816 with hs1010816 | hs1010816 | hs1010816 | hs1010816 | hs1010816 | hs1010816
      ·
        have l1010817 := L0 (1) (s 9 + q) (by clear * - hs1010816; omega) (by clear * - hs1010816; omega)
        have l1010818 := L0 (1) (s 9 + q - 1) (by clear * - hs1010816; omega) (by clear * - hs1010816; omega)
        rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p5 p0 g1 g4 w1010701 l1010709 w1010721 l1010794 w1010814 l1010817; omega) with h1010819 | h1010819
        ·
          rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p5 p0 g1 g4 w1010701 l1010709 w1010721 l1010794 w1010814 l1010817; omega) with h1010820 | h1010820
          ·
            have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010814 l1010817; omega
            have e1 : v 1 = 1 := by clear * - h1010819; omega
            have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010814 l1010817; omega
            have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010814 l1010817; omega
            have e4 : v 4 = 1 := by clear * - h1010820; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010814 l1010817; omega
            have e6 : v 6 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 g2 g3 g5 g7 g8 w1010322 l1010691 w1010701 l1010709 w1010815 l1010818 h1010819 h1010820; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010814 l1010817; omega
            have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010814 l1010817; omega
            have e9 : v 9 = 1 := by clear * - j1 j2 j3 j4 j9 p1 p2 p3 p4 p0 g2 g3 g9 w1010322 l1010691 w1010815 l1010818 h1010819 h1010820; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
          ·
            have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010814 l1010817; omega
            have e1 : v 1 = 1 := by clear * - h1010819; omega
            have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010814 l1010817; omega
            have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010814 l1010817; omega
            have e4 : v 4 = 2 := by clear * - h1010820; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010814 l1010817; omega
            have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 p0 g1 g6 w1010702 l1010710 w1010814 l1010817 h1010820; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010814 l1010817; omega
            have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010814 l1010817; omega
            have e9 : v 9 = 1 := by clear * - j9 g9 w1010814 w1010815 l1010817 l1010818; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010814 l1010817; omega
          have e1 : v 1 = 2 := by clear * - h1010819; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010814 l1010817; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010814 l1010817; omega
          have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p5 p0 g4 w1010701 l1010709 w1010721 l1010794 w1010814 l1010817 h1010819; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010814 l1010817; omega
          have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 p0 g4 g6 w1010702 l1010710 w1010814 l1010817 h1010819; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010814 l1010817; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010814 l1010817; omega
          have e9 : v 9 = 1 := by clear * - j9 g9 w1010814 w1010815 l1010817 l1010818; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
      ·
        have l1010821 := L1 (1) (s 9 + q) (by clear * - hs1010816; omega) (by clear * - m1 hs1010816; omega)
        have l1010822 := L0 (1) (s 9 + q - 1) (by clear * - m7 m8 hs1010715; omega) (by clear * - hs1010816; omega)
        have A1010823 := loc2t (s 1 + q)
        have w1010824 := Wc (s 1) (s 1 + q) (by ring)
        have w1010825 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs1010826 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_15_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010823 (by clear * - hA m8 hs1010323 hs1010703 hs1010722 hs1010816; omega) (by clear * - m1 m2 m3 m4 hs1010722; omega); rcases hR with hR | hR; (next => clear * - j1 j7 p7 g1 g7 w1010824 w1010825 hR; omega); (next => clear * - hR; omega)
        clear A1010823
        have l1010827 := L7 (0) (s 1 + q) (by clear * - hs1010826; omega) (by clear * - hs1010826; omega)
        have l1010828 := L7 (0) (s 1 + q - 1) (by clear * - hs1010826; omega) (by clear * - hs1010826; omega)
        have A1010829 := loc2t (s 2 + q)
        have w1010830 := Wc (s 2) (s 2 + q) (by ring)
        have w1010831 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
        have hs1010832 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 hs1010722 hs1010826; omega
        clear A1010829
        have l1010833 := L7 (0) (s 2 + q) (by clear * - hs1010832; omega) (by clear * - hs1010832; omega)
        have l1010834 := L7 (0) (s 2 + q - 1) (by clear * - hs1010832; omega) (by clear * - hs1010832; omega)
        have A1010835 := loc2t (s 3 + q)
        have w1010836 := Wc (s 3) (s 3 + q) (by ring)
        have w1010837 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010835 (by clear * - m1 m2 hs1010826; omega) (by clear * - m3 m4 hs1010722; omega); clear * - j2 j3 p2 p3 g2 g3 w1010824 l1010827 w1010836 hR; omega)
      ·
        have l1010838 := L2 (1) (s 9 + q) (by clear * - hs1010816; omega) (by clear * - hs1010816; omega)
        have l1010839 := L2 (1) (s 9 + q - 1) (by clear * - hs1010816; omega) (by clear * - hs1010816; omega)
        rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j3 j4 k3 p3 p4 p5 p0 g4 w1010701 l1010709 w1010721 l1010794 w1010814 l1010838; omega) with h1010840 | h1010840
        ·
          have e0 : v 0 = -1 := by clear * - j0 j8 p8 p9 p0 g0 g8 w1010701 l1010709 w1010814 w1010815 l1010838 l1010839; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j8 k2 p1 p2 p3 p4 p8 p9 g1 g3 g8 w1010322 l1010691 w1010701 l1010709 w1010815 l1010839 h1010840; omega
          have e2 : v 2 = -1 := by clear * - j0 j8 k2 p8 p9 p0 g2 g8 w1010701 l1010709 w1010814 w1010815 l1010838 l1010839; omega
          have e3 : v 3 = -1 := by clear * - j0 j3 j4 k3 p3 p4 p9 g3 w1010321 w1010322 l1010690 l1010691 w1010720 l1010793 w1010815 l1010839 h1010840; omega
          have e4 : v 4 = 1 := by clear * - h1010840; omega
          have e5 : v 5 = -1 := by clear * - j0 j5 k5 p9 p0 g5 w1010701 l1010709 w1010720 w1010721 l1010793 l1010794 w1010814 w1010815 l1010838 l1010839; omega
          have e6 : v 6 = 2 := by clear * - j0 j3 j4 j5 j6 j7 j8 k7 p3 p4 p5 p6 p7 p8 p9 g3 g5 g7 g8 w1010321 w1010322 l1010690 l1010691 w1010701 l1010709 w1010815 l1010839 h1010840; omega
          have e7 : v 7 = -1 := by clear * - j0 j8 k7 p8 p9 p0 g7 g8 w1010701 l1010709 w1010814 w1010815 l1010838 l1010839; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 p9 p0 g8 w1010701 l1010709 w1010814 w1010815 l1010838 l1010839; omega
          have e9 : v 9 = 1 := by clear * - j3 j4 j9 p3 p4 p0 g3 g9 w1010322 l1010691 w1010815 l1010839 h1010840; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
        ·
          have e0 : v 0 = -1 := by clear * - j0 j8 p8 p9 p0 g0 g8 w1010701 l1010709 w1010814 w1010815 l1010838 l1010839; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j8 k2 p1 p2 p8 p9 p0 g1 g8 w1010701 l1010709 w1010814 w1010815 l1010838 l1010839; omega
          have e2 : v 2 = -1 := by clear * - j0 j8 k2 p8 p9 p0 g2 g8 w1010701 l1010709 w1010814 w1010815 l1010838 l1010839; omega
          have e3 : v 3 = -1 := by clear * - j0 j8 k3 p8 p9 p0 g3 g8 w1010701 l1010709 w1010814 w1010815 l1010838 l1010839; omega
          have e4 : v 4 = 2 := by clear * - h1010840; omega
          have e5 : v 5 = -1 := by clear * - j0 j5 k5 p9 p0 g5 w1010701 l1010709 w1010720 w1010721 l1010793 l1010794 w1010814 w1010815 l1010838 l1010839; omega
          have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j8 k3 k5 p3 p4 p5 p6 p8 p9 p0 g6 g8 w1010701 w1010702 l1010709 l1010710 w1010814 w1010815 l1010838 l1010839 h1010840; omega
          have e7 : v 7 = -1 := by clear * - j0 j8 k7 p8 p9 p0 g7 g8 w1010701 l1010709 w1010814 w1010815 l1010838 l1010839; omega
          have e8 : v 8 = -1 := by clear * - j0 j3 j4 j8 k8 p3 p4 p8 p9 g3 g8 w1010322 l1010691 w1010701 l1010709 w1010815 l1010839 h1010840; omega
          have e9 : v 9 = 1 := by clear * - j9 g9 w1010814 w1010815 l1010838 l1010839; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
      ·
        have l1010841 := L3 (1) (s 9 + q) (by clear * - hs1010816; omega) (by clear * - hs1010816; omega)
        have l1010842 := L3 (1) (s 9 + q - 1) (by clear * - hs1010816; omega) (by clear * - hs1010816; omega)
        have e0 : v 0 = -1 := by clear * - j0 j4 p4 p5 p0 g0 g4 w1010701 l1010709 w1010721 l1010794 w1010814 l1010841; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p5 p0 g2 g3 g4 w1010701 l1010709 w1010721 l1010794 w1010814 l1010841; omega
        have e2 : v 2 = -1 := by clear * - j0 j4 k2 p4 p5 p0 g2 g4 w1010701 l1010709 w1010721 l1010794 w1010814 l1010841; omega
        have e3 : v 3 = -1 := by clear * - j0 j4 k3 p4 p5 p0 g3 g4 w1010701 l1010709 w1010721 l1010794 w1010814 l1010841; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 p0 g4 w1010322 l1010691 w1010814 l1010841; omega
        have e5 : v 5 = -1 := by clear * - j0 j4 k5 p4 p5 p0 g4 g5 w1010701 l1010709 w1010721 l1010794 w1010814 l1010841; omega
        have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 k5 p4 p5 p6 p0 g4 g6 w1010701 w1010702 l1010709 l1010710 w1010721 l1010794 w1010814 l1010841; omega
        have e7 : v 7 = -1 := by clear * - j0 j4 k7 p4 p5 p0 g4 g7 w1010701 l1010709 w1010721 l1010794 w1010814 l1010841; omega
        have e8 : v 8 = -1 := by clear * - j0 j4 k8 p4 p5 p0 g4 g8 w1010701 l1010709 w1010721 l1010794 w1010814 l1010841; omega
        have e9 : v 9 = 1 := by clear * - j0 j4 j8 j9 k8 p4 p5 p8 p9 p0 g4 g9 w1010701 l1010709 w1010721 l1010794 w1010814 l1010841; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
      ·
        have l1010843 := L4 (1) (s 9 + q) (by clear * - hs1010816; omega) (by clear * - m9 hlast hs1010323; omega)
        have l1010844 := L3 (1) (s 9 + q - 1) (by clear * - m3 hs1010816; omega) (by clear * - hs1010816; omega)
        have A1010845 := loc2t (s 4 + q)
        have w1010846 := Wc (s 4) (s 4 + q) (by ring)
        have w1010847 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
        have hs1010848 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by have hR := rT_15_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010845 (by clear * - hA m8 hs1010323 hs1010703 hs1010722 hs1010816; omega) (by clear * - m4 hs1010722; omega); rcases hR with hR | hR; (next => clear * - j0 j4 j5 j6 k5 p5 p6 g4 g6 w1010701 w1010702 l1010709 l1010710 w1010721 l1010794 w1010847 hR; omega); (next => clear * - hR; omega)
        clear A1010845
        have l1010849 := L7 (0) (s 4 + q) (by clear * - hs1010848; omega) (by clear * - hs1010848; omega)
        have l1010850 := L7 (0) (s 4 + q - 1) (by clear * - hs1010848; omega) (by clear * - hs1010848; omega)
        have A1010851 := loc2t (s 1 + q)
        have w1010852 := Wc (s 1) (s 1 + q) (by ring)
        have w1010853 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs1010854 : s 1 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010851 (by clear * - m0 hs1010323; omega) (by clear * - m1 m2 m3 hs1010848; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 j5 p2 p3 p4 g2 g3 g5 w1010721 l1010794 w1010847 l1010850 w1010852 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1010847 l1010850 w1010852 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1010847 l1010850 w1010852 hR; omega)
        clear A1010851
        rcases hs1010854 with hs1010854 | hs1010854
        ·
          have l1010855 := L6 (0) (s 1 + q) (by clear * - hs1010854; omega) (by clear * - m6 hs1010854; omega)
          have l1010856 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs1010323; omega) (by clear * - hs1010854; omega)
          have A1010857 := loc2u (s 1 - q)
          have w1010858 := Wc (s 1 - q) (s 1) (by ring)
          have w1010859 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
          exfalso; (have hR := rU_16_17 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010857 (by clear * - m0 hs1010703; omega) (by clear * - hA hs1010798 hs1010816 hs1010848 hs1010854; omega); rcases hR with hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1010847 l1010850 w1010858 hR; omega); (next => clear * - j2 j3 p2 p3 p9 g2 g3 w1010815 l1010844 w1010858 hR; omega))
        ·
          have l1010860 := L6 (0) (s 1 + q) (by clear * - hs1010854; omega) (by clear * - hs1010854; omega)
          have l1010861 := L6 (0) (s 1 + q - 1) (by clear * - hs1010854; omega) (by clear * - hs1010854; omega)
          have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1010702 l1010710 w1010853 l1010861; omega
          have e1 : v 1 = 1 := by clear * - j1 g1 w1010852 w1010853 l1010860 l1010861; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w1010702 l1010710 w1010853 l1010861; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w1010702 l1010710 w1010853 l1010861; omega
          have e4 : v 4 = 1 := by clear * - j4 p5 g4 w1010721 l1010794 w1010847 l1010850; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w1010702 l1010710 w1010853 l1010861; omega
          have e6 : v 6 = 1 := by clear * - j6 p1 p6 g6 w1010321 l1010690 w1010853 l1010861; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w1010702 l1010710 w1010853 l1010861; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1010702 l1010710 w1010853 l1010861; omega
          have e9 : v 9 = 2 := by clear * - j0 j2 j3 j8 j9 p1 p2 p3 p4 p5 p8 p9 p0 g0 g2 g3 g8 w1010322 l1010691 w1010721 l1010794 w1010815 l1010844 w1010847 l1010850 w1010852 w1010853 l1010860 l1010861; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T55
      ·
        have l1010862 := L4 (1) (s 9 + q) (by clear * - hs1010816; omega) (by clear * - hs1010816; omega)
        have l1010863 := L4 (1) (s 9 + q - 1) (by clear * - hs1010816; omega) (by clear * - hs1010816; omega)
        have e0 : v 0 = -1 := by clear * - j0 j8 p8 p9 g0 g8 w1010322 l1010691 w1010701 l1010709 w1010815 l1010863; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j8 k2 k3 p1 p2 p3 p4 p8 p9 g1 g4 g8 w1010322 l1010691 w1010701 l1010709 w1010815 l1010863; omega
        have e2 : v 2 = -1 := by clear * - j0 j8 k2 p8 p9 g2 g8 w1010322 l1010691 w1010701 l1010709 w1010815 l1010863; omega
        have e3 : v 3 = -1 := by clear * - j0 j8 k3 p8 p9 g3 g8 w1010322 l1010691 w1010701 l1010709 w1010815 l1010863; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j8 k2 k3 p1 p2 p3 p4 p8 p9 g1 g4 g8 w1010322 l1010691 w1010701 l1010709 w1010815 l1010863; omega
        have e5 : v 5 = -1 := by clear * - j5 p5 p9 g5 w1010720 l1010793 w1010815 l1010863; omega
        have e6 : v 6 = 2 := by clear * - j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 p9 g5 g7 g8 w1010321 w1010322 l1010690 l1010691 w1010701 l1010709 w1010815 l1010863; omega
        have e7 : v 7 = -1 := by clear * - j0 j8 k7 p8 p9 g7 g8 w1010322 l1010691 w1010701 l1010709 w1010815 l1010863; omega
        have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 p9 g8 w1010322 l1010691 w1010701 l1010709 w1010815 l1010863; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1010322 l1010691 w1010815 l1010863; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
    ·
      have l1010864 := L9 (0) (s 6 + q) (by clear * - hs1010798; omega) (by clear * - hs1010798; omega)
      have l1010865 := L9 (0) (s 6 + q - 1) (by clear * - hs1010798; omega) (by clear * - hs1010798; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p5 p6 p0 g1 g4 w1010321 l1010690 w1010701 l1010709 w1010721 l1010794 w1010797 l1010865; omega) with h1010866 | h1010866
      ·
        have e0 : v 0 = -1 := by clear * - j0 p6 p0 g0 w1010321 l1010690 w1010797 l1010865; omega
        have e1 : v 1 = 1 := by clear * - h1010866; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p6 p0 g2 w1010321 l1010690 w1010797 l1010865; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p6 p0 g3 w1010321 l1010690 w1010797 l1010865; omega
        have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 p6 p0 g2 g3 g5 w1010701 l1010709 w1010721 l1010794 w1010797 l1010865 h1010866; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p6 p0 g5 w1010321 l1010690 w1010797 l1010865; omega
        have e6 : v 6 = 1 := by clear * - j6 p0 g6 w1010702 l1010710 w1010797 l1010865; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p6 p0 g7 w1010321 l1010690 w1010797 l1010865; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p6 p0 g8 w1010321 l1010690 w1010797 l1010865; omega
        have e9 : v 9 = 1 := by clear * - j9 p6 p9 g9 w1010720 l1010793 w1010797 l1010865; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
      ·
        have e0 : v 0 = -1 := by clear * - j0 p6 p0 g0 w1010321 l1010690 w1010797 l1010865; omega
        have e1 : v 1 = 2 := by clear * - h1010866; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p6 p0 g2 w1010321 l1010690 w1010797 l1010865; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p6 p0 g3 w1010321 l1010690 w1010797 l1010865; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p5 p6 p0 g4 w1010321 l1010690 w1010701 l1010709 w1010721 l1010794 w1010797 l1010865 h1010866; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p6 p0 g5 w1010321 l1010690 w1010797 l1010865; omega
        have e6 : v 6 = 1 := by clear * - j6 p0 g6 w1010702 l1010710 w1010797 l1010865; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p6 p0 g7 w1010321 l1010690 w1010797 l1010865; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p6 p0 g8 w1010321 l1010690 w1010797 l1010865; omega
        have e9 : v 9 = 1 := by clear * - j9 p6 p9 g9 w1010720 l1010793 w1010797 l1010865; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
  ·
    have l1010867 := L8 (0) (s 5 + q) (by clear * - hs1010722; omega) (by clear * - hs1010722; omega)
    have l1010868 := L8 (0) (s 5 + q - 1) (by clear * - hs1010722; omega) (by clear * - hs1010722; omega)
    have e0 : v 0 = -1 := by clear * - j0 j8 p5 p8 g0 g8 w1010322 l1010691 w1010701 l1010709 w1010721 l1010868; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j8 k2 k3 p1 p2 p3 p4 p5 p8 g1 g4 g8 w1010322 l1010691 w1010701 l1010709 w1010721 l1010868; omega
    have e2 : v 2 = -1 := by clear * - j0 j8 k2 p5 p8 g2 g8 w1010322 l1010691 w1010701 l1010709 w1010721 l1010868; omega
    have e3 : v 3 = -1 := by clear * - j0 j8 k3 p5 p8 g3 g8 w1010322 l1010691 w1010701 l1010709 w1010721 l1010868; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j8 k2 k3 p1 p2 p3 p4 p5 p8 g1 g4 g8 w1010322 l1010691 w1010701 l1010709 w1010721 l1010868; omega
    have e5 : v 5 = -1 := by clear * - j5 g5 w1010720 w1010721 l1010867 l1010868; omega
    have e6 : v 6 = 2 := by clear * - j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 g5 g7 g8 w1010321 w1010322 l1010690 l1010691 w1010701 l1010709 w1010721 l1010868; omega
    have e7 : v 7 = -1 := by clear * - j0 j8 k7 p5 p8 g7 g8 w1010322 l1010691 w1010701 l1010709 w1010721 l1010868; omega
    have e8 : v 8 = -1 := by clear * - j0 j8 k8 p5 p8 g8 w1010322 l1010691 w1010701 l1010709 w1010721 l1010868; omega
    have e9 : v 9 = 1 := by clear * - j9 p5 p9 p0 g9 w1010322 l1010691 w1010721 l1010868; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
  ·
    have l1010869 := L9 (0) (s 5 + q) (by clear * - hs1010722; omega) (by clear * - hs1010722; omega)
    have l1010870 := L9 (0) (s 5 + q - 1) (by clear * - hs1010722; omega) (by clear * - hs1010722; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p0 g1 g4 w1010321 w1010322 l1010690 l1010691 w1010720 l1010869; omega) with h1010871 | h1010871
    ·
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010321 l1010690 w1010720 l1010869; omega
      have e1 : v 1 = 1 := by clear * - h1010871; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010321 l1010690 w1010720 l1010869; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010321 l1010690 w1010720 l1010869; omega
      have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 p0 g2 g3 g5 w1010321 w1010322 l1010690 l1010691 w1010720 l1010869 h1010871; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010321 l1010690 w1010720 l1010869; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 p0 g6 w1010702 l1010710 w1010720 l1010869; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010321 l1010690 w1010720 l1010869; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010321 l1010690 w1010720 l1010869; omega
      have e9 : v 9 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k8 p6 p7 p8 p9 p0 g6 g9 w1010321 l1010690 w1010720 l1010869; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010321 l1010690 w1010720 l1010869; omega
      have e1 : v 1 = 2 := by clear * - h1010871; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010321 l1010690 w1010720 l1010869; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010321 l1010690 w1010720 l1010869; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p0 g4 w1010321 w1010322 l1010690 l1010691 w1010720 l1010869 h1010871; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010321 l1010690 w1010720 l1010869; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 p0 g6 w1010702 l1010710 w1010720 l1010869; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010321 l1010690 w1010720 l1010869; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010321 l1010690 w1010720 l1010869; omega
      have e9 : v 9 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k8 p6 p7 p8 p9 p0 g6 g9 w1010321 l1010690 w1010720 l1010869; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86

theorem sub1010711 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1010323 : s 0 + q = (s 5 + 0 * K))
    (hs1010696 : s 5 - q = (s 0 + 0 * K))
    (hs1010703 : s 0 - q = (s 7 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1010321 := Wc (s 0) (s 0 + q) (by ring)
  have w1010322 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1010690 := L5 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m5 hs1010323; omega)
  have l1010691 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1010323; omega) (by clear * - hs1010323; omega)
  have w1010694 := Wc (s 5 - q) (s 5) (by ring)
  have w1010695 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have l1010697 := L0 (0) (s 5 - q) (by clear * - hs1010323; omega) (by clear * - m0 hs1010323; omega)
  have l1010698 := L9 (-1) (s 5 - q - 1) (by clear * - m9 hlast hs1010323; omega) (by clear * - hs1010323; omega)
  have w1010701 := Wc (s 0 - q) (s 0) (by ring)
  have w1010702 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1010709 := L7 (-1) (s 0 - q) (by clear * - hs1010703; omega) (by clear * - m7 hs1010703; omega)
  have l1010710 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1010703; omega) (by clear * - hs1010703; omega)
  have A1010712 := loc2t (s 7 + q)
  have w1010713 := Wc (s 7) (s 7 + q) (by ring)
  have w1010714 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1010715 : s 7 + q = (s 0 + 1 * K) := by clear * - hs1010703; omega
  clear A1010712
  have l1010716 := L0 (1) (s 7 + q) (by clear * - hs1010703; omega) (by clear * - m0 hs1010703; omega)
  have l1010717 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs1010703; omega) (by clear * - hs1010703; omega)
  exact sub1010718 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1010323 hs1010696 hs1010703 hs1010715

theorem sub1010699 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1010323 : s 0 + q = (s 5 + 0 * K))
    (hs1010696 : s 5 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1010321 := Wc (s 0) (s 0 + q) (by ring)
  have w1010322 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1010690 := L5 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m5 hs1010323; omega)
  have l1010691 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1010323; omega) (by clear * - hs1010323; omega)
  have w1010694 := Wc (s 5 - q) (s 5) (by ring)
  have w1010695 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have l1010697 := L0 (0) (s 5 - q) (by clear * - hs1010323; omega) (by clear * - m0 hs1010323; omega)
  have l1010698 := L9 (-1) (s 5 - q - 1) (by clear * - m9 hlast hs1010323; omega) (by clear * - hs1010323; omega)
  have A1010700 := loc2u (s 0 - q)
  have w1010701 := Wc (s 0 - q) (s 0) (by ring)
  have w1010702 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs1010703 : ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 7 - 1 * K) < s 0 - q ∧ s 0 - q < (s 8 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 9 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010700 (by clear * - hq1 hs1010323; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1010701 w1010702 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1010702 hR; omega); (next => clear * - j9 p9 p0 g9 w1010702 hR; omega); (next => clear * - hR; omega)
  clear A1010700
  rcases hs1010703 with hs1010703 | hs1010703 | hs1010703 | hs1010703 | hs1010703 | hs1010703
  ·
    have l1010704 := L5 (-1) (s 0 - q) (by clear * - hs1010703; omega) (by clear * - hs1010703; omega)
    have l1010705 := L5 (-1) (s 0 - q - 1) (by clear * - hs1010703; omega) (by clear * - hs1010703; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w1010321 w1010322 l1010690 l1010691 w1010702 l1010705; omega) with h1010706 | h1010706
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 l1010690 w1010702 l1010705; omega
      have e1 : v 1 = 1 := by clear * - h1010706; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 l1010690 w1010702 l1010705; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 l1010690 w1010702 l1010705; omega
      have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 k5 p1 p2 p3 p4 p5 g2 g3 g5 w1010321 l1010690 w1010702 l1010705 h1010706; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 l1010690 w1010702 l1010705; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k8 p6 p7 p8 p9 p0 g6 g9 w1010321 l1010690 w1010702 l1010705; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 l1010690 w1010702 l1010705; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 l1010690 w1010702 l1010705; omega
      have e9 : v 9 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k8 p6 p7 p8 p9 p0 g6 g9 w1010321 l1010690 w1010702 l1010705; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 l1010690 w1010702 l1010705; omega
      have e1 : v 1 = 2 := by clear * - h1010706; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 l1010690 w1010702 l1010705; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 l1010690 w1010702 l1010705; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g4 w1010321 w1010322 l1010690 l1010691 w1010702 l1010705 h1010706; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 l1010690 w1010702 l1010705; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k8 p6 p7 p8 p9 p0 g6 g9 w1010321 l1010690 w1010702 l1010705; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 l1010690 w1010702 l1010705; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 l1010690 w1010702 l1010705; omega
      have e9 : v 9 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k8 p6 p7 p8 p9 p0 g6 g9 w1010321 l1010690 w1010702 l1010705; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
  ·
    have l1010707 := L6 (-1) (s 0 - q) (by clear * - hs1010703; omega) (by clear * - hs1010703; omega)
    have l1010708 := L6 (-1) (s 0 - q - 1) (by clear * - hs1010703; omega) (by clear * - hs1010703; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w1010701 w1010702 l1010707 l1010708; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w1010701 w1010702 l1010707 l1010708; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010701 w1010702 l1010707 l1010708; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010701 w1010702 l1010707 l1010708; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w1010701 w1010702 l1010707 l1010708; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010701 w1010702 l1010707 l1010708; omega
    have e6 : v 6 = 1 := by clear * - j6 p6 g6 w1010321 l1010690 w1010701 l1010707; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010701 w1010702 l1010707 l1010708; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010701 w1010702 l1010707 l1010708; omega
    have e9 : v 9 = 2 := by clear * - j0 j7 j8 j9 k7 k8 p7 p8 p9 p0 g7 g8 w1010701 w1010702 l1010707 l1010708; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T55
  ·
    have l1010709 := L7 (-1) (s 0 - q) (by clear * - hs1010703; omega) (by clear * - m7 hs1010703; omega)
    have l1010710 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1010703; omega) (by clear * - hs1010703; omega)
    exact sub1010711 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1010323 hs1010696 hs1010703
  ·
    have l1010872 := L7 (-1) (s 0 - q) (by clear * - hs1010703; omega) (by clear * - hs1010703; omega)
    have l1010873 := L7 (-1) (s 0 - q - 1) (by clear * - hs1010703; omega) (by clear * - hs1010703; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w1010322 l1010691 w1010701 w1010702 l1010872 l1010873; omega) with h1010874 | h1010874
    ·
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w1010322 l1010691 w1010701 w1010702 l1010872 l1010873; omega) with h1010875 | h1010875
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1010701 w1010702 l1010872 l1010873; omega
        have e1 : v 1 = 1 := by clear * - h1010874; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010701 w1010702 l1010872 l1010873; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010701 w1010702 l1010872 l1010873; omega
        have e4 : v 4 = 1 := by clear * - h1010875; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010701 w1010702 l1010872 l1010873; omega
        have e6 : v 6 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k7 p1 p2 p3 p4 p5 p6 p7 g2 g3 g5 g7 w1010321 l1010690 w1010701 w1010702 l1010872 l1010873 h1010874 h1010875; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010701 w1010702 l1010872 l1010873; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010701 w1010702 l1010872 l1010873; omega
        have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j8 j9 k8 p1 p2 p3 p4 p8 p9 p0 g2 g3 g9 w1010322 l1010691 w1010702 l1010873 h1010874 h1010875; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1010701 w1010702 l1010872 l1010873; omega
        have e1 : v 1 = 1 := by clear * - h1010874; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010701 w1010702 l1010872 l1010873; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010701 w1010702 l1010872 l1010873; omega
        have e4 : v 4 = 2 := by clear * - h1010875; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010701 w1010702 l1010872 l1010873; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 g1 g6 w1010701 w1010702 l1010872 l1010873 h1010875; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010701 w1010702 l1010872 l1010873; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010701 w1010702 l1010872 l1010873; omega
        have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1010701 w1010702 l1010872 l1010873; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1010701 w1010702 l1010872 l1010873; omega
      have e1 : v 1 = 2 := by clear * - h1010874; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010701 w1010702 l1010872 l1010873; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010701 w1010702 l1010872 l1010873; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g4 w1010322 l1010691 w1010701 w1010702 l1010872 l1010873 h1010874; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010701 w1010702 l1010872 l1010873; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 g4 g6 w1010701 w1010702 l1010872 l1010873 h1010874; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010701 w1010702 l1010872 l1010873; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010701 w1010702 l1010872 l1010873; omega
      have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1010701 w1010702 l1010872 l1010873; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
  ·
    have l1010876 := L8 (-1) (s 0 - q) (by clear * - hs1010703; omega) (by clear * - m8 hs1010703; omega)
    have l1010877 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1010703; omega) (by clear * - hs1010703; omega)
    have A1010878 := loc2t (s 5 + q)
    have w1010879 := Wc (s 5) (s 5 + q) (by ring)
    have w1010880 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1010881 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010878 (by clear * - hA m0 m1 m2 m3 m4 hs1010323 hs1010703; omega) (by clear * - m5 m6 m7 hs1010703; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 j9 p9 g5 g9 w1010879 w1010880 hR; omega); (next => clear * - hR; omega)
    clear A1010878
    rcases hs1010881 with hs1010881 | hs1010881
    ·
      have l1010882 := L8 (0) (s 5 + q) (by clear * - hs1010881; omega) (by clear * - hs1010881; omega)
      have l1010883 := L8 (0) (s 5 + q - 1) (by clear * - hs1010881; omega) (by clear * - hs1010881; omega)
      have A1010884 := loc2t (s 6 + q)
      have w1010885 := Wc (s 6) (s 6 + q) (by ring)
      have w1010886 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1010887 : s 6 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010884 (by clear * - m5 hs1010881; omega) (by clear * - m6 m7 hs1010703; omega); rcases hR with hR | hR | hR; (next => clear * - j7 j8 p7 p8 g7 g8 w1010885 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j7 j8 p6 p7 p8 g5 g7 g8 w1010880 l1010883 w1010885 w1010886 hR; omega)
      clear A1010884
      have l1010888 := L9 (0) (s 6 + q) (by clear * - hs1010887; omega) (by clear * - m6 m7 hs1010703; omega)
      have l1010889 := L8 (0) (s 6 + q - 1) (by clear * - m5 hs1010881; omega) (by clear * - hs1010887; omega)
      have A1010890 := loc2t (s 7 + q)
      have w1010891 := Wc (s 7) (s 7 + q) (by ring)
      have w1010892 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1010893 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by clear * - m6 m7 hs1010703 hs1010887; omega
      clear A1010890
      have l1010894 := L9 (0) (s 7 + q) (by clear * - hs1010893; omega) (by clear * - hs1010893; omega)
      have l1010895 := L9 (0) (s 7 + q - 1) (by clear * - hs1010893; omega) (by clear * - hs1010893; omega)
      have A1010896 := loc2t (s 8 + q)
      have w1010897 := Wc (s 8) (s 8 + q) (by ring)
      have w1010898 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1010899 : s 8 + q = (s 0 + 1 * K) := by clear * - hs1010703; omega
      clear A1010896
      have l1010900 := L0 (1) (s 8 + q) (by clear * - hs1010703; omega) (by clear * - m0 hs1010703; omega)
      have l1010901 := L9 (0) (s 8 + q - 1) (by clear * - m7 hs1010893; omega) (by clear * - hs1010899; omega)
      have A1010902 := loc2u (s 3 - q)
      have w1010903 := Wc (s 3 - q) (s 3) (by ring)
      have w1010904 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs1010905 : ((s 8 - 1 * K) < s 3 - q ∧ s 3 - q < (s 9 - 1 * K)) := by have hR := rU_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010902 (by clear * - m0 m1 m2 hs1010703; omega) (by clear * - m3 m4 hs1010323; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j7 j8 p4 p5 p7 p8 g4 g7 g8 w1010880 l1010883 w1010885 l1010888 w1010903 hR; omega); (next => clear * - j4 j7 j8 p4 p5 p7 p8 g4 g7 g8 w1010880 l1010883 w1010885 l1010888 w1010903 hR; omega)
      clear A1010902
      have l1010906 := L8 (-1) (s 3 - q) (by clear * - hs1010905; omega) (by clear * - hs1010905; omega)
      have l1010907 := L8 (-1) (s 3 - q - 1) (by clear * - hs1010905; omega) (by clear * - hs1010905; omega)
      have A1010908 := loc2t (s 1 + q)
      have w1010909 := Wc (s 1) (s 1 + q) (by ring)
      have w1010910 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1010911 : s 1 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010908 (by clear * - m0 hs1010323; omega) (by clear * - hq1 m1 m2 hs1010905; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 j5 p2 p3 g2 g3 g5 w1010880 l1010883 w1010903 l1010906 w1010909 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 p1 p7 g0 g7 w1010702 l1010877 w1010910 hR; omega); (next => clear * - j0 j7 p1 p7 g0 g7 w1010702 l1010877 w1010910 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1010903 l1010906 w1010909 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1010903 l1010906 w1010909 hR; omega)
      clear A1010908
      rcases hs1010911 with hs1010911 | hs1010911
      ·
        have l1010912 := L6 (0) (s 1 + q) (by clear * - hs1010911; omega) (by clear * - m6 hs1010911; omega)
        have l1010913 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs1010323; omega) (by clear * - hs1010911; omega)
        have A1010914 := loc2t (s 4 + q)
        have w1010915 := Wc (s 4) (s 4 + q) (by ring)
        have w1010916 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
        have hs1010917 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010914 (by clear * - m1 m2 m3 hs1010911; omega) (by clear * - m4 hs1010881; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1010909 l1010912 w1010916 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1010909 l1010912 w1010916 hR; omega); (next => clear * - j3 j8 p4 p8 g3 g8 w1010904 l1010907 w1010916 hR; omega); (next => clear * - j3 j8 p4 p8 g3 g8 w1010904 l1010907 w1010916 hR; omega); (next => clear * - hR; omega)
        clear A1010914
        have l1010918 := L8 (0) (s 4 + q) (by clear * - hs1010917; omega) (by clear * - hs1010917; omega)
        have l1010919 := L8 (0) (s 4 + q - 1) (by clear * - hs1010917; omega) (by clear * - hs1010917; omega)
        have A1010920 := loc2u (s 1 - q)
        have w1010921 := Wc (s 1 - q) (s 1) (by ring)
        have w1010922 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        exfalso; (have hR := rU_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010920 (by clear * - m0 hs1010899; omega) (by clear * - m1 m2 hs1010905; omega); clear * - j2 j3 p2 p3 g2 g3 w1010903 l1010906 w1010921 hR; omega)
      ·
        have l1010923 := L7 (0) (s 1 + q) (by clear * - hs1010911; omega) (by clear * - hs1010911; omega)
        have l1010924 := L7 (0) (s 1 + q - 1) (by clear * - hs1010911; omega) (by clear * - hs1010911; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1010702 l1010877 w1010910 l1010924; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1010909 w1010910 l1010923 l1010924; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w1010702 l1010877 w1010910 l1010924; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w1010702 l1010877 w1010910 l1010924; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 p5 g4 w1010880 l1010883 w1010903 l1010906; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w1010702 l1010877 w1010910 l1010924; omega
        have e6 : v 6 = 2 := by clear * - j2 j3 j5 j6 j7 p1 p2 p3 p6 p7 p0 g2 g3 g5 g7 w1010321 l1010690 w1010702 l1010877 w1010880 l1010883 w1010885 l1010888 w1010903 l1010906 w1010909 w1010910 l1010923 l1010924; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w1010702 l1010877 w1010910 l1010924; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1010702 l1010877 w1010910 l1010924; omega
        have e9 : v 9 = 1 := by clear * - j9 p5 p9 p0 g9 w1010322 l1010691 w1010880 l1010883; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
    ·
      have l1010925 := L9 (0) (s 5 + q) (by clear * - hs1010881; omega) (by clear * - hs1010881; omega)
      have l1010926 := L9 (0) (s 5 + q - 1) (by clear * - hs1010881; omega) (by clear * - hs1010881; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p0 g1 g4 w1010321 w1010322 l1010690 l1010691 w1010879 l1010925; omega) with h1010927 | h1010927
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010321 l1010690 w1010879 l1010925; omega
        have e1 : v 1 = 1 := by clear * - h1010927; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010321 l1010690 w1010879 l1010925; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010321 l1010690 w1010879 l1010925; omega
        have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 k5 p1 p2 p3 p4 p5 p0 g2 g3 g5 w1010321 l1010690 w1010879 l1010925 h1010927; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010321 l1010690 w1010879 l1010925; omega
        have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k8 p6 p7 p8 p9 p0 g6 g9 w1010321 l1010690 w1010879 l1010925; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010321 l1010690 w1010879 l1010925; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010321 l1010690 w1010879 l1010925; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1010321 l1010690 w1010701 l1010876 w1010879 l1010925; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010321 l1010690 w1010879 l1010925; omega
        have e1 : v 1 = 2 := by clear * - h1010927; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010321 l1010690 w1010879 l1010925; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010321 l1010690 w1010879 l1010925; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p0 g4 w1010321 w1010322 l1010690 l1010691 w1010879 l1010925 h1010927; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010321 l1010690 w1010879 l1010925; omega
        have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k8 p6 p7 p8 p9 p0 g6 g9 w1010321 l1010690 w1010879 l1010925; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010321 l1010690 w1010879 l1010925; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010321 l1010690 w1010879 l1010925; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1010321 l1010690 w1010701 l1010876 w1010879 l1010925; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
  ·
    have l1010928 := L9 (-1) (s 0 - q) (by clear * - hs1010703; omega) (by clear * - hs1010703; omega)
    have l1010929 := L9 (-1) (s 0 - q - 1) (by clear * - hs1010703; omega) (by clear * - hs1010703; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p0 g1 g4 w1010322 l1010691 w1010701 l1010928; omega) with h1010930 | h1010930
    ·
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p0 g1 g4 w1010322 l1010691 w1010701 l1010928; omega) with h1010931 | h1010931
      ·
        rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g3 g6 g9 w1010322 l1010691 h1010930 h1010931; omega) with h1010932 | h1010932
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010701 l1010928; omega
          have e1 : v 1 = 1 := by clear * - h1010930; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010701 l1010928; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010701 l1010928; omega
          have e4 : v 4 = 1 := by clear * - h1010931; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010701 l1010928; omega
          have e6 : v 6 = 1 := by clear * - h1010932; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010701 l1010928; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010701 l1010928; omega
          have e9 : v 9 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g3 g5 g7 g8 w1010321 w1010322 l1010690 l1010691 h1010930 h1010931 h1010932; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T55
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010701 l1010928; omega
          have e1 : v 1 = 1 := by clear * - h1010930; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010701 l1010928; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010701 l1010928; omega
          have e4 : v 4 = 1 := by clear * - h1010931; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010701 l1010928; omega
          have e6 : v 6 = 2 := by clear * - h1010932; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010701 l1010928; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010701 l1010928; omega
          have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g3 g9 w1010322 l1010691 h1010930 h1010931 h1010932; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010701 l1010928; omega
        have e1 : v 1 = 1 := by clear * - h1010930; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010701 l1010928; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010701 l1010928; omega
        have e4 : v 4 = 2 := by clear * - h1010931; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010701 l1010928; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g9 w1010701 l1010928 h1010931; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010701 l1010928; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010701 l1010928; omega
        have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g9 w1010701 l1010928 h1010931; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010701 l1010928; omega
      have e1 : v 1 = 2 := by clear * - h1010930; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010701 l1010928; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010701 l1010928; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p0 g4 w1010322 l1010691 w1010701 l1010928 h1010930; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010701 l1010928; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010701 l1010928 h1010930; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010701 l1010928; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010701 l1010928; omega
      have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010701 l1010928 h1010930; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86

theorem sub1010692 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1010323 : s 0 + q = (s 5 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1010321 := Wc (s 0) (s 0 + q) (by ring)
  have w1010322 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1010690 := L5 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m5 hs1010323; omega)
  have l1010691 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1010323; omega) (by clear * - hs1010323; omega)
  have A1010693 := loc2u (s 5 - q)
  have w1010694 := Wc (s 5 - q) (s 5) (by ring)
  have w1010695 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have hs1010696 : s 5 - q = (s 0 + 0 * K) := by clear * - hs1010323; omega
  clear A1010693
  have l1010697 := L0 (0) (s 5 - q) (by clear * - hs1010323; omega) (by clear * - m0 hs1010323; omega)
  have l1010698 := L9 (-1) (s 5 - q - 1) (by clear * - m9 hlast hs1010323; omega) (by clear * - hs1010323; omega)
  exact sub1010699 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1010323 hs1010696

theorem sub1010319 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1010320 := loc2t (s 0 + q)
  have w1010321 := Wc (s 0) (s 0 + q) (by ring)
  have w1010322 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1010323 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 0 + q ∧ s 0 + q < (s 8 + 0 * K)) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 9 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010320 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w1010321 hR; omega); (next => clear * - j1 p1 g1 w1010321 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 p4 g0 g4 w1010321 w1010322 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1010321 w1010322 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1010322 hR; omega); (next => clear * - j9 p9 p0 g9 w1010322 hR; omega); (next => clear * - hR; omega)
  clear A1010320
  rcases hs1010323 with hs1010323 | hs1010323 | hs1010323 | hs1010323 | hs1010323 | hs1010323 | hs1010323 | hs1010323 | hs1010323 | hs1010323 | hs1010323 | hs1010323 | hs1010323
  ·
    have l1010324 := L0 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    have l1010325 := L0 (0) (s 0 + q - 1) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g9 w1010322 l1010325; omega) with h1010326 | h1010326
    ·
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g9 w1010322 l1010325; omega) with h1010327 | h1010327
      ·
        rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g9 w1010322 l1010325; omega) with h1010328 | h1010328
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w1010322 l1010325; omega
          have e1 : v 1 = 1 := by clear * - h1010326; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010322 l1010325; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010322 l1010325; omega
          have e4 : v 4 = 1 := by clear * - h1010327; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010322 l1010325; omega
          have e6 : v 6 = 1 := by clear * - h1010328; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010322 l1010325; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010322 l1010325; omega
          have e9 : v 9 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g3 g5 g7 g8 w1010322 l1010325 h1010326 h1010327 h1010328; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T55
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w1010322 l1010325; omega
          have e1 : v 1 = 1 := by clear * - h1010326; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010322 l1010325; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010322 l1010325; omega
          have e4 : v 4 = 1 := by clear * - h1010327; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010322 l1010325; omega
          have e6 : v 6 = 2 := by clear * - h1010328; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010322 l1010325; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010322 l1010325; omega
          have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g9 w1010322 l1010325 h1010328; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1010322 l1010325; omega
        have e1 : v 1 = 1 := by clear * - h1010326; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010322 l1010325; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010322 l1010325; omega
        have e4 : v 4 = 2 := by clear * - h1010327; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010322 l1010325; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g9 w1010322 l1010325 h1010327; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010322 l1010325; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010322 l1010325; omega
        have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g9 w1010322 l1010325 h1010327; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1010322 l1010325; omega
      have e1 : v 1 = 2 := by clear * - h1010326; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010322 l1010325; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010322 l1010325; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010322 l1010325 h1010326; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010322 l1010325; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010322 l1010325 h1010326; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010322 l1010325; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010322 l1010325; omega
      have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010322 l1010325 h1010326; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
  ·
    have l1010329 := L2 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m2 hs1010323; omega)
    have l1010330 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1010323; omega) (by clear * - hs1010323; omega)
    exact sub1010331 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1010323
  ·
    have l1010504 := L2 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    have l1010505 := L2 (0) (s 0 + q - 1) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k7 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010321 w1010322 l1010504 l1010505; omega) with h1010506 | h1010506
    ·
      rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k7 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010321 w1010322 l1010504 l1010505; omega) with h1010507 | h1010507
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 w1010322 l1010504 l1010505; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w1010321 w1010322 l1010504 l1010505; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 w1010322 l1010504 l1010505; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 w1010322 l1010504 l1010505; omega
        have e4 : v 4 = 1 := by clear * - h1010506; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 w1010322 l1010504 l1010505; omega
        have e6 : v 6 = 1 := by clear * - h1010507; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 w1010322 l1010504 l1010505; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 w1010322 l1010504 l1010505; omega
        have e9 : v 9 = 2 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k7 k8 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 w1010321 w1010322 l1010504 l1010505 h1010506 h1010507; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T55
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 w1010322 l1010504 l1010505; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w1010321 w1010322 l1010504 l1010505; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 w1010322 l1010504 l1010505; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 w1010322 l1010504 l1010505; omega
        have e4 : v 4 = 1 := by clear * - h1010506; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 w1010322 l1010504 l1010505; omega
        have e6 : v 6 = 2 := by clear * - h1010507; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 w1010322 l1010504 l1010505; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 w1010322 l1010504 l1010505; omega
        have e9 : v 9 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k7 k8 p3 p4 p5 p6 p7 p8 p9 p0 g4 g9 w1010321 w1010322 l1010504 l1010505 h1010507; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 w1010322 l1010504 l1010505; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w1010321 w1010322 l1010504 l1010505; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 w1010322 l1010504 l1010505; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 w1010322 l1010504 l1010505; omega
      have e4 : v 4 = 2 := by clear * - h1010506; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 w1010322 l1010504 l1010505; omega
      have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k7 k8 p3 p4 p5 p6 p7 p8 p9 p0 g6 g9 w1010321 w1010322 l1010504 l1010505 h1010506; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 w1010322 l1010504 l1010505; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 w1010322 l1010504 l1010505; omega
      have e9 : v 9 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k7 k8 p3 p4 p5 p6 p7 p8 p9 p0 g6 g9 w1010321 w1010322 l1010504 l1010505 h1010506; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
  ·
    have l1010508 := L3 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m3 hs1010323; omega)
    have l1010509 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1010323; omega) (by clear * - hs1010323; omega)
    exact sub1010510 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1010323
  ·
    have l1010685 := L3 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    have l1010686 := L3 (0) (s 0 + q - 1) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 w1010322 l1010685 l1010686; omega
    have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 k2 k3 p1 p2 p3 g2 g3 w1010321 w1010322 l1010685 l1010686; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 w1010322 l1010685 l1010686; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 w1010322 l1010685 l1010686; omega
    have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j8 j9 k5 k7 k8 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010321 w1010322 l1010685 l1010686; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 w1010322 l1010685 l1010686; omega
    have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 j7 j8 j9 k5 k7 k8 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010321 w1010322 l1010685 l1010686; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 w1010322 l1010685 l1010686; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 w1010322 l1010685 l1010686; omega
    have e9 : v 9 = 1 := by clear * - j0 j4 j5 j6 j7 j8 j9 k5 k7 k8 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010321 w1010322 l1010685 l1010686; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
  ·
    have l1010687 := L4 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    have l1010688 := L4 (0) (s 0 + q - 1) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j5 j6 j7 j8 j9 k5 k7 k8 p5 p6 p7 p8 p9 p0 g6 g9 w1010321 w1010322 l1010687 l1010688; omega) with h1010689 | h1010689
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 w1010322 l1010687 l1010688; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w1010321 w1010322 l1010687 l1010688; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 w1010322 l1010687 l1010688; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 w1010322 l1010687 l1010688; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w1010321 w1010322 l1010687 l1010688; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 w1010322 l1010687 l1010688; omega
      have e6 : v 6 = 1 := by clear * - h1010689; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 w1010322 l1010687 l1010688; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 w1010322 l1010687 l1010688; omega
      have e9 : v 9 = 2 := by clear * - j0 j5 j6 j7 j8 j9 k5 k7 k8 p5 p6 p7 p8 p9 p0 g5 g7 g8 w1010321 w1010322 l1010687 l1010688 h1010689; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T55
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 w1010322 l1010687 l1010688; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w1010321 w1010322 l1010687 l1010688; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 w1010322 l1010687 l1010688; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 w1010322 l1010687 l1010688; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w1010321 w1010322 l1010687 l1010688; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 w1010322 l1010687 l1010688; omega
      have e6 : v 6 = 2 := by clear * - h1010689; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 w1010322 l1010687 l1010688; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 w1010322 l1010687 l1010688; omega
      have e9 : v 9 = 1 := by clear * - j0 j5 j6 j7 j8 j9 k5 k7 k8 p5 p6 p7 p8 p9 p0 g9 w1010321 w1010322 l1010687 l1010688 h1010689; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
  ·
    have l1010690 := L5 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m5 hs1010323; omega)
    have l1010691 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1010323; omega) (by clear * - hs1010323; omega)
    exact sub1010692 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1010323
  ·
    have l1010933 := L5 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    have l1010934 := L5 (0) (s 0 + q - 1) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 k2 k3 k5 p1 p2 p3 p4 p5 g1 g4 w1010321 w1010322 l1010933 l1010934; omega) with h1010935 | h1010935
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 w1010322 l1010933 l1010934; omega
      have e1 : v 1 = 1 := by clear * - h1010935; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 w1010322 l1010933 l1010934; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 w1010322 l1010933 l1010934; omega
      have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 k5 p1 p2 p3 p4 p5 g2 g3 g5 w1010321 w1010322 l1010933 l1010934 h1010935; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 w1010322 l1010933 l1010934; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k8 p6 p7 p8 p9 p0 g6 g9 w1010321 w1010322 l1010933 l1010934; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 w1010322 l1010933 l1010934; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 w1010322 l1010933 l1010934; omega
      have e9 : v 9 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k8 p6 p7 p8 p9 p0 g6 g9 w1010321 w1010322 l1010933 l1010934; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 w1010322 l1010933 l1010934; omega
      have e1 : v 1 = 2 := by clear * - h1010935; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 w1010322 l1010933 l1010934; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 w1010322 l1010933 l1010934; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 k5 p1 p2 p3 p4 p5 g4 w1010321 w1010322 l1010933 l1010934 h1010935; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 w1010322 l1010933 l1010934; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k8 p6 p7 p8 p9 p0 g6 g9 w1010321 w1010322 l1010933 l1010934; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 w1010322 l1010933 l1010934; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 w1010322 l1010933 l1010934; omega
      have e9 : v 9 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k8 p6 p7 p8 p9 p0 g6 g9 w1010321 w1010322 l1010933 l1010934; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
  ·
    have l1010936 := L6 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    have l1010937 := L6 (0) (s 0 + q - 1) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 w1010322 l1010936 l1010937; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w1010321 w1010322 l1010936 l1010937; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 w1010322 l1010936 l1010937; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 w1010322 l1010936 l1010937; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w1010321 w1010322 l1010936 l1010937; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 w1010322 l1010936 l1010937; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w1010321 w1010322 l1010936 l1010937; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 w1010322 l1010936 l1010937; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 w1010322 l1010936 l1010937; omega
    have e9 : v 9 = 2 := by clear * - j0 j7 j8 j9 k7 k8 p7 p8 p9 p0 g7 g8 w1010321 w1010322 l1010936 l1010937; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T55
  ·
    have l1010938 := L7 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m7 hs1010323; omega)
    have l1010939 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs1010323; omega) (by clear * - hs1010323; omega)
    have A1010940 := loc2u (s 0 - q)
    have w1010941 := Wc (s 0 - q) (s 0) (by ring)
    have w1010942 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1010943 : ((s 7 - 1 * K) < s 0 - q ∧ s 0 - q < (s 8 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 9 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by have hR := rU_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010940 (by clear * - hq1 hs1010323; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p8 g0 g8 w1010321 l1010938 w1010942 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w1010321 l1010938 w1010942 hR; omega); (next => clear * - hR; omega)
    clear A1010940
    rcases hs1010943 with hs1010943 | hs1010943 | hs1010943
    ·
      have l1010944 := L7 (-1) (s 0 - q) (by clear * - hs1010943; omega) (by clear * - hs1010943; omega)
      have l1010945 := L7 (-1) (s 0 - q - 1) (by clear * - hs1010943; omega) (by clear * - hs1010943; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w1010321 w1010322 l1010938 l1010939 w1010942 l1010945; omega) with h1010946 | h1010946
      ·
        rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w1010321 w1010322 l1010938 l1010939 w1010942 l1010945; omega) with h1010947 | h1010947
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 l1010938 w1010942 l1010945; omega
          have e1 : v 1 = 1 := by clear * - h1010946; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 l1010938 w1010942 l1010945; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 l1010938 w1010942 l1010945; omega
          have e4 : v 4 = 1 := by clear * - h1010947; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 l1010938 w1010942 l1010945; omega
          have e6 : v 6 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 g2 g3 g5 g7 w1010321 l1010938 w1010942 l1010945 h1010946 h1010947; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 l1010938 w1010942 l1010945; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 l1010938 w1010942 l1010945; omega
          have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1010321 l1010938 w1010942 l1010945; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 l1010938 w1010942 l1010945; omega
          have e1 : v 1 = 1 := by clear * - h1010946; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 l1010938 w1010942 l1010945; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 l1010938 w1010942 l1010945; omega
          have e4 : v 4 = 2 := by clear * - h1010947; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 l1010938 w1010942 l1010945; omega
          have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g6 w1010321 w1010322 l1010938 l1010939 w1010942 l1010945 h1010947; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 l1010938 w1010942 l1010945; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 l1010938 w1010942 l1010945; omega
          have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1010321 l1010938 w1010942 l1010945; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 l1010938 w1010942 l1010945; omega
        have e1 : v 1 = 2 := by clear * - h1010946; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 l1010938 w1010942 l1010945; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 l1010938 w1010942 l1010945; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g4 g6 w1010321 w1010322 l1010938 l1010939 w1010942 l1010945 h1010946; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 l1010938 w1010942 l1010945; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g4 g6 w1010321 w1010322 l1010938 l1010939 w1010942 l1010945 h1010946; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 l1010938 w1010942 l1010945; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 l1010938 w1010942 l1010945; omega
        have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1010321 l1010938 w1010942 l1010945; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
    ·
      have l1010948 := L8 (-1) (s 0 - q) (by clear * - hs1010943; omega) (by clear * - m8 hs1010943; omega)
      have l1010949 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1010943; omega) (by clear * - hs1010943; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w1010321 w1010322 l1010938 l1010939 w1010942 l1010949; omega) with h1010950 | h1010950
      ·
        rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w1010321 w1010322 l1010938 l1010939 w1010942 l1010949; omega) with h1010951 | h1010951
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 l1010938 w1010942 l1010949; omega
          have e1 : v 1 = 1 := by clear * - h1010950; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 l1010938 w1010942 l1010949; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 l1010938 w1010942 l1010949; omega
          have e4 : v 4 = 1 := by clear * - h1010951; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 l1010938 w1010942 l1010949; omega
          have e6 : v 6 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 g2 g3 g5 g7 w1010321 l1010938 w1010942 l1010949 h1010950 h1010951; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 l1010938 w1010942 l1010949; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 l1010938 w1010942 l1010949; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1010321 l1010938 w1010941 w1010942 l1010948 l1010949; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
        ·
          have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 l1010938 w1010942 l1010949; omega
          have e1 : v 1 = 1 := by clear * - h1010950; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 l1010938 w1010942 l1010949; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 l1010938 w1010942 l1010949; omega
          have e4 : v 4 = 2 := by clear * - h1010951; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 l1010938 w1010942 l1010949; omega
          have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g6 w1010321 w1010322 l1010938 l1010939 w1010942 l1010949 h1010951; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 l1010938 w1010942 l1010949; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 l1010938 w1010942 l1010949; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1010321 l1010938 w1010941 w1010942 l1010948 l1010949; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 l1010938 w1010942 l1010949; omega
        have e1 : v 1 = 2 := by clear * - h1010950; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 l1010938 w1010942 l1010949; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 l1010938 w1010942 l1010949; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g4 g6 w1010321 w1010322 l1010938 l1010939 w1010942 l1010949 h1010950; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 l1010938 w1010942 l1010949; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g4 g6 w1010321 w1010322 l1010938 l1010939 w1010942 l1010949 h1010950; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 l1010938 w1010942 l1010949; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 l1010938 w1010942 l1010949; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1010321 l1010938 w1010941 w1010942 l1010948 l1010949; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
    ·
      have l1010952 := L9 (-1) (s 0 - q) (by clear * - hs1010943; omega) (by clear * - hs1010943; omega)
      have l1010953 := L9 (-1) (s 0 - q - 1) (by clear * - hs1010943; omega) (by clear * - hs1010943; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 p0 g1 g4 g6 w1010322 l1010939 w1010941 l1010952; omega) with h1010954 | h1010954
      ·
        rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 p0 g1 g4 g6 w1010322 l1010939 w1010941 l1010952; omega) with h1010955 | h1010955
        ·
          rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 p0 g1 g4 g6 w1010322 l1010939 w1010941 l1010952; omega) with h1010956 | h1010956
          ·
            have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010941 l1010952; omega
            have e1 : v 1 = 1 := by clear * - h1010954; omega
            have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010941 l1010952; omega
            have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010941 l1010952; omega
            have e4 : v 4 = 1 := by clear * - h1010955; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010941 l1010952; omega
            have e6 : v 6 = 1 := by clear * - h1010956; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010941 l1010952; omega
            have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010941 l1010952; omega
            have e9 : v 9 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g3 g5 g7 g8 w1010321 w1010322 l1010938 l1010939 h1010954 h1010955 h1010956; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T55
          ·
            have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010941 l1010952; omega
            have e1 : v 1 = 1 := by clear * - h1010954; omega
            have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010941 l1010952; omega
            have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010941 l1010952; omega
            have e4 : v 4 = 1 := by clear * - h1010955; omega
            have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010941 l1010952; omega
            have e6 : v 6 = 2 := by clear * - h1010956; omega
            have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010941 l1010952; omega
            have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010941 l1010952; omega
            have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g9 w1010941 l1010952 h1010956; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010941 l1010952; omega
          have e1 : v 1 = 1 := by clear * - h1010954; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010941 l1010952; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010941 l1010952; omega
          have e4 : v 4 = 2 := by clear * - h1010955; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010941 l1010952; omega
          have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 p0 g1 g6 w1010322 l1010939 w1010941 l1010952 h1010955; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010941 l1010952; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010941 l1010952; omega
          have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g9 w1010941 l1010952 h1010955; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010941 l1010952; omega
        have e1 : v 1 = 2 := by clear * - h1010954; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010941 l1010952; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010941 l1010952; omega
        have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 p0 g4 g6 w1010322 l1010939 w1010941 l1010952 h1010954; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010941 l1010952; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 p0 g4 g6 w1010322 l1010939 w1010941 l1010952 h1010954; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010941 l1010952; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010941 l1010952; omega
        have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010941 l1010952 h1010954; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
  ·
    have l1010957 := L7 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    have l1010958 := L7 (0) (s 0 + q - 1) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 g1 g4 g6 w1010321 w1010322 l1010957 l1010958; omega) with h1010959 | h1010959
    ·
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 g1 g4 g6 w1010321 w1010322 l1010957 l1010958; omega) with h1010960 | h1010960
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 w1010322 l1010957 l1010958; omega
        have e1 : v 1 = 1 := by clear * - h1010959; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 w1010322 l1010957 l1010958; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 w1010322 l1010957 l1010958; omega
        have e4 : v 4 = 1 := by clear * - h1010960; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 w1010322 l1010957 l1010958; omega
        have e6 : v 6 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 g2 g3 g5 g7 w1010321 w1010322 l1010957 l1010958 h1010959 h1010960; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 w1010322 l1010957 l1010958; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 w1010322 l1010957 l1010958; omega
        have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1010321 w1010322 l1010957 l1010958; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
      ·
        have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 w1010322 l1010957 l1010958; omega
        have e1 : v 1 = 1 := by clear * - h1010959; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 w1010322 l1010957 l1010958; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 w1010322 l1010957 l1010958; omega
        have e4 : v 4 = 2 := by clear * - h1010960; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 w1010322 l1010957 l1010958; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 g1 g6 w1010321 w1010322 l1010957 l1010958 h1010960; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 w1010322 l1010957 l1010958; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 w1010322 l1010957 l1010958; omega
        have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1010321 w1010322 l1010957 l1010958; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have e0 : v 0 = -1 := by clear * - j0 g0 w1010321 w1010322 l1010957 l1010958; omega
      have e1 : v 1 = 2 := by clear * - h1010959; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1010321 w1010322 l1010957 l1010958; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1010321 w1010322 l1010957 l1010958; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 g4 g6 w1010321 w1010322 l1010957 l1010958 h1010959; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1010321 w1010322 l1010957 l1010958; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 g4 g6 w1010321 w1010322 l1010957 l1010958 h1010959; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w1010321 w1010322 l1010957 l1010958; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1010321 w1010322 l1010957 l1010958; omega
      have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1010321 w1010322 l1010957 l1010958; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
  ·
    have l1010961 := L8 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - m8 hs1010323; omega)
    have l1010962 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1010323; omega) (by clear * - hs1010323; omega)
    have A1010963 := loc2t (s 7 + q)
    have w1010964 := Wc (s 7) (s 7 + q) (by ring)
    have w1010965 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1010966 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010963 (by clear * - m0 m1 m2 m3 m4 m5 m6 hs1010323; omega) (by clear * - hq1 m7 hs1010323; omega); rcases hR with hR | hR | hR; (next => clear * - j7 j8 p8 g7 g8 w1010965 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w1010965 hR; omega); (next => clear * - hR; omega)
    clear A1010963
    have l1010967 := L9 (0) (s 7 + q) (by clear * - hs1010966; omega) (by clear * - hs1010966; omega)
    have l1010968 := L9 (0) (s 7 + q - 1) (by clear * - hs1010966; omega) (by clear * - hs1010966; omega)
    have A1010969 := loc2t (s 8 + q)
    have w1010970 := Wc (s 8) (s 8 + q) (by ring)
    have w1010971 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010969 (by clear * - m7 hs1010966; omega) (by clear * - hq1 hs1010323; omega); clear * - j7 j8 p8 g7 g8 w1010965 l1010968 w1010970 hR; omega)
  ·
    have l1010972 := L9 (0) (s 0 + q) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    have l1010973 := L9 (0) (s 0 + q - 1) (by clear * - hs1010323; omega) (by clear * - hs1010323; omega)
    rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g9 w1010321 l1010972; omega) with h1010974 | h1010974
    ·
      rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g9 w1010321 l1010972; omega) with h1010975 | h1010975
      ·
        rcases (show v 6 = 1 ∨ v 6 = 2 from by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g6 g9 w1010321 l1010972; omega) with h1010976 | h1010976
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010321 l1010972; omega
          have e1 : v 1 = 1 := by clear * - h1010974; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010321 l1010972; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010321 l1010972; omega
          have e4 : v 4 = 1 := by clear * - h1010975; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010321 l1010972; omega
          have e6 : v 6 = 1 := by clear * - h1010976; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010321 l1010972; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010321 l1010972; omega
          have e9 : v 9 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g3 g5 g7 g8 w1010321 l1010972 h1010974 h1010975 h1010976; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T55
        ·
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010321 l1010972; omega
          have e1 : v 1 = 1 := by clear * - h1010974; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010321 l1010972; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010321 l1010972; omega
          have e4 : v 4 = 1 := by clear * - h1010975; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010321 l1010972; omega
          have e6 : v 6 = 2 := by clear * - h1010976; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010321 l1010972; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010321 l1010972; omega
          have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g9 w1010321 l1010972 h1010976; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T56
      ·
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010321 l1010972; omega
        have e1 : v 1 = 1 := by clear * - h1010974; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010321 l1010972; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010321 l1010972; omega
        have e4 : v 4 = 2 := by clear * - h1010975; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010321 l1010972; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g9 w1010321 l1010972 h1010975; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010321 l1010972; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010321 l1010972; omega
        have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g6 g9 w1010321 l1010972 h1010975; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T60
    ·
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010321 l1010972; omega
      have e1 : v 1 = 2 := by clear * - h1010974; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010321 l1010972; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010321 l1010972; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010321 l1010972 h1010974; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010321 l1010972; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010321 l1010972 h1010974; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w1010321 l1010972; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010321 l1010972; omega
      have e9 : v 9 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w1010321 l1010972 h1010974; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T86
theorem sub2004944 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 4 + 0 * K))
    (hs2004891 : s 4 - q = (s 1 + 0 * K))
    (hs2004898 : s 0 + q = (s 2 + 0 * K))
    (hs2004934 : s 2 - q = (s 0 + 0 * K))
    (hs2004941 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2004885 := L4 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m4 hs2004861; omega)
  have l2004886 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004889 := Wc (s 4 - q) (s 4) (by ring)
  have w2004890 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l2004892 := L1 (0) (s 4 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2004893 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004896 := Wc (s 0) (s 0 + q) (by ring)
  have w2004897 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l2004928 := L2 (0) (s 0 + q) (by clear * - hs2004898; omega) (by clear * - m2 hs2004898; omega)
  have l2004929 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2004898; omega) (by clear * - hs2004898; omega)
  have w2004932 := Wc (s 2 - q) (s 2) (by ring)
  have w2004933 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l2004935 := L0 (0) (s 2 - q) (by clear * - hs2004898; omega) (by clear * - m2 m3 hs2004861; omega)
  have l2004936 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs2004898; omega) (by clear * - hs2004898; omega)
  have w2004939 := Wc (s 3 - q) (s 3) (by ring)
  have w2004940 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l2004942 := L0 (0) (s 3 - q) (by clear * - hs2004941; omega) (by clear * - hs2004941; omega)
  have l2004943 := L0 (0) (s 3 - q - 1) (by clear * - hs2004941; omega) (by clear * - hs2004941; omega)
  have A2004945 := loc2t (s 8 + q)
  have w2004946 := Wc (s 8) (s 8 + q) (by ring)
  have w2004947 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs2004948 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004945 (by clear * - hq1 hq2; omega) (by clear * - m8 m9 hlast hs2004898; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2004947 hR; omega); (next => clear * - j8 g8 w2004947 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p0 g0 g8 w2004946 w2004947 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2004946 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A2004945
  rcases hs2004948 with hs2004948 | hs2004948 | hs2004948
  ·
    have l2004949 := L9 (0) (s 8 + q) (by clear * - hs2004948; omega) (by clear * - hs2004948; omega)
    have l2004950 := L9 (0) (s 8 + q - 1) (by clear * - hs2004948; omega) (by clear * - hs2004948; omega)
    have A2004951 := loc2t (s 3 + q)
    have w2004952 := Wc (s 3) (s 3 + q) (by ring)
    have w2004953 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004951 (by clear * - hA m3 m4 m5 m6 m7 hs2004941 hs2004948; omega) (by clear * - m3 m4 m5 m6 m7 hs2004948; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 p3 p0 g1 g3 w2004896 w2004897 l2004928 l2004929 w2004946 l2004949 w2004952 hR; omega); (next => clear * - j1 j3 p1 p3 p0 g1 g3 w2004896 w2004897 l2004928 l2004929 w2004952 hR; omega); (next => clear * - j1 j3 p1 p3 p0 g1 g3 w2004896 w2004897 l2004928 l2004929 w2004952 hR; omega))
  ·
    have l2004954 := L1 (1) (s 8 + q) (by clear * - hs2004948; omega) (by clear * - m8 m9 hlast hs2004898; omega)
    have l2004955 := L0 (1) (s 8 + q - 1) (by clear * - hs2004941 hs2004948; omega) (by clear * - hs2004948; omega)
    have A2004956 := loc2t (s 4 + q)
    have w2004957 := Wc (s 4) (s 4 + q) (by ring)
    have w2004958 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2004959 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004956 (by clear * - hA m8 m9 hlast hs2004861 hs2004941 hs2004948; omega) (by clear * - m4 m5 m6 m7 hs2004948; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2004896 l2004928 w2004946 l2004954 w2004958 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2004896 l2004928 w2004946 l2004954 w2004958 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p0 g1 g3 w2004896 w2004897 l2004928 l2004929 w2004958 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p0 g1 g3 w2004896 w2004897 l2004928 l2004929 w2004958 hR; omega); (next => clear * - hR; omega)
    clear A2004956
    have l2004960 := L0 (1) (s 4 + q) (by clear * - hs2004959; omega) (by clear * - hs2004959; omega)
    have l2004961 := L0 (1) (s 4 + q - 1) (by clear * - hs2004959; omega) (by clear * - hs2004959; omega)
    have A2004962 := loc2t (s 5 + q)
    have w2004963 := Wc (s 5) (s 5 + q) (by ring)
    have w2004964 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2004965 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs2004948 hs2004959; omega
    clear A2004962
    have l2004966 := L0 (1) (s 5 + q) (by clear * - hs2004965; omega) (by clear * - hs2004965; omega)
    have l2004967 := L0 (1) (s 5 + q - 1) (by clear * - hs2004965; omega) (by clear * - hs2004965; omega)
    have A2004968 := loc2t (s 6 + q)
    have w2004969 := Wc (s 6) (s 6 + q) (by ring)
    have w2004970 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2004971 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs2004948 hs2004959; omega
    clear A2004968
    have l2004972 := L0 (1) (s 6 + q) (by clear * - hs2004971; omega) (by clear * - hs2004971; omega)
    have l2004973 := L0 (1) (s 6 + q - 1) (by clear * - hs2004971; omega) (by clear * - hs2004971; omega)
    have A2004974 := loc2t (s 7 + q)
    have w2004975 := Wc (s 7) (s 7 + q) (by ring)
    have w2004976 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2004977 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs2004948 hs2004959; omega
    clear A2004974
    have l2004978 := L0 (1) (s 7 + q) (by clear * - hs2004977; omega) (by clear * - hs2004977; omega)
    have l2004979 := L0 (1) (s 7 + q - 1) (by clear * - hs2004977; omega) (by clear * - hs2004977; omega)
    have A2004980 := loc2t (s 9 + q)
    have w2004981 := Wc (s 9) (s 9 + q) (by ring)
    have w2004982 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs2004983 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by clear * - m8 m9 hlast hs2004898 hs2004948; omega
    clear A2004980
    have l2004984 := L1 (1) (s 9 + q) (by clear * - hs2004983; omega) (by clear * - hs2004983; omega)
    have l2004985 := L1 (1) (s 9 + q - 1) (by clear * - hs2004983; omega) (by clear * - hs2004983; omega)
    have A2004986 := loc2u (s 1 - q)
    have w2004987 := Wc (s 1 - q) (s 1) (by ring)
    have w2004988 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2004989 : s 1 - q = (s 8 - 1 * K) := by clear * - hs2004948; omega
    clear A2004986
    have l2004990 := L8 (-1) (s 1 - q) (by clear * - hs2004989; omega) (by clear * - hs2004983; omega)
    have l2004991 := L7 (-1) (s 1 - q - 1) (by clear * - hs2004977; omega) (by clear * - hs2004948; omega)
    have A2004992 := loc2u (s 6 - q)
    have w2004993 := Wc (s 6 - q) (s 6) (by ring)
    have w2004994 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs2004995 : ((s 2 + 0 * K) < s 6 - q ∧ s 6 - q < (s 3 + 0 * K)) := by have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004992 (by clear * - m4 m5 hs2004861; omega) (by clear * - m6 m7 m8 m9 hlast hs2004959; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j5 p1 p5 p6 g1 g5 w2004957 l2004960 w2004994 hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w2004957 l2004960 w2004994 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j6 p3 p6 g3 g6 w2004896 l2004928 w2004963 l2004966 w2004993 hR; omega); (next => clear * - j3 j6 p3 p6 g3 g6 w2004896 l2004928 w2004963 l2004966 w2004993 hR; omega)
    clear A2004992
    have l2004996 := L2 (0) (s 6 - q) (by clear * - hs2004995; omega) (by clear * - hs2004995; omega)
    have l2004997 := L2 (0) (s 6 - q - 1) (by clear * - hs2004995; omega) (by clear * - hs2004995; omega)
    have A2004998 := loc2u (s 8 - q)
    have w2004999 := Wc (s 8 - q) (s 8) (by ring)
    have w2005000 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    exfalso; (have hR := rU_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004998 (by clear * - m6 m7 hs2004995; omega) (by clear * - m8 m9 hlast hs2004959; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j9 p1 p9 p0 g1 g9 w2004896 w2004897 l2004928 l2004929 w2004999 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2004896 l2004928 w2004946 l2004954 w2004999 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2004896 l2004928 w2004946 l2004954 w2004999 hR; omega))
  ·
    have l2005001 := L1 (1) (s 8 + q) (by clear * - hs2004948; omega) (by clear * - hs2004948; omega)
    have l2005002 := L1 (1) (s 8 + q - 1) (by clear * - hs2004948; omega) (by clear * - hs2004948; omega)
    have A2005003 := loc2t (s 9 + q)
    have w2005004 := Wc (s 9) (s 9 + q) (by ring)
    have w2005005 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs2005006 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by clear * - m8 m9 hlast hs2004898 hs2004948; omega
    clear A2005003
    have l2005007 := L1 (1) (s 9 + q) (by clear * - hs2005006; omega) (by clear * - hs2005006; omega)
    have l2005008 := L1 (1) (s 9 + q - 1) (by clear * - hs2005006; omega) (by clear * - hs2005006; omega)
    have A2005009 := loc2t (s 4 + q)
    have w2005010 := Wc (s 4) (s 4 + q) (by ring)
    have w2005011 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2005012 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_10_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005009 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2004859 l2004885 w2004896 l2004928 w2005011 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2004859 l2004885 w2004896 l2004928 w2005011 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j5 j7 j9 k5 p3 p4 p5 p7 p8 p9 p0 g3 g7 g9 w2004896 l2004928 w2004946 w2004947 l2005001 l2005002 w2005010 w2005011 hR; omega); (next => clear * - j1 j3 j7 p1 p3 p4 p7 p8 g1 g3 g7 w2004896 l2004928 w2004947 l2005002 w2005011 hR; omega); (next => clear * - j1 j3 j7 p1 p3 p4 p7 p8 g1 g3 g7 w2004896 l2004928 w2004947 l2005002 w2005011 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p8 g1 g3 w2004896 l2004928 w2004947 l2005002 w2005011 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p8 g1 g3 w2004896 l2004928 w2004947 l2005002 w2005011 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2004896 l2004928 w2004946 l2005001 w2005011 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2004896 l2004928 w2004946 l2005001 w2005011 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p0 g1 g3 w2004896 w2004897 l2004928 l2004929 w2005011 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p0 g1 g3 w2004896 w2004897 l2004928 l2004929 w2005011 hR; omega); (next => clear * - hR; omega)
    clear A2005009
    rcases hs2005012 with hs2005012 | hs2005012
    ·
      have l2005013 := L5 (0) (s 4 + q) (by clear * - hs2005012; omega) (by clear * - hs2005012; omega)
      have l2005014 := L5 (0) (s 4 + q - 1) (by clear * - hs2005012; omega) (by clear * - hs2005012; omega)
      have A2005015 := loc2t (s 6 + q)
      have w2005016 := Wc (s 6) (s 6 + q) (by ring)
      have w2005017 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005015 (by clear * - hA m6 m7 m8 m9 hlast hs2004861 hs2004941 hs2005012; omega) (by clear * - m6 m7 hs2004948; omega); clear * - j1 j3 p1 p3 p4 p6 g1 g3 w2004896 l2004928 w2005011 l2005014 w2005017 hR; omega)
    ·
      have l2005018 := L0 (1) (s 4 + q) (by clear * - hs2005012; omega) (by clear * - hs2005012; omega)
      have l2005019 := L0 (1) (s 4 + q - 1) (by clear * - hs2005012; omega) (by clear * - hs2005012; omega)
      have A2005020 := loc2t (s 5 + q)
      have w2005021 := Wc (s 5) (s 5 + q) (by ring)
      have w2005022 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs2005023 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005020 (by clear * - m4 hs2005012; omega) (by clear * - m5 m6 m7 hs2004948; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2005010 l2005018 w2005021 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2005010 l2005018 w2005021 hR; omega)
      clear A2005020
      have l2005024 := L0 (1) (s 5 + q) (by clear * - hs2005023; omega) (by clear * - hs2005023; omega)
      have l2005025 := L0 (1) (s 5 + q - 1) (by clear * - hs2005023; omega) (by clear * - hs2005023; omega)
      have A2005026 := loc2t (s 6 + q)
      have w2005027 := Wc (s 6) (s 6 + q) (by ring)
      have w2005028 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs2005029 : s 6 + q = (s 1 + 1 * K) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005026 (by clear * - m4 m5 hs2005012; omega) (by clear * - m6 m7 hs2004948; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j7 p1 p7 p8 g1 g7 w2004947 l2005002 w2005027 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w2005010 l2005018 w2005028 hR; omega)
      clear A2005026
      have l2005030 := L1 (1) (s 6 + q) (by clear * - hs2005029; omega) (by clear * - m1 hs2005029; omega)
      have l2005031 := L0 (1) (s 6 + q - 1) (by clear * - m4 m5 hs2005012; omega) (by clear * - hs2005029; omega)
      have A2005032 := loc2t (s 7 + q)
      have w2005033 := Wc (s 7) (s 7 + q) (by ring)
      have w2005034 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs2005035 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m6 m7 m8 m9 hlast hs2004898 hs2005029; omega
      clear A2005032
      have l2005036 := L1 (1) (s 7 + q) (by clear * - hs2005035; omega) (by clear * - hs2005035; omega)
      have l2005037 := L1 (1) (s 7 + q - 1) (by clear * - hs2005035; omega) (by clear * - hs2005035; omega)
      have A2005038 := loc2u (s 1 - q)
      have w2005039 := Wc (s 1 - q) (s 1) (by ring)
      have w2005040 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs2005041 : s 1 - q = (s 6 - 1 * K) := by clear * - hs2005029; omega
      clear A2005038
      have l2005042 := L6 (-1) (s 1 - q) (by clear * - hs2005029; omega) (by clear * - hs2005035; omega)
      have l2005043 := L5 (-1) (s 1 - q - 1) (by clear * - hs2005023; omega) (by clear * - hs2005029; omega)
      have A2005044 := loc2u (s 6 - q)
      have w2005045 := Wc (s 6 - q) (s 6) (by ring)
      have w2005046 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      exfalso; (have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005044 (by clear * - hq1 hs2005041; omega) (by clear * - m6 m7 m8 m9 hlast hs2005012; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j5 p1 p5 p6 g1 g5 w2005010 l2005018 w2005046 hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w2005010 l2005018 w2005046 hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w2004896 l2004928 w2004947 l2005002 w2005045 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2004896 l2004928 w2005027 l2005030 w2005045 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2004896 l2004928 w2005027 l2005030 w2005045 hR; omega))

theorem sub2004937 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 4 + 0 * K))
    (hs2004891 : s 4 - q = (s 1 + 0 * K))
    (hs2004898 : s 0 + q = (s 2 + 0 * K))
    (hs2004934 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2004885 := L4 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m4 hs2004861; omega)
  have l2004886 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004889 := Wc (s 4 - q) (s 4) (by ring)
  have w2004890 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l2004892 := L1 (0) (s 4 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2004893 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004896 := Wc (s 0) (s 0 + q) (by ring)
  have w2004897 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l2004928 := L2 (0) (s 0 + q) (by clear * - hs2004898; omega) (by clear * - m2 hs2004898; omega)
  have l2004929 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2004898; omega) (by clear * - hs2004898; omega)
  have w2004932 := Wc (s 2 - q) (s 2) (by ring)
  have w2004933 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l2004935 := L0 (0) (s 2 - q) (by clear * - hs2004898; omega) (by clear * - m2 m3 hs2004861; omega)
  have l2004936 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs2004898; omega) (by clear * - hs2004898; omega)
  have A2004938 := loc2u (s 3 - q)
  have w2004939 := Wc (s 3 - q) (s 3) (by ring)
  have w2004940 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs2004941 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - m2 m3 hs2004861 hs2004898; omega
  clear A2004938
  have l2004942 := L0 (0) (s 3 - q) (by clear * - hs2004941; omega) (by clear * - hs2004941; omega)
  have l2004943 := L0 (0) (s 3 - q - 1) (by clear * - hs2004941; omega) (by clear * - hs2004941; omega)
  exact sub2004944 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2004891 hs2004898 hs2004934 hs2004941

theorem sub2004930 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 4 + 0 * K))
    (hs2004891 : s 4 - q = (s 1 + 0 * K))
    (hs2004898 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2004885 := L4 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m4 hs2004861; omega)
  have l2004886 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004889 := Wc (s 4 - q) (s 4) (by ring)
  have w2004890 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l2004892 := L1 (0) (s 4 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2004893 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004896 := Wc (s 0) (s 0 + q) (by ring)
  have w2004897 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l2004928 := L2 (0) (s 0 + q) (by clear * - hs2004898; omega) (by clear * - m2 hs2004898; omega)
  have l2004929 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2004898; omega) (by clear * - hs2004898; omega)
  have A2004931 := loc2u (s 2 - q)
  have w2004932 := Wc (s 2 - q) (s 2) (by ring)
  have w2004933 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs2004934 : s 2 - q = (s 0 + 0 * K) := by clear * - hs2004898; omega
  clear A2004931
  have l2004935 := L0 (0) (s 2 - q) (by clear * - hs2004898; omega) (by clear * - m2 m3 hs2004861; omega)
  have l2004936 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs2004898; omega) (by clear * - hs2004898; omega)
  exact sub2004937 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2004891 hs2004898 hs2004934

theorem sub2005056 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 4 + 0 * K))
    (hs2004891 : s 4 - q = (s 1 + 0 * K))
    (hs2004898 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)))
    (hs2005053 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2004885 := L4 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m4 hs2004861; omega)
  have l2004886 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004889 := Wc (s 4 - q) (s 4) (by ring)
  have w2004890 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l2004892 := L1 (0) (s 4 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2004893 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004896 := Wc (s 0) (s 0 + q) (by ring)
  have w2004897 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l2005047 := L2 (0) (s 0 + q) (by clear * - hs2004898; omega) (by clear * - hs2004898; omega)
  have l2005048 := L2 (0) (s 0 + q - 1) (by clear * - hs2004898; omega) (by clear * - hs2004898; omega)
  have w2005051 := Wc (s 3 - q) (s 3) (by ring)
  have w2005052 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l2005054 := L0 (0) (s 3 - q) (by clear * - hs2004898; omega) (by clear * - hs2005053; omega)
  have l2005055 := L0 (0) (s 3 - q - 1) (by clear * - hs2004898; omega) (by clear * - hs2005053; omega)
  have A2005057 := loc2t (s 8 + q)
  have w2005058 := Wc (s 8) (s 8 + q) (by ring)
  have w2005059 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs2005060 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_18_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005057 (by clear * - hq1 hq2; omega) (by clear * - m8 m9 hlast hs2004898; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2005059 hR; omega); (next => clear * - j8 g8 w2005059 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p0 g0 g8 w2005058 w2005059 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2005058 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 g1 g8 w2004896 l2005047 w2005058 w2005059 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2004896 l2005047 w2005058 hR; omega)
  clear A2005057
  rcases hs2005060 with hs2005060 | hs2005060 | hs2005060
  ·
    have l2005061 := L9 (0) (s 8 + q) (by clear * - hs2005060; omega) (by clear * - hs2005060; omega)
    have l2005062 := L9 (0) (s 8 + q - 1) (by clear * - hs2005060; omega) (by clear * - hs2005060; omega)
    have A2005063 := loc2t (s 3 + q)
    have w2005064 := Wc (s 3) (s 3 + q) (by ring)
    have w2005065 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005063 (by clear * - hA m3 m4 m5 m6 m7 hs2004898 hs2005060; omega) (by clear * - m3 m4 m5 m6 m7 hs2005060; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 p3 p0 g0 g3 w2004896 l2005047 w2005058 l2005061 w2005064 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w2004896 l2005047 w2005064 hR; omega); (next => clear * - j0 j3 p3 p0 g0 g3 w2004896 l2005047 w2005064 hR; omega))
  ·
    have l2005066 := L1 (1) (s 8 + q) (by clear * - hs2005060; omega) (by clear * - m1 hs2005060; omega)
    have l2005067 := L0 (1) (s 8 + q - 1) (by clear * - hs2005053 hs2005060; omega) (by clear * - hs2005060; omega)
    have A2005068 := loc2t (s 4 + q)
    have w2005069 := Wc (s 4) (s 4 + q) (by ring)
    have w2005070 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2005071 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005068 (by clear * - hA m3 m8 m9 hlast hs2004861 hs2004898 hs2005060; omega) (by clear * - hq1 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2004896 l2005047 w2005058 l2005066 w2005070 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2004896 l2005047 w2005058 l2005066 w2005070 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w2004896 l2005047 w2005070 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w2004896 l2005047 w2005070 hR; omega); (next => clear * - hR; omega)
    clear A2005068
    have l2005072 := L0 (1) (s 4 + q) (by clear * - hs2005071; omega) (by clear * - hs2005071; omega)
    have l2005073 := L0 (1) (s 4 + q - 1) (by clear * - hs2005071; omega) (by clear * - hs2005071; omega)
    have A2005074 := loc2t (s 5 + q)
    have w2005075 := Wc (s 5) (s 5 + q) (by ring)
    have w2005076 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2005077 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs2005060 hs2005071; omega
    clear A2005074
    have l2005078 := L0 (1) (s 5 + q) (by clear * - hs2005077; omega) (by clear * - hs2005077; omega)
    have l2005079 := L0 (1) (s 5 + q - 1) (by clear * - hs2005077; omega) (by clear * - hs2005077; omega)
    have A2005080 := loc2t (s 6 + q)
    have w2005081 := Wc (s 6) (s 6 + q) (by ring)
    have w2005082 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2005083 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs2005060 hs2005071; omega
    clear A2005080
    have l2005084 := L0 (1) (s 6 + q) (by clear * - hs2005083; omega) (by clear * - hs2005083; omega)
    have l2005085 := L0 (1) (s 6 + q - 1) (by clear * - hs2005083; omega) (by clear * - hs2005083; omega)
    have A2005086 := loc2t (s 7 + q)
    have w2005087 := Wc (s 7) (s 7 + q) (by ring)
    have w2005088 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2005089 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs2005060 hs2005071; omega
    clear A2005086
    have l2005090 := L0 (1) (s 7 + q) (by clear * - hs2005089; omega) (by clear * - hs2005089; omega)
    have l2005091 := L0 (1) (s 7 + q - 1) (by clear * - hs2005089; omega) (by clear * - hs2005089; omega)
    have A2005092 := loc2u (s 1 - q)
    have w2005093 := Wc (s 1 - q) (s 1) (by ring)
    have w2005094 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2005095 : s 1 - q = (s 8 - 1 * K) := by clear * - hs2005060; omega
    clear A2005092
    have l2005096 := L8 (-1) (s 1 - q) (by clear * - hs2005060; omega) (by clear * - m8 hs2005060; omega)
    have l2005097 := L7 (-1) (s 1 - q - 1) (by clear * - hs2005089; omega) (by clear * - hs2005060; omega)
    have A2005098 := loc2u (s 6 - q)
    have w2005099 := Wc (s 6 - q) (s 6) (by ring)
    have w2005100 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs2005101 : ((s 2 + 0 * K) < s 6 - q ∧ s 6 - q < (s 3 + 0 * K)) := by have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005098 (by clear * - m4 m5 hs2004861; omega) (by clear * - m6 m7 m8 m9 hlast hs2005071; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j5 p1 p5 p6 g1 g5 w2005069 l2005072 w2005100 hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w2005069 l2005072 w2005100 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j3 j5 j6 k5 p1 p3 p5 p6 g1 g3 g6 w2004859 l2004885 w2004896 w2004897 l2005047 l2005048 w2005099 hR; omega); (next => clear * - j3 j6 p3 p6 g3 g6 w2004896 l2005047 w2005075 l2005078 w2005099 hR; omega)
    clear A2005098
    have l2005102 := L2 (0) (s 6 - q) (by clear * - hs2005101; omega) (by clear * - hs2005101; omega)
    have l2005103 := L2 (0) (s 6 - q - 1) (by clear * - hs2005101; omega) (by clear * - hs2005101; omega)
    have A2005104 := loc2u (s 8 - q)
    have w2005105 := Wc (s 8 - q) (s 8) (by ring)
    have w2005106 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    exfalso; (have hR := rU_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005104 (by clear * - m6 m7 hs2005101; omega) (by clear * - m8 m9 hlast hs2005071; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j9 p9 p0 g0 g9 w2004896 l2005047 w2005105 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2004896 l2005047 w2005058 l2005066 w2005105 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2004896 l2005047 w2005058 l2005066 w2005105 hR; omega))
  ·
    have l2005107 := L1 (1) (s 8 + q) (by clear * - hs2005060; omega) (by clear * - hs2005060; omega)
    have l2005108 := L1 (1) (s 8 + q - 1) (by clear * - hs2005060; omega) (by clear * - hs2005060; omega)
    have A2005109 := loc2t (s 4 + q)
    have w2005110 := Wc (s 4) (s 4 + q) (by ring)
    have w2005111 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2005112 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_10_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005109 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2004859 l2004885 w2004896 l2005047 w2005111 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2004859 l2004885 w2004896 l2005047 w2005111 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j3 j5 j7 k5 p1 p3 p4 p5 p7 p8 g1 g3 g7 w2004896 w2004897 l2005047 l2005048 w2005059 l2005108 w2005110 w2005111 hR; omega); (next => clear * - j0 j1 j3 j5 j6 k5 p1 p3 p4 p5 p6 g1 g3 g6 w2004859 l2004885 w2004896 w2004897 l2005047 l2005048 w2005111 hR; omega); (next => clear * - j0 j4 j5 j6 k5 p5 p6 g4 g6 w2004896 w2004897 l2005047 l2005048 w2005111 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p8 g1 g3 w2004896 l2005047 w2005059 l2005108 w2005111 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p8 g1 g3 w2004896 l2005047 w2005059 l2005108 w2005111 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2004896 l2005047 w2005058 l2005107 w2005111 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2004896 l2005047 w2005058 l2005107 w2005111 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w2004896 l2005047 w2005111 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w2004896 l2005047 w2005111 hR; omega); (next => clear * - hR; omega)
    clear A2005109
    rcases hs2005112 with hs2005112 | hs2005112
    ·
      have l2005113 := L5 (0) (s 4 + q) (by clear * - hs2005112; omega) (by clear * - hs2005112; omega)
      have l2005114 := L5 (0) (s 4 + q - 1) (by clear * - hs2005112; omega) (by clear * - hs2005112; omega)
      have A2005115 := loc2t (s 6 + q)
      have w2005116 := Wc (s 6) (s 6 + q) (by ring)
      have w2005117 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005115 (by clear * - hA m3 m6 m7 m8 m9 hlast hs2004861 hs2004898 hs2005112; omega) (by clear * - m6 m7 hs2005060; omega); clear * - j1 j3 p1 p3 p4 p6 g1 g3 w2004896 l2005047 w2005111 l2005114 w2005117 hR; omega)
    ·
      have l2005118 := L0 (1) (s 4 + q) (by clear * - hs2005112; omega) (by clear * - hs2005112; omega)
      have l2005119 := L0 (1) (s 4 + q - 1) (by clear * - hs2005112; omega) (by clear * - hs2005112; omega)
      have A2005120 := loc2t (s 5 + q)
      have w2005121 := Wc (s 5) (s 5 + q) (by ring)
      have w2005122 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs2005123 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005120 (by clear * - m4 hs2005112; omega) (by clear * - m5 m6 m7 hs2005060; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2005110 l2005118 w2005121 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2005110 l2005118 w2005121 hR; omega)
      clear A2005120
      have l2005124 := L0 (1) (s 5 + q) (by clear * - hs2005123; omega) (by clear * - hs2005123; omega)
      have l2005125 := L0 (1) (s 5 + q - 1) (by clear * - hs2005123; omega) (by clear * - hs2005123; omega)
      have A2005126 := loc2t (s 6 + q)
      have w2005127 := Wc (s 6) (s 6 + q) (by ring)
      have w2005128 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs2005129 : s 6 + q = (s 1 + 1 * K) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005126 (by clear * - m4 m5 hs2005112; omega) (by clear * - m6 m7 hs2005060; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j7 p1 p7 p8 g1 g7 w2005059 l2005108 w2005127 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w2005110 l2005118 w2005128 hR; omega)
      clear A2005126
      have l2005130 := L1 (1) (s 6 + q) (by clear * - hs2005129; omega) (by clear * - m6 m7 hs2005060; omega)
      have l2005131 := L0 (1) (s 6 + q - 1) (by clear * - m4 m5 hs2005112; omega) (by clear * - hs2005129; omega)
      have A2005132 := loc2t (s 7 + q)
      have w2005133 := Wc (s 7) (s 7 + q) (by ring)
      have w2005134 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs2005135 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m6 m7 hs2005060 hs2005129; omega
      clear A2005132
      have l2005136 := L1 (1) (s 7 + q) (by clear * - hs2005135; omega) (by clear * - hs2005135; omega)
      have l2005137 := L1 (1) (s 7 + q - 1) (by clear * - hs2005135; omega) (by clear * - hs2005135; omega)
      have A2005138 := loc2u (s 1 - q)
      have w2005139 := Wc (s 1 - q) (s 1) (by ring)
      have w2005140 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs2005141 : s 1 - q = (s 6 - 1 * K) := by clear * - hs2005129; omega
      clear A2005138
      have l2005142 := L6 (-1) (s 1 - q) (by clear * - hs2005129; omega) (by clear * - hs2005135; omega)
      have l2005143 := L5 (-1) (s 1 - q - 1) (by clear * - hs2005123; omega) (by clear * - hs2005129; omega)
      have A2005144 := loc2u (s 6 - q)
      have w2005145 := Wc (s 6 - q) (s 6) (by ring)
      have w2005146 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      exfalso; (have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005144 (by clear * - hq1 hs2005129; omega) (by clear * - m6 m7 m8 m9 hlast hs2005112; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j5 p1 p5 p6 g1 g5 w2005110 l2005118 w2005146 hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w2005110 l2005118 w2005146 hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w2004896 l2005047 w2005059 l2005108 w2005145 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2004896 l2005047 w2005127 l2005130 w2005145 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w2004896 l2005047 w2005127 l2005130 w2005145 hR; omega))

theorem sub2005049 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 4 + 0 * K))
    (hs2004891 : s 4 - q = (s 1 + 0 * K))
    (hs2004898 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2004885 := L4 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m4 hs2004861; omega)
  have l2004886 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004889 := Wc (s 4 - q) (s 4) (by ring)
  have w2004890 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l2004892 := L1 (0) (s 4 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2004893 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004896 := Wc (s 0) (s 0 + q) (by ring)
  have w2004897 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l2005047 := L2 (0) (s 0 + q) (by clear * - hs2004898; omega) (by clear * - hs2004898; omega)
  have l2005048 := L2 (0) (s 0 + q - 1) (by clear * - hs2004898; omega) (by clear * - hs2004898; omega)
  have A2005050 := loc2u (s 3 - q)
  have w2005051 := Wc (s 3 - q) (s 3) (by ring)
  have w2005052 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs2005053 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - m3 hs2004861 hs2004898; omega
  clear A2005050
  have l2005054 := L0 (0) (s 3 - q) (by clear * - hs2004898; omega) (by clear * - hs2005053; omega)
  have l2005055 := L0 (0) (s 3 - q - 1) (by clear * - hs2004898; omega) (by clear * - hs2005053; omega)
  exact sub2005056 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2004891 hs2004898 hs2005053

theorem sub2005204 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 4 + 0 * K))
    (hs2004891 : s 4 - q = (s 1 + 0 * K))
    (hs2004898 : s 0 + q = (s 3 + 0 * K))
    (hs2005153 : s 3 - q = (s 0 + 0 * K))
    (hs2005160 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2004885 := L4 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m4 hs2004861; omega)
  have l2004886 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004889 := Wc (s 4 - q) (s 4) (by ring)
  have w2004890 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l2004892 := L1 (0) (s 4 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2004893 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004896 := Wc (s 0) (s 0 + q) (by ring)
  have w2004897 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l2005147 := L3 (0) (s 0 + q) (by clear * - hs2004898; omega) (by clear * - m0 hs2004861; omega)
  have l2005148 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2004898; omega) (by clear * - hs2004898; omega)
  have w2005151 := Wc (s 3 - q) (s 3) (by ring)
  have w2005152 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l2005154 := L0 (0) (s 3 - q) (by clear * - hs2004898; omega) (by clear * - m3 hs2004861; omega)
  have l2005155 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs2004898; omega) (by clear * - hs2004898; omega)
  have w2005158 := Wc (s 8) (s 8 + q) (by ring)
  have w2005159 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l2005202 := L1 (1) (s 8 + q) (by clear * - hs2005160; omega) (by clear * - hs2005160; omega)
  have l2005203 := L1 (1) (s 8 + q - 1) (by clear * - hs2005160; omega) (by clear * - hs2005160; omega)
  have A2005205 := loc2t (s 3 + q)
  have w2005206 := Wc (s 3) (s 3 + q) (by ring)
  have w2005207 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs2005208 : s 3 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005205 (by clear * - m2 hs2004861 hs2005160; omega) (by clear * - hq1 hs2004898; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w2004859 l2004885 w2005206 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j6 p6 g3 g6 w2005206 w2005207 hR; omega); (next => clear * - j2 j3 j7 p2 p3 p7 p8 g2 g3 g7 w2005159 l2005203 w2005206 hR; omega); (next => clear * - j2 j3 p2 p3 p8 g2 g3 w2005159 l2005203 w2005206 hR; omega); (next => clear * - j2 j3 p2 p3 p8 g2 g3 w2005159 l2005203 w2005206 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2005158 l2005202 w2005206 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2005158 l2005202 w2005206 hR; omega); (next => clear * - j2 j8 p2 p3 g2 g8 w2005159 l2005203 w2005207 hR; omega); (next => clear * - j0 j2 j3 j8 j9 k9 p1 p2 p3 p9 p0 g2 g3 g8 w2004860 l2004886 w2005159 l2005203 w2005206 hR; omega)
  clear A2005205
  rcases hs2005208 with hs2005208 | hs2005208
  ·
    have l2005209 := L5 (0) (s 3 + q) (by clear * - hs2005208; omega) (by clear * - m5 hs2005208; omega)
    have l2005210 := L4 (0) (s 3 + q - 1) (by clear * - m2 hs2004861 hs2005160; omega) (by clear * - hs2005208; omega)
    have A2005211 := loc2t (s 2 + q)
    have w2005212 := Wc (s 2) (s 2 + q) (by ring)
    have w2005213 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2005214 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - m1 m2 hs2004861 hs2005208; omega
    clear A2005211
    have l2005215 := L4 (0) (s 2 + q) (by clear * - hs2005214; omega) (by clear * - hs2005214; omega)
    have l2005216 := L4 (0) (s 2 + q - 1) (by clear * - hs2005214; omega) (by clear * - hs2005214; omega)
    have A2005217 := loc2t (s 5 + q)
    have w2005218 := Wc (s 5) (s 5 + q) (by ring)
    have w2005219 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2005220 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005217 (by clear * - hA m5 m6 m7 hs2004898 hs2005160 hs2005208 hs2005214; omega) (by clear * - m5 m6 m7 hs2005160; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2005206 l2005209 w2005218 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2005206 l2005209 w2005218 hR; omega)
    clear A2005217
    have l2005221 := L0 (1) (s 5 + q) (by clear * - hs2005220; omega) (by clear * - hs2005220; omega)
    have l2005222 := L0 (1) (s 5 + q - 1) (by clear * - hs2005220; omega) (by clear * - hs2005220; omega)
    have A2005223 := loc2t (s 4 + q)
    have w2005224 := Wc (s 4) (s 4 + q) (by ring)
    have w2005225 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2005226 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_21_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005223 (by clear * - hA hs2004861 hs2004898 hs2005208 hs2005220; omega) (by clear * - hs2005214 hs2005220; omega); rcases hR with hR | hR; (next => clear * - j0 j2 j3 p2 p3 p4 p5 p0 g0 g2 g3 w2004859 l2004885 w2005219 l2005222 w2005225 hR; omega); (next => clear * - hR; omega)
    clear A2005223
    have l2005227 := L0 (1) (s 4 + q) (by clear * - hs2005226; omega) (by clear * - hs2005226; omega)
    have l2005228 := L0 (1) (s 4 + q - 1) (by clear * - hs2005226; omega) (by clear * - hs2005226; omega)
    have A2005229 := loc2t (s 6 + q)
    have w2005230 := Wc (s 6) (s 6 + q) (by ring)
    have w2005231 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2005232 : s 6 + q = (s 1 + 1 * K) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005229 (by clear * - m5 hs2005214 hs2005226; omega) (by clear * - m6 m7 hs2005160; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j7 p1 p7 p8 g1 g7 w2005159 l2005203 w2005230 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p6 g2 g3 w2005206 l2005209 w2005231 hR; omega)
    clear A2005229
    have l2005233 := L1 (1) (s 6 + q) (by clear * - hs2005232; omega) (by clear * - m6 m7 hs2005160; omega)
    have l2005234 := L0 (1) (s 6 + q - 1) (by clear * - m5 hs2005214 hs2005226; omega) (by clear * - hs2005232; omega)
    have A2005235 := loc2t (s 7 + q)
    have w2005236 := Wc (s 7) (s 7 + q) (by ring)
    have w2005237 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2005238 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m6 m7 hs2005160 hs2005232; omega
    clear A2005235
    have l2005239 := L1 (1) (s 7 + q) (by clear * - hs2005238; omega) (by clear * - hs2005238; omega)
    have l2005240 := L1 (1) (s 7 + q - 1) (by clear * - hs2005238; omega) (by clear * - hs2005238; omega)
    have A2005241 := loc2u (s 0 - q)
    have w2005242 := Wc (s 0 - q) (s 0) (by ring)
    have w2005243 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005241 (by clear * - m5 m6 m7 hs2004898 hs2005160 hs2005214; omega) (by clear * - hs2005226; omega); clear * - j0 j2 j3 p2 p3 p5 g0 g2 g3 w2004859 l2004885 w2005219 l2005222 w2005243 hR; omega)
  ·
    have l2005244 := L5 (0) (s 3 + q) (by clear * - hs2005208; omega) (by clear * - hs2005208; omega)
    have l2005245 := L5 (0) (s 3 + q - 1) (by clear * - hs2005208; omega) (by clear * - hs2005208; omega)
    have A2005246 := loc2t (s 6 + q)
    have w2005247 := Wc (s 6) (s 6 + q) (by ring)
    have w2005248 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2005249 : s 6 + q = (s 1 + 1 * K) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005246 (by clear * - hA m2 m6 m7 hs2004898 hs2005160 hs2005208; omega) (by clear * - m6 m7 hs2005160; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j7 p1 p7 p8 g1 g7 w2005159 l2005203 w2005247 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p6 g2 g3 w2005206 l2005244 w2005248 hR; omega)
    clear A2005246
    have l2005250 := L1 (1) (s 6 + q) (by clear * - hs2005249; omega) (by clear * - m6 m7 hs2005160; omega)
    have l2005251 := L0 (1) (s 6 + q - 1) (by clear * - hA m2 m6 m7 hs2004898 hs2005160 hs2005208; omega) (by clear * - hs2005249; omega)
    have A2005252 := loc2t (s 4 + q)
    have w2005253 := Wc (s 4) (s 4 + q) (by ring)
    have w2005254 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2005255 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_21_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005252 (by clear * - hA hs2004861 hs2004898 hs2005208 hs2005249; omega) (by clear * - m2 m6 m7 hs2004861 hs2005160 hs2005208; omega); rcases hR with hR | hR; (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004859 l2004885 w2005253 w2005254 hR; omega); (next => clear * - hR; omega)
    clear A2005252
    have l2005256 := L0 (1) (s 4 + q) (by clear * - hs2005255; omega) (by clear * - hs2005255; omega)
    have l2005257 := L0 (1) (s 4 + q - 1) (by clear * - hs2005255; omega) (by clear * - hs2005255; omega)
    have A2005258 := loc2t (s 5 + q)
    have w2005259 := Wc (s 5) (s 5 + q) (by ring)
    have w2005260 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2005261 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 hs2005208 hs2005249 hs2005255; omega
    clear A2005258
    have l2005262 := L0 (1) (s 5 + q) (by clear * - hs2005261; omega) (by clear * - hs2005261; omega)
    have l2005263 := L0 (1) (s 5 + q - 1) (by clear * - hs2005261; omega) (by clear * - hs2005261; omega)
    have A2005264 := loc2t (s 7 + q)
    have w2005265 := Wc (s 7) (s 7 + q) (by ring)
    have w2005266 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2005267 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m6 m7 hs2005160 hs2005249; omega
    clear A2005264
    have l2005268 := L1 (1) (s 7 + q) (by clear * - hs2005267; omega) (by clear * - hs2005267; omega)
    have l2005269 := L1 (1) (s 7 + q - 1) (by clear * - hs2005267; omega) (by clear * - hs2005267; omega)
    have A2005270 := loc2u (s 0 - q)
    have w2005271 := Wc (s 0 - q) (s 0) (by ring)
    have w2005272 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005270 (by clear * - m6 m7 m8 m9 hlast hs2005208; omega) (by clear * - hs2005255; omega); clear * - j0 j2 j3 p2 p3 g0 g2 g3 w2004859 l2004885 w2005253 l2005256 w2005272 hR; omega)

theorem sub2005156 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 4 + 0 * K))
    (hs2004891 : s 4 - q = (s 1 + 0 * K))
    (hs2004898 : s 0 + q = (s 3 + 0 * K))
    (hs2005153 : s 3 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2004885 := L4 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m4 hs2004861; omega)
  have l2004886 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004889 := Wc (s 4 - q) (s 4) (by ring)
  have w2004890 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l2004892 := L1 (0) (s 4 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2004893 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004896 := Wc (s 0) (s 0 + q) (by ring)
  have w2004897 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l2005147 := L3 (0) (s 0 + q) (by clear * - hs2004898; omega) (by clear * - m0 hs2004861; omega)
  have l2005148 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2004898; omega) (by clear * - hs2004898; omega)
  have w2005151 := Wc (s 3 - q) (s 3) (by ring)
  have w2005152 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l2005154 := L0 (0) (s 3 - q) (by clear * - hs2004898; omega) (by clear * - m3 hs2004861; omega)
  have l2005155 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs2004898; omega) (by clear * - hs2004898; omega)
  have A2005157 := loc2t (s 8 + q)
  have w2005158 := Wc (s 8) (s 8 + q) (by ring)
  have w2005159 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs2005160 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by have hR := rT_18_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005157 (by clear * - hq1 hq2; omega) (by clear * - m8 m9 hlast hs2004898; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2005159 hR; omega); (next => clear * - j8 g8 w2005159 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p0 g0 g8 w2005158 w2005159 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2005158 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j8 p2 g2 g8 w2005158 w2005159 hR; omega); (next => clear * - hR; omega)
  clear A2005157
  rcases hs2005160 with hs2005160 | hs2005160 | hs2005160 | hs2005160
  ·
    have l2005161 := L9 (0) (s 8 + q) (by clear * - hs2005160; omega) (by clear * - hs2005160; omega)
    have l2005162 := L9 (0) (s 8 + q - 1) (by clear * - hs2005160; omega) (by clear * - hs2005160; omega)
    have A2005163 := loc2t (s 3 + q)
    have w2005164 := Wc (s 3) (s 3 + q) (by ring)
    have w2005165 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2005166 : s 3 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005163 (by clear * - hA m0 m1 m2 hs2004898 hs2005160; omega) (by clear * - m3 m4 m5 m6 m7 hs2005160; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j3 j5 j6 j7 j8 k5 k7 p1 p2 p3 p5 p6 p7 p8 p0 g2 g3 g6 g8 w2004859 w2004860 l2004885 l2004886 w2005158 l2005161 w2005164 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A2005163
    rcases hs2005166 with hs2005166 | hs2005166
    ·
      have l2005167 := L9 (0) (s 3 + q) (by clear * - hs2005166; omega) (by clear * - m3 m4 m5 m6 m7 hs2005160; omega)
      have l2005168 := L8 (0) (s 3 + q - 1) (by clear * - hA m0 m1 m2 hs2004898 hs2005160; omega) (by clear * - hs2005166; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2004860 l2004886 w2005164 l2005167; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 k2 k3 p1 p2 p3 p0 g2 g3 w2004860 l2004886 w2005164 l2005167; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2004860 l2004886 w2005164 l2005167; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2004860 l2004886 w2005164 l2005167; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k5 k7 p1 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w2004860 l2004886 w2004897 l2005148 w2005164 w2005165 l2005167 l2005168; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2004860 l2004886 w2005164 l2005167; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j5 j6 j7 j8 k5 k7 p1 p2 p3 p5 p6 p7 p8 p0 g2 g6 g8 w2004859 w2004860 l2004885 l2004886 w2005164 w2005165 l2005167 l2005168; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w2004860 l2004886 w2005164 l2005167; omega
      have e8 : v 8 = 1 := by clear * - j0 j3 j8 k3 p1 p0 g8 w2004860 l2004886 w2005159 l2005162 w2005165 l2005168; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p0 g9 w2004860 l2004886 w2005164 l2005167; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005169 := L9 (0) (s 3 + q) (by clear * - hs2005166; omega) (by clear * - hs2005166; omega)
      have l2005170 := L9 (0) (s 3 + q - 1) (by clear * - hs2005166; omega) (by clear * - hs2005166; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2004860 l2004886 w2005164 l2005169; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 k2 k3 p1 p2 p3 p0 g2 g3 w2004860 l2004886 w2005164 l2005169; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2004860 l2004886 w2005164 l2005169; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2004860 l2004886 w2005164 l2005169; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k5 k7 p1 p4 p5 p6 p7 p8 p0 g4 g6 g8 w2004860 l2004886 w2005158 l2005161 w2005164 l2005169; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2004860 l2004886 w2005164 l2005169; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j3 j5 j6 j7 j8 k5 k7 p1 p2 p3 p5 p6 p7 p8 p0 g2 g3 g6 g8 w2004859 w2004860 l2004885 l2004886 w2005158 l2005161 w2005164 l2005169; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w2004860 l2004886 w2005164 l2005169; omega
      have e8 : v 8 = 1 := by clear * - j0 j2 j3 j5 j6 j7 j8 k5 k7 p1 p2 p3 p5 p6 p7 p8 p0 g2 g3 g6 g8 w2004859 w2004860 l2004885 l2004886 w2005158 l2005161 w2005164 l2005169; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p0 g9 w2004860 l2004886 w2005164 l2005169; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
  ·
    have l2005171 := L1 (1) (s 8 + q) (by clear * - hs2005160; omega) (by clear * - m1 hs2005160; omega)
    have l2005172 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs2005160; omega) (by clear * - hs2005160; omega)
    have A2005173 := loc2t (s 4 + q)
    have w2005174 := Wc (s 4) (s 4 + q) (by ring)
    have w2005175 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2005176 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005173 (by clear * - hA m0 m8 m9 hlast hs2004861 hs2005160; omega) (by clear * - hq1 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005158 l2005171 w2005175 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005158 l2005171 w2005175 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004859 l2004885 w2005174 w2005175 hR; omega); (next => clear * - hR; omega)
    clear A2005173
    rcases hs2005176 with hs2005176 | hs2005176
    ·
      have l2005177 := L9 (0) (s 4 + q) (by clear * - hs2005176; omega) (by clear * - hs2005176; omega)
      have l2005178 := L9 (0) (s 4 + q - 1) (by clear * - hs2005176; omega) (by clear * - hs2005176; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p4 p0 g0 w2004860 l2004886 w2005175 l2005178; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004859 w2004860 l2004885 l2004886 w2005174 w2005175 l2005177 l2005178; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p4 p0 g2 w2004860 l2004886 w2005175 l2005178; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p4 p0 g3 w2004860 l2004886 w2005175 l2005178; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005174 w2005175 l2005177 l2005178; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p4 p0 g5 w2004860 l2004886 w2005175 l2005178; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j3 j5 j6 j7 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 w2004859 w2004860 l2004885 l2004886 w2005159 l2005172 w2005175 l2005178; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p4 p0 g7 w2004860 l2004886 w2005175 l2005178; omega
      have e8 : v 8 = 1 := by clear * - j0 j2 j3 j5 j6 j7 j8 j9 k5 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g3 g6 g8 w2004859 w2004860 l2004885 l2004886 w2005175 l2005178; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p4 p0 g9 w2004860 l2004886 w2005175 l2005178; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005179 := L0 (1) (s 4 + q) (by clear * - hs2005176; omega) (by clear * - hs2005176; omega)
      have l2005180 := L0 (1) (s 4 + q - 1) (by clear * - hs2005176; omega) (by clear * - hs2005176; omega)
      have A2005181 := loc2t (s 5 + q)
      have w2005182 := Wc (s 5) (s 5 + q) (by ring)
      have w2005183 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs2005184 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs2005160 hs2005176; omega
      clear A2005181
      have l2005185 := L0 (1) (s 5 + q) (by clear * - hs2005184; omega) (by clear * - hs2005184; omega)
      have l2005186 := L0 (1) (s 5 + q - 1) (by clear * - hs2005184; omega) (by clear * - hs2005184; omega)
      have A2005187 := loc2t (s 6 + q)
      have w2005188 := Wc (s 6) (s 6 + q) (by ring)
      have w2005189 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs2005190 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs2005160 hs2005176; omega
      clear A2005187
      have l2005191 := L0 (1) (s 6 + q) (by clear * - hs2005190; omega) (by clear * - hs2005190; omega)
      have l2005192 := L0 (1) (s 6 + q - 1) (by clear * - hs2005190; omega) (by clear * - hs2005190; omega)
      have A2005193 := loc2t (s 7 + q)
      have w2005194 := Wc (s 7) (s 7 + q) (by ring)
      have w2005195 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs2005196 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs2005160 hs2005176; omega
      clear A2005193
      have l2005197 := L0 (1) (s 7 + q) (by clear * - hs2005196; omega) (by clear * - hs2005196; omega)
      have l2005198 := L0 (1) (s 7 + q - 1) (by clear * - hs2005196; omega) (by clear * - hs2005196; omega)
      have A2005199 := loc2u (s 0 - q)
      have w2005200 := Wc (s 0 - q) (s 0) (by ring)
      have w2005201 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (have hR := rU_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005199 (by clear * - m4 m5 m6 m7 hs2004861 hs2004898 hs2005160; omega) (by clear * - hs2005176; omega); clear * - j0 j2 j3 p2 p3 g0 g2 g3 w2004859 l2004885 w2005174 l2005179 w2005201 hR; omega)
  ·
    have l2005202 := L1 (1) (s 8 + q) (by clear * - hs2005160; omega) (by clear * - hs2005160; omega)
    have l2005203 := L1 (1) (s 8 + q - 1) (by clear * - hs2005160; omega) (by clear * - hs2005160; omega)
    exact sub2005204 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2004891 hs2004898 hs2005153 hs2005160
  ·
    have l2005273 := L2 (1) (s 8 + q) (by clear * - hs2005160; omega) (by clear * - hs2005160; omega)
    have l2005274 := L2 (1) (s 8 + q - 1) (by clear * - hs2005160; omega) (by clear * - hs2005160; omega)
    have A2005275 := loc2t (s 3 + q)
    have w2005276 := Wc (s 3) (s 3 + q) (by ring)
    have w2005277 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2005278 : s 3 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) ∨ s 3 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005275 (by clear * - m1 hs2004861 hs2005160; omega) (by clear * - hq1 hs2004898; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w2004859 l2004885 w2005276 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j6 p6 g3 g6 w2005276 w2005277 hR; omega); (next => clear * - j3 j7 p3 p7 p8 g3 g7 w2005159 l2005274 w2005276 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p3 g3 g8 w2005159 l2005274 w2005276 hR; omega); (next => clear * - j3 j8 p3 g3 g8 w2005159 l2005274 w2005276 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A2005275
    rcases hs2005278 with hs2005278 | hs2005278 | hs2005278 | hs2005278 | hs2005278 | hs2005278
    ·
      have l2005279 := L5 (0) (s 3 + q) (by clear * - hs2005278; omega) (by clear * - m5 hs2005278; omega)
      have l2005280 := L4 (0) (s 3 + q - 1) (by clear * - m1 hs2004861 hs2005160; omega) (by clear * - hs2005278; omega)
      have A2005281 := loc2t (s 2 + q)
      have w2005282 := Wc (s 2) (s 2 + q) (by ring)
      have w2005283 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2005284 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - m1 hs2004861 hs2005160 hs2005278; omega
      clear A2005281
      have l2005285 := L4 (0) (s 2 + q) (by clear * - hs2005284; omega) (by clear * - hs2005284; omega)
      have l2005286 := L4 (0) (s 2 + q - 1) (by clear * - hs2005284; omega) (by clear * - hs2005284; omega)
      have A2005287 := loc2t (s 4 + q)
      have w2005288 := Wc (s 4) (s 4 + q) (by ring)
      have w2005289 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2005290 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by have hR := rT_12_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005287 (by clear * - m3 hs2005278; omega) (by clear * - hq1 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 p3 p4 p7 p8 g3 g7 w2005159 l2005274 w2005289 hR; omega); (next => clear * - j3 j7 p3 p4 p7 p8 g3 g7 w2005159 l2005274 w2005289 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p3 p4 g3 g8 w2005159 l2005274 w2005289 hR; omega); (next => clear * - j3 j8 p3 p4 g3 g8 w2005159 l2005274 w2005289 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004859 l2004885 w2005288 w2005289 hR; omega); (next => clear * - j0 j2 j9 p2 p9 p0 g0 g2 g9 w2004859 l2004885 w2005158 l2005273 w2005288 hR; omega)
      clear A2005287
      rcases hs2005290 with hs2005290 | hs2005290 | hs2005290 | hs2005290 | hs2005290
      ·
        have l2005291 := L5 (0) (s 4 + q) (by clear * - hs2005290; omega) (by clear * - hs2005290; omega)
        have l2005292 := L5 (0) (s 4 + q - 1) (by clear * - hs2005290; omega) (by clear * - hs2005290; omega)
        have e0 : v 0 = -1 := by clear * - j0 j2 j9 p1 p2 p9 p0 g0 g2 g9 w2004859 w2004860 l2004885 l2004886 w2005158 l2005273 w2005276 l2005279 w2005288 l2005291; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j9 p1 p2 p9 p0 g0 g2 g9 w2004859 w2004860 l2004885 l2004886 w2005158 l2005273 w2005276 l2005279 w2005288 l2005291; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w2004859 l2004885 w2005277 l2005280; omega
        have e3 : v 3 = -1 := by clear * - j2 j3 p2 p3 g2 g3 w2004859 l2004885 w2005276 l2005279 w2005288 l2005291; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 g4 w2005276 l2005279 w2005288 l2005291; omega
        have e5 : v 5 = -1 := by clear * - j5 p5 g5 w2005288 l2005291; omega
        have e6 : v 6 = 1 := by clear * - j0 j2 j6 j7 j8 j9 k7 p1 p2 p6 p7 p8 p9 p0 g2 g6 g8 g9 w2004859 w2004860 l2004885 l2004886 w2005158 l2005273 w2005276 l2005279 w2005288 l2005291; omega
        have e7 : v 7 = -1 := by clear * - j0 j2 j9 k7 p1 p2 p9 p0 g2 g7 g9 w2004859 w2004860 l2004885 l2004886 w2005158 l2005273 w2005276 l2005279 w2005288 l2005291; omega
        have e8 : v 8 = 1 := by clear * - j8 g8 w2005158 w2005159 l2005273 l2005274; omega
        have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2004897 l2005148 w2005158 l2005273; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
      ·
        have l2005293 := L6 (0) (s 4 + q) (by clear * - hs2005290; omega) (by clear * - m6 hs2005290; omega)
        have l2005294 := L5 (0) (s 4 + q - 1) (by clear * - m3 hs2005278; omega) (by clear * - hs2005290; omega)
        have A2005295 := loc2t (s 5 + q)
        have w2005296 := Wc (s 5) (s 5 + q) (by ring)
        have w2005297 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        have hs2005298 : s 5 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 5 + q ∧ s 5 + q < (s 3 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005295 (by clear * - hA m6 m7 m8 m9 hlast hs2004861 hs2004898 hs2005278 hs2005290; omega) (by clear * - m5 m6 m7 hs2005160; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w2005276 l2005279 w2005296 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
        clear A2005295
        rcases hs2005298 with hs2005298 | hs2005298
        ·
          have l2005299 := L2 (1) (s 5 + q) (by clear * - hs2005298; omega) (by clear * - m5 m6 m7 hs2005160; omega)
          have l2005300 := L1 (1) (s 5 + q - 1) (by clear * - m1 hs2005298; omega) (by clear * - hs2005298; omega)
          have e0 : v 0 = -1 := by clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2004886 w2005158 l2005273 w2005276 l2005279 w2005296 l2005299; omega
          have e1 : v 1 = 2 := by clear * - j0 j1 j2 j9 k2 p1 p2 p9 p0 g2 g9 w2004860 l2004886 w2005158 l2005273 w2005276 l2005279 w2005296 l2005299; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w2004859 l2004885 w2005277 l2005280; omega
          have e3 : v 3 = -1 := by clear * - j3 p3 g3 w2005276 l2005279 w2005296 l2005299; omega
          have e4 : v 4 = 1 := by clear * - j4 p3 p4 g4 w2005276 w2005277 l2005279 l2005280 w2005296 l2005299; omega
          have e5 : v 5 = -1 := by clear * - j5 p3 p5 g5 w2005277 l2005280 w2005296 l2005299; omega
          have e6 : v 6 = 1 := by clear * - j6 p3 p6 g6 w2005277 l2005280 w2005288 l2005293 w2005296 l2005299; omega
          have e7 : v 7 = -1 := by clear * - j7 p3 p7 p8 g7 w2005159 l2005274 w2005277 l2005280 w2005288 l2005293; omega
          have e8 : v 8 = 1 := by clear * - j8 g8 w2005158 w2005159 l2005273 l2005274; omega
          have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2004897 l2005148 w2005158 l2005273; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
        ·
          have l2005301 := L2 (1) (s 5 + q) (by clear * - hs2005298; omega) (by clear * - hs2005298; omega)
          have l2005302 := L2 (1) (s 5 + q - 1) (by clear * - hs2005298; omega) (by clear * - hs2005298; omega)
          have e0 : v 0 = -1 := by clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2004886 w2005158 l2005273 w2005276 l2005279 w2005296 l2005301; omega
          have e1 : v 1 = 2 := by clear * - j0 j1 j2 j9 p1 p2 p3 p9 p0 g0 g2 g9 w2004859 w2004860 l2004885 l2004886 w2005158 l2005273 w2005276 w2005277 l2005279 l2005280 w2005296 l2005301; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w2004859 l2004885 w2005277 l2005280; omega
          have e3 : v 3 = -1 := by clear * - j3 p3 g3 w2005276 l2005279 w2005296 l2005301; omega
          have e4 : v 4 = 1 := by clear * - j4 p3 p4 g4 w2005276 w2005277 l2005279 l2005280 w2005296 l2005301; omega
          have e5 : v 5 = -1 := by clear * - j5 p3 p5 g5 w2005277 l2005280 w2005296 l2005301; omega
          have e6 : v 6 = 1 := by clear * - j6 p3 p6 g6 w2005277 l2005280 w2005288 l2005293 w2005296 l2005301; omega
          have e7 : v 7 = -1 := by clear * - j7 p3 p7 p8 g7 w2005159 l2005274 w2005277 l2005280 w2005288 l2005293; omega
          have e8 : v 8 = 1 := by clear * - j8 g8 w2005158 w2005159 l2005273 l2005274; omega
          have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2004897 l2005148 w2005158 l2005273; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
      ·
        have l2005303 := L7 (0) (s 4 + q) (by clear * - hs2005290; omega) (by clear * - hs2005290; omega)
        have l2005304 := L7 (0) (s 4 + q - 1) (by clear * - hs2005290; omega) (by clear * - hs2005290; omega)
        have e0 : v 0 = -1 := by clear * - j0 j9 p1 p4 p8 p9 p0 g0 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005289 l2005304; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j9 k2 p1 p2 p4 p8 p9 p0 g2 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005289 l2005304; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w2004859 l2004885 w2005277 l2005280; omega
        have e3 : v 3 = -1 := by clear * - j3 p3 p4 p8 g3 w2005159 l2005274 w2005289 l2005304; omega
        have e4 : v 4 = 1 := by clear * - j4 p3 p8 g4 w2005159 l2005274 w2005277 l2005280 w2005289 l2005304; omega
        have e5 : v 5 = -1 := by clear * - j0 j9 k5 p1 p4 p8 p9 p0 g5 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005289 l2005304; omega
        have e6 : v 6 = 1 := by clear * - j0 j2 j5 j6 j7 j9 k5 k7 p1 p2 p4 p5 p6 p7 p8 p9 p0 g2 g6 g9 w2004859 w2004860 l2004885 l2004886 w2005158 w2005159 l2005273 l2005274 w2005289 l2005304; omega
        have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p4 p8 p9 p0 g7 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005289 l2005304; omega
        have e8 : v 8 = 1 := by clear * - j8 g8 w2005158 w2005159 l2005273 l2005274; omega
        have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2004897 l2005148 w2005158 l2005273; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
      ·
        have l2005305 := L8 (0) (s 4 + q) (by clear * - hs2005290; omega) (by clear * - m8 hs2005290; omega)
        have l2005306 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs2005290; omega) (by clear * - hs2005290; omega)
        have e0 : v 0 = -1 := by clear * - j0 j9 p1 p4 p8 p9 p0 g0 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005289 l2005306; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j9 p1 p2 p3 p4 p8 p9 p0 g0 g2 g9 w2004859 w2004860 l2004885 l2004886 w2005158 w2005159 l2005273 l2005274 w2005277 l2005280 w2005289 l2005306; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w2004859 l2004885 w2005277 l2005280; omega
        have e3 : v 3 = -1 := by clear * - j3 p3 p4 p8 g3 w2005159 l2005274 w2005289 l2005306; omega
        have e4 : v 4 = 1 := by clear * - j4 p3 p8 g4 w2005159 l2005274 w2005277 l2005280 w2005289 l2005306; omega
        have e5 : v 5 = -1 := by clear * - j0 j9 k5 p1 p4 p8 p9 p0 g5 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005289 l2005306; omega
        have e6 : v 6 = 1 := by clear * - j0 j2 j5 j6 j7 j9 k5 k7 p1 p2 p4 p5 p6 p7 p8 p9 p0 g2 g6 g9 w2004859 w2004860 l2004885 l2004886 w2005158 w2005159 l2005273 l2005274 w2005289 l2005306; omega
        have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p4 p8 p9 p0 g7 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005289 l2005306; omega
        have e8 : v 8 = 1 := by clear * - j8 g8 w2005158 w2005159 l2005273 l2005274; omega
        have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2004897 l2005148 w2005158 l2005273; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
      ·
        have l2005307 := L9 (0) (s 4 + q) (by clear * - hs2005290; omega) (by clear * - hs2005290; omega)
        have l2005308 := L9 (0) (s 4 + q - 1) (by clear * - hs2005290; omega) (by clear * - hs2005290; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 p4 p0 g0 w2004860 l2004886 w2005289 l2005308; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p4 p0 g2 g3 w2004859 w2004860 l2004885 l2004886 w2005277 l2005280 w2005289 l2005308; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 p4 p0 g2 w2004860 l2004886 w2005289 l2005308; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 p4 p0 g3 w2004860 l2004886 w2005289 l2005308; omega
        have e4 : v 4 = 1 := by clear * - j4 p3 p0 g4 w2004897 l2005148 w2005277 l2005280 w2005289 l2005308; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 p4 p0 g5 w2004860 l2004886 w2005289 l2005308; omega
        have e6 : v 6 = 1 := by clear * - j0 j2 j5 j6 j7 j8 k5 k7 p1 p2 p4 p5 p6 p7 p8 p0 g2 g6 g8 w2004859 w2004860 l2004885 l2004886 w2005158 l2005273 w2005289 l2005308; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 p4 p0 g7 w2004860 l2004886 w2005289 l2005308; omega
        have e8 : v 8 = 1 := by clear * - j8 g8 w2005158 w2005159 l2005273 l2005274; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p1 p4 p0 g9 w2004860 l2004886 w2005289 l2005308; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005309 := L5 (0) (s 3 + q) (by clear * - hs2005278; omega) (by clear * - hs2005278; omega)
      have l2005310 := L5 (0) (s 3 + q - 1) (by clear * - hs2005278; omega) (by clear * - hs2005278; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p3 p9 p0 g0 g9 w2004860 l2004886 w2005158 l2005273 w2005276 w2005277 l2005309 l2005310; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j9 k2 p1 p2 p3 p9 p0 g2 g9 w2004860 l2004886 w2005158 l2005273 w2005276 w2005277 l2005309 l2005310; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 j5 j9 k5 p1 p2 p5 p9 p0 g2 g9 w2004859 w2004860 l2004885 l2004886 w2005158 l2005273 w2005276 l2005309; omega
      have e3 : v 3 = -1 := by clear * - j3 g3 w2005276 w2005277 l2005309 l2005310; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j9 k5 p1 p3 p4 p5 p9 p0 g4 g9 w2004860 l2004886 w2005158 l2005273 w2005276 w2005277 l2005309 l2005310; omega
      have e5 : v 5 = -1 := by clear * - j0 j9 k5 p1 p3 p9 p0 g5 g9 w2004860 l2004886 w2005158 l2005273 w2005276 w2005277 l2005309 l2005310; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 j9 k7 p1 p3 p6 p7 p8 p9 p0 g6 g8 g9 w2004860 l2004886 w2005158 l2005273 w2005276 w2005277 l2005309 l2005310; omega
      have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p3 p9 p0 g7 g9 w2004860 l2004886 w2005158 l2005273 w2005276 w2005277 l2005309 l2005310; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w2005158 w2005159 l2005273 l2005274; omega
      have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2004897 l2005148 w2005158 l2005273; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005311 := L7 (0) (s 3 + q) (by clear * - hs2005278; omega) (by clear * - m7 hs2005278; omega)
      have l2005312 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs2005278; omega) (by clear * - hs2005278; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p8 p9 p0 g0 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005276 l2005311; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j9 k2 p1 p2 p8 p9 p0 g2 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005276 l2005311; omega
      have e2 : v 2 = -1 := by clear * - j0 j9 k2 p1 p8 p9 p0 g2 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005276 l2005311; omega
      have e3 : v 3 = -1 := by clear * - j3 p3 p8 g3 w2005159 l2005274 w2005276 l2005311; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j9 k5 p1 p3 p4 p5 p6 p8 p9 p0 g4 g6 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005276 w2005277 l2005311 l2005312; omega
      have e5 : v 5 = -1 := by clear * - j0 j9 k5 p1 p8 p9 p0 g5 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005276 l2005311; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j5 j6 j9 k5 p1 p2 p3 p5 p6 p8 p9 p0 g2 g6 g9 w2004859 w2004860 l2004885 l2004886 w2005158 w2005159 l2005273 l2005274 w2005276 w2005277 l2005311 l2005312; omega
      have e7 : v 7 = -1 := by clear * - j7 p3 p7 p8 g7 w2005159 l2005274 w2005277 l2005312; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w2005158 w2005159 l2005273 l2005274; omega
      have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2004897 l2005148 w2005158 l2005273; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005313 := L7 (0) (s 3 + q) (by clear * - hs2005278; omega) (by clear * - hs2005278; omega)
      have l2005314 := L7 (0) (s 3 + q - 1) (by clear * - hs2005278; omega) (by clear * - hs2005278; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p8 p9 p0 g0 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005276 l2005313; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j9 k2 p1 p2 p8 p9 p0 g2 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005276 l2005313; omega
      have e2 : v 2 = -1 := by clear * - j0 j9 k2 p1 p8 p9 p0 g2 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005276 l2005313; omega
      have e3 : v 3 = -1 := by clear * - j3 p3 p8 g3 w2005159 l2005274 w2005276 l2005313; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j9 k5 k7 p1 p4 p5 p6 p7 p8 p9 p0 g4 g6 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005276 l2005313; omega
      have e5 : v 5 = -1 := by clear * - j0 j9 k5 p1 p8 p9 p0 g5 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005276 l2005313; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j5 j6 j7 j9 k5 k7 p1 p2 p5 p6 p7 p8 p9 p0 g2 g6 g9 w2004859 w2004860 l2004885 l2004886 w2005158 w2005159 l2005273 l2005274 w2005276 l2005313; omega
      have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p8 p9 p0 g7 g9 w2004860 l2004886 w2005158 w2005159 l2005273 l2005274 w2005276 l2005313; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w2005158 w2005159 l2005273 l2005274; omega
      have e9 : v 9 = -1 := by clear * - j9 p9 p0 g9 w2004897 l2005148 w2005158 l2005273; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005315 := L9 (0) (s 3 + q) (by clear * - hs2005278; omega) (by clear * - hq1 hs2004898; omega)
      have l2005316 := L8 (0) (s 3 + q - 1) (by clear * - m8 hs2005278; omega) (by clear * - hs2005278; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2004860 l2004886 w2005276 l2005315; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 k2 k3 p1 p2 p3 p0 g2 g3 w2004860 l2004886 w2005276 l2005315; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2004860 l2004886 w2005276 l2005315; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2004860 l2004886 w2005276 l2005315; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k5 k7 p1 p4 p5 p6 p7 p8 p0 g4 g6 g8 w2004860 l2004886 w2004897 l2005148 w2005158 l2005273 w2005276 l2005315; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2004860 l2004886 w2005276 l2005315; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j5 j6 j7 j8 k5 k7 p1 p2 p5 p6 p7 p8 p0 g2 g6 g8 w2004859 w2004860 l2004885 l2004886 w2005158 l2005273 w2005276 l2005315; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w2004860 l2004886 w2005276 l2005315; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w2005158 w2005159 l2005273 l2005274; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p0 g9 w2004860 l2004886 w2005276 l2005315; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005317 := L9 (0) (s 3 + q) (by clear * - hs2005278; omega) (by clear * - hs2005278; omega)
      have l2005318 := L9 (0) (s 3 + q - 1) (by clear * - hs2005278; omega) (by clear * - hs2005278; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2004860 l2004886 w2005276 l2005317; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g2 g3 w2004860 l2004886 w2004897 l2005148 w2005276 l2005317; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2004860 l2004886 w2005276 l2005317; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2004860 l2004886 w2005276 l2005317; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k5 k7 p1 p4 p5 p6 p7 p8 p0 g4 g6 g8 w2004860 l2004886 w2004897 l2005148 w2005158 l2005273 w2005276 l2005317; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2004860 l2004886 w2005276 l2005317; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j5 j6 j7 j8 k5 k7 p1 p2 p5 p6 p7 p8 p0 g2 g6 g8 w2004859 w2004860 l2004885 l2004886 w2005158 l2005273 w2005276 l2005317; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w2004860 l2004886 w2005276 l2005317; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w2005158 w2005159 l2005273 l2005274; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p0 g9 w2004860 l2004886 w2005276 l2005317; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87

theorem sub2005149 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 4 + 0 * K))
    (hs2004891 : s 4 - q = (s 1 + 0 * K))
    (hs2004898 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2004885 := L4 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m4 hs2004861; omega)
  have l2004886 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004889 := Wc (s 4 - q) (s 4) (by ring)
  have w2004890 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l2004892 := L1 (0) (s 4 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2004893 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004896 := Wc (s 0) (s 0 + q) (by ring)
  have w2004897 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l2005147 := L3 (0) (s 0 + q) (by clear * - hs2004898; omega) (by clear * - m0 hs2004861; omega)
  have l2005148 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2004898; omega) (by clear * - hs2004898; omega)
  have A2005150 := loc2u (s 3 - q)
  have w2005151 := Wc (s 3 - q) (s 3) (by ring)
  have w2005152 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs2005153 : s 3 - q = (s 0 + 0 * K) := by clear * - hs2004898; omega
  clear A2005150
  have l2005154 := L0 (0) (s 3 - q) (by clear * - hs2004898; omega) (by clear * - m3 hs2004861; omega)
  have l2005155 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs2004898; omega) (by clear * - hs2004898; omega)
  exact sub2005156 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2004891 hs2004898 hs2005153

theorem sub2004894 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 4 + 0 * K))
    (hs2004891 : s 4 - q = (s 1 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2004885 := L4 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m4 hs2004861; omega)
  have l2004886 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2004889 := Wc (s 4 - q) (s 4) (by ring)
  have w2004890 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l2004892 := L1 (0) (s 4 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2004893 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have A2004895 := loc2t (s 0 + q)
  have w2004896 := Wc (s 0) (s 0 + q) (by ring)
  have w2004897 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2004898 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) := by have hR := rT_2_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004895 (by clear * - hq1 hq2; omega) (by clear * - m0 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w2004896 hR; omega); (next => clear * - j1 p1 g1 w2004896 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A2004895
  rcases hs2004898 with hs2004898 | hs2004898 | hs2004898 | hs2004898 | hs2004898
  ·
    have l2004899 := L0 (0) (s 0 + q) (by clear * - hs2004898; omega) (by clear * - hs2004898; omega)
    have l2004900 := L0 (0) (s 0 + q - 1) (by clear * - hs2004898; omega) (by clear * - hs2004898; omega)
    have A2004901 := loc2t (s 4 + q)
    have w2004902 := Wc (s 4) (s 4 + q) (by ring)
    have w2004903 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2004904 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hA m4 m5 m6 m7 m8 m9 hlast hs2004861 hs2004898; omega
    clear A2004901
    have l2004905 := L0 (1) (s 4 + q) (by clear * - hs2004904; omega) (by clear * - hs2004904; omega)
    have l2004906 := L0 (1) (s 4 + q - 1) (by clear * - hs2004904; omega) (by clear * - hs2004904; omega)
    have A2004907 := loc2t (s 5 + q)
    have w2004908 := Wc (s 5) (s 5 + q) (by ring)
    have w2004909 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2004910 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 m8 m9 hlast hs2004898 hs2004904; omega
    clear A2004907
    have l2004911 := L0 (1) (s 5 + q) (by clear * - hs2004910; omega) (by clear * - hs2004910; omega)
    have l2004912 := L0 (1) (s 5 + q - 1) (by clear * - hs2004910; omega) (by clear * - hs2004910; omega)
    have A2004913 := loc2t (s 6 + q)
    have w2004914 := Wc (s 6) (s 6 + q) (by ring)
    have w2004915 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2004916 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 m8 m9 hlast hs2004898 hs2004904; omega
    clear A2004913
    have l2004917 := L0 (1) (s 6 + q) (by clear * - hs2004916; omega) (by clear * - hs2004916; omega)
    have l2004918 := L0 (1) (s 6 + q - 1) (by clear * - hs2004916; omega) (by clear * - hs2004916; omega)
    have A2004919 := loc2t (s 7 + q)
    have w2004920 := Wc (s 7) (s 7 + q) (by ring)
    have w2004921 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2004922 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 m8 m9 hlast hs2004898 hs2004904; omega
    clear A2004919
    have l2004923 := L0 (1) (s 7 + q) (by clear * - hs2004922; omega) (by clear * - hs2004922; omega)
    have l2004924 := L0 (1) (s 7 + q - 1) (by clear * - hs2004922; omega) (by clear * - hs2004922; omega)
    have A2004925 := loc2t (s 8 + q)
    have w2004926 := Wc (s 8) (s 8 + q) (by ring)
    have w2004927 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004925 (by clear * - m4 m5 m6 m7 hs2004904; omega) (by clear * - m8 m9 hlast hs2004898; omega); clear * - j0 j9 p9 p0 g0 g9 w2004926 hR; omega)
  ·
    have l2004928 := L2 (0) (s 0 + q) (by clear * - hs2004898; omega) (by clear * - m2 hs2004898; omega)
    have l2004929 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2004898; omega) (by clear * - hs2004898; omega)
    exact sub2004930 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2004891 hs2004898
  ·
    have l2005047 := L2 (0) (s 0 + q) (by clear * - hs2004898; omega) (by clear * - hs2004898; omega)
    have l2005048 := L2 (0) (s 0 + q - 1) (by clear * - hs2004898; omega) (by clear * - hs2004898; omega)
    exact sub2005049 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2004891 hs2004898
  ·
    have l2005147 := L3 (0) (s 0 + q) (by clear * - hs2004898; omega) (by clear * - m0 hs2004861; omega)
    have l2005148 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2004898; omega) (by clear * - hs2004898; omega)
    exact sub2005149 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2004891 hs2004898
  ·
    have l2005319 := L3 (0) (s 0 + q) (by clear * - hs2004898; omega) (by clear * - hs2004898; omega)
    have l2005320 := L3 (0) (s 0 + q - 1) (by clear * - hs2004898; omega) (by clear * - hs2004898; omega)
    have e0 : v 0 = -1 := by clear * - j0 p1 g0 w2004860 l2004886 w2004897 l2005320; omega
    have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 k2 k3 p1 p2 p3 g2 g3 w2004860 l2004886 w2004897 l2005320; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w2004860 l2004886 w2004897 l2005320; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w2004860 l2004886 w2004897 l2005320; omega
    have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j8 j9 k5 k7 k9 p1 p4 p5 p6 p7 p8 p9 p0 g4 g6 g8 w2004860 l2004886 w2004897 l2005320; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w2004860 l2004886 w2004897 l2005320; omega
    have e6 : v 6 = 1 := by clear * - j0 j2 j3 j5 j6 j7 j8 j9 k5 k7 k9 p1 p2 p3 p5 p6 p7 p8 p9 p0 g2 g3 g6 g8 w2004859 w2004860 l2004885 l2004886 w2004897 l2005320; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w2004860 l2004886 w2004897 l2005320; omega
    have e8 : v 8 = 1 := by clear * - j0 j2 j3 j5 j6 j7 j8 j9 k5 k7 k9 p1 p2 p3 p5 p6 p7 p8 p9 p0 g2 g3 g6 g8 w2004859 w2004860 l2004885 l2004886 w2004897 l2005320; omega
    have e9 : v 9 = -1 := by clear * - j0 k9 p1 g9 w2004860 l2004886 w2004897 l2005320; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87

theorem sub2004887 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2004885 := L4 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m4 hs2004861; omega)
  have l2004886 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004861; omega) (by clear * - hs2004861; omega)
  have A2004888 := loc2u (s 4 - q)
  have w2004889 := Wc (s 4 - q) (s 4) (by ring)
  have w2004890 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs2004891 : s 4 - q = (s 1 + 0 * K) := by clear * - hs2004861; omega
  clear A2004888
  have l2004892 := L1 (0) (s 4 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2004893 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  exact sub2004894 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2004891

theorem sub2005323 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2005321 := L4 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
  have l2005322 := L4 (0) (s 1 + q - 1) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
  have A2005324 := loc2u (s 8 - q)
  have w2005325 := Wc (s 8 - q) (s 8) (by ring)
  have w2005326 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have hs2005327 : ((s 1 + 0 * K) < s 8 - q ∧ s 8 - q < (s 2 + 0 * K)) ∨ ((s 6 + 0 * K) < s 8 - q ∧ s 8 - q < (s 7 + 0 * K)) := by have hR := rU_24_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005324 (by clear * - m5 m6 m7 hs2004861; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j8 p2 g2 g8 w2005325 w2005326 hR; omega); (next => clear * - j0 j2 j9 p1 p2 p9 p0 g0 g2 g9 w2004859 w2004860 l2005321 l2005322 w2005325 hR; omega); (next => clear * - j3 j8 p3 g3 g8 w2005325 w2005326 hR; omega); (next => clear * - j0 j2 j3 j5 j6 j7 j8 j9 k5 k7 p1 p2 p3 p5 p6 p7 p8 p9 p0 g2 g3 g6 g8 g9 w2004859 w2004860 l2005321 l2005322 w2005325 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2005322 w2005325 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2005322 w2005325 hR; omega); (next => clear * - j5 j8 p5 g5 g8 w2005325 w2005326 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 p1 p5 p6 p7 p8 p9 p0 g5 g6 g8 g9 w2004860 l2005322 w2005325 hR; omega); (next => clear * - j0 j5 j7 j9 k7 p1 p5 p7 p8 p9 p0 g5 g9 w2004860 l2005322 w2005325 w2005326 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w2005325 hR; omega); (next => clear * - j8 p8 g8 w2005325 hR; omega)
  clear A2005324
  rcases hs2005327 with hs2005327 | hs2005327
  ·
    have l2005328 := L1 (0) (s 8 - q) (by clear * - hs2005327; omega) (by clear * - hs2005327; omega)
    have l2005329 := L1 (0) (s 8 - q - 1) (by clear * - hs2005327; omega) (by clear * - hs2005327; omega)
    have A2005330 := loc2t (s 4 + q)
    have w2005331 := Wc (s 4) (s 4 + q) (by ring)
    have w2005332 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2005333 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005330 (by clear * - m2 m3 hs2005327; omega) (by clear * - hq1 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005325 l2005328 w2005332 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005325 l2005328 w2005332 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004859 w2004860 l2005321 l2005322 w2005332 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004859 w2004860 l2005321 l2005322 w2005332 hR; omega); (next => clear * - hR; omega)
    clear A2005330
    have l2005334 := L0 (1) (s 4 + q) (by clear * - hs2005333; omega) (by clear * - hs2005333; omega)
    have l2005335 := L0 (1) (s 4 + q - 1) (by clear * - hs2005333; omega) (by clear * - hs2005333; omega)
    have A2005336 := loc2t (s 5 + q)
    have w2005337 := Wc (s 5) (s 5 + q) (by ring)
    have w2005338 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2005339 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005336 (by clear * - hs2004861 hs2005333; omega) (by clear * - hq1 m5 m6 m7 hs2005327; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2004860 l2005322 w2005337 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2004860 l2005322 w2005337 hR; omega)
    clear A2005336
    have l2005340 := L0 (1) (s 5 + q) (by clear * - hs2005339; omega) (by clear * - hs2005339; omega)
    have l2005341 := L0 (1) (s 5 + q - 1) (by clear * - hs2005339; omega) (by clear * - hs2005339; omega)
    have A2005342 := loc2t (s 6 + q)
    have w2005343 := Wc (s 6) (s 6 + q) (by ring)
    have w2005344 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2005345 : s 6 + q = (s 1 + 1 * K) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005342 (by clear * - m5 hs2004861 hs2005333; omega) (by clear * - m6 m7 hs2004861 hs2005327 hs2005339; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j7 p1 p7 p8 g1 g7 w2005326 l2005329 w2005343 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p5 p6 g1 g5 w2004860 l2005322 w2005344 hR; omega)
    clear A2005342
    have l2005346 := L1 (1) (s 6 + q) (by clear * - hs2005345; omega) (by clear * - m6 m7 hs2004861 hs2005327 hs2005339; omega)
    have l2005347 := L0 (1) (s 6 + q - 1) (by clear * - m5 hs2004861 hs2005333; omega) (by clear * - hs2005345; omega)
    have A2005348 := loc2t (s 7 + q)
    have w2005349 := Wc (s 7) (s 7 + q) (by ring)
    have w2005350 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2005351 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m6 m7 hs2004861 hs2005327 hs2005339 hs2005345; omega
    clear A2005348
    have l2005352 := L1 (1) (s 7 + q) (by clear * - hs2005351; omega) (by clear * - hs2005351; omega)
    have l2005353 := L1 (1) (s 7 + q - 1) (by clear * - hs2005351; omega) (by clear * - hs2005351; omega)
    have A2005354 := loc2t (s 8 + q)
    have w2005355 := Wc (s 8) (s 8 + q) (by ring)
    have w2005356 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2005357 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m6 m7 hs2004861 hs2005327 hs2005339 hs2005345; omega
    clear A2005354
    have l2005358 := L1 (1) (s 8 + q) (by clear * - hs2005357; omega) (by clear * - hs2005357; omega)
    have l2005359 := L1 (1) (s 8 + q - 1) (by clear * - hs2005357; omega) (by clear * - hs2005357; omega)
    have A2005360 := loc2u (s 1 - q)
    have w2005361 := Wc (s 1 - q) (s 1) (by ring)
    have w2005362 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2005363 : s 1 - q = (s 6 - 1 * K) := by clear * - hs2005345; omega
    clear A2005360
    have l2005364 := L6 (-1) (s 1 - q) (by clear * - hs2005345; omega) (by clear * - hs2005351; omega)
    have l2005365 := L5 (-1) (s 1 - q - 1) (by clear * - hs2005339; omega) (by clear * - hs2005345; omega)
    have A2005366 := loc2u (s 4 - q)
    have w2005367 := Wc (s 4 - q) (s 4) (by ring)
    have w2005368 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2005369 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by clear * - hs2004861 hs2005333 hs2005339; omega
    clear A2005366
    have l2005370 := L0 (0) (s 4 - q) (by clear * - hs2005369; omega) (by clear * - hs2004861; omega)
    have l2005371 := L0 (0) (s 4 - q - 1) (by clear * - hs2005369; omega) (by clear * - hs2004861; omega)
    have A2005372 := loc2u (s 5 - q)
    have w2005373 := Wc (s 5 - q) (s 5) (by ring)
    have w2005374 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005372 (by clear * - hs2004861; omega) (by clear * - m5 m6 m7 hs2005327; omega); clear * - j1 j5 p5 g1 g5 w2004860 l2005322 w2005373 hR; omega)
  ·
    have l2005375 := L6 (0) (s 8 - q) (by clear * - hs2005327; omega) (by clear * - hs2005327; omega)
    have l2005376 := L6 (0) (s 8 - q - 1) (by clear * - hs2005327; omega) (by clear * - hs2005327; omega)
    have A2005377 := loc2t (s 4 + q)
    have w2005378 := Wc (s 4) (s 4 + q) (by ring)
    have w2005379 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2005380 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005377 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 hs2005327; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004859 l2005321 w2005379 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004859 l2005321 w2005379 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2005322 w2005325 l2005375 w2005378 hR; omega); (next => clear * - j0 j2 j3 j5 j6 j9 k5 p1 p2 p3 p4 p5 p6 p9 p0 g2 g3 g6 g9 w2004859 w2004860 l2005321 l2005322 w2005325 l2005375 w2005379 hR; omega); (next => clear * - j2 j3 j7 p2 p3 p4 p7 g2 g3 g7 w2004859 l2005321 w2005378 w2005379 hR; omega); (next => clear * - j0 j2 j3 j9 p1 p2 p3 p4 p8 p9 p0 g0 g2 g3 g9 w2004859 w2004860 l2005321 l2005322 w2005325 w2005326 l2005375 l2005376 w2005379 hR; omega)
    clear A2005377
    have l2005381 := L5 (0) (s 4 + q) (by clear * - hs2005380; omega) (by clear * - hs2005380; omega)
    have l2005382 := L5 (0) (s 4 + q - 1) (by clear * - hs2005380; omega) (by clear * - hs2005380; omega)
    have A2005383 := loc2t (s 0 + q)
    have w2005384 := Wc (s 0) (s 0 + q) (by ring)
    have w2005385 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2005386 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by clear * - hA m0 m8 m9 hlast hs2004861 hs2005327 hs2005380; omega
    clear A2005383
    have l2005387 := L4 (0) (s 0 + q) (by clear * - hs2005386; omega) (by clear * - hs2005386; omega)
    have l2005388 := L4 (0) (s 0 + q - 1) (by clear * - hs2005386; omega) (by clear * - hs2005386; omega)
    have A2005389 := loc2t (s 5 + q)
    have w2005390 := Wc (s 5) (s 5 + q) (by ring)
    have w2005391 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005389 (by clear * - hA m0 m8 m9 hlast hs2004861 hs2005327 hs2005380; omega) (by clear * - m5 hs2005327; omega); rcases hR with hR | hR | hR; (next => clear * - j6 p6 g6 w2005390 hR; omega); (next => clear * - j0 j2 j3 j9 p1 p2 p3 p4 p8 p9 p0 g0 g2 g3 g9 w2004859 w2004860 l2005321 l2005322 w2005325 w2005326 l2005375 l2005376 w2005379 l2005382 w2005390 hR; omega); (next => clear * - j0 j2 j3 j9 p1 p2 p3 p4 p8 p9 p0 g0 g2 g3 g9 w2004859 w2004860 l2005321 l2005322 w2005325 w2005326 l2005375 l2005376 w2005379 l2005382 w2005390 hR; omega))

theorem sub2005458 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 6 + 0 * K))
    (hs2005427 : s 6 - q = (s 1 + 0 * K))
    (hs2005434 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)))
    (hs2005441 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)))
    (hs2005448 : s 3 + q = (s 7 + 0 * K))
    (hs2005455 : s 7 - q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2005421 := L6 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m6 hs2004861; omega)
  have l2005422 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005425 := Wc (s 6 - q) (s 6) (by ring)
  have w2005426 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l2005428 := L1 (0) (s 6 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2005429 := L0 (0) (s 6 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005432 := Wc (s 4) (s 4 + q) (by ring)
  have w2005433 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l2005435 := L7 (0) (s 4 + q) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have l2005436 := L7 (0) (s 4 + q - 1) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have w2005439 := Wc (s 2) (s 2 + q) (by ring)
  have w2005440 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l2005442 := L6 (0) (s 2 + q) (by clear * - hs2005441; omega) (by clear * - hs2005441; omega)
  have l2005443 := L6 (0) (s 2 + q - 1) (by clear * - hs2005441; omega) (by clear * - hs2005441; omega)
  have w2005446 := Wc (s 3) (s 3 + q) (by ring)
  have w2005447 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l2005449 := L7 (0) (s 3 + q) (by clear * - hs2005448; omega) (by clear * - m3 hs2005434; omega)
  have l2005450 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs2005441; omega) (by clear * - hs2005448; omega)
  have w2005453 := Wc (s 7 - q) (s 7) (by ring)
  have w2005454 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l2005456 := L3 (0) (s 7 - q) (by clear * - hs2005448; omega) (by clear * - hs2005434; omega)
  have l2005457 := L2 (0) (s 7 - q - 1) (by clear * - hs2005441; omega) (by clear * - hs2005448; omega)
  have A2005459 := loc2t (s 5 + q)
  have w2005460 := Wc (s 5) (s 5 + q) (by ring)
  have w2005461 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs2005462 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) ∨ s 5 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005459 (by clear * - m4 hs2005434; omega) (by clear * - hq1 m5 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2005432 l2005435 w2005460 hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2005432 l2005435 w2005460 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A2005459
  rcases hs2005462 with hs2005462 | hs2005462 | hs2005462 | hs2005462 | hs2005462
  ·
    have l2005463 := L7 (0) (s 5 + q) (by clear * - hs2005462; omega) (by clear * - hs2005462; omega)
    have l2005464 := L7 (0) (s 5 + q - 1) (by clear * - hs2005462; omega) (by clear * - hs2005462; omega)
    have A2005465 := loc2t (s 8 + q)
    have w2005466 := Wc (s 8) (s 8 + q) (by ring)
    have w2005467 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2005468 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) ∨ s 8 + q = (s 4 + 1 * K) ∨ ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) := by have hR := rT_18_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005465 (by clear * - hq1 hq2; omega) (by clear * - m0 m8 m9 hlast hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2005467 hR; omega); (next => clear * - j8 g8 w2005467 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p0 g0 g8 w2005466 w2005467 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2005466 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005467 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005467 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2005432 l2005435 w2005466 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2005432 l2005435 w2005466 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2005432 l2005435 w2005466 hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2005432 l2005435 w2005466 hR; omega)
    clear A2005465
    rcases hs2005468 with hs2005468 | hs2005468 | hs2005468 | hs2005468 | hs2005468
    ·
      have l2005469 := L9 (0) (s 8 + q) (by clear * - hs2005468; omega) (by clear * - hs2005468; omega)
      have l2005470 := L9 (0) (s 8 + q - 1) (by clear * - hs2005468; omega) (by clear * - hs2005468; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p8 p0 g0 w2004860 l2005422 w2005460 l2005463 w2005467 l2005470; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p8 p0 g2 g3 g4 w2004859 w2004860 l2005421 l2005422 w2005432 w2005433 l2005435 l2005436 w2005439 l2005442 w2005460 l2005463 w2005467 l2005470; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p8 p0 g2 w2004860 l2005422 w2005460 l2005463 w2005467 l2005470; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p8 p0 g3 w2004860 l2005422 w2005460 l2005463 w2005467 l2005470; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p8 p0 g5 w2004860 l2005422 w2005460 l2005463 w2005467 l2005470; omega
      have e6 : v 6 = 1 := by clear * - j0 j3 j4 j6 k3 p1 p3 p4 p6 p8 p0 g4 g6 w2004860 l2005422 w2005432 l2005435 w2005439 l2005442 w2005460 l2005463 w2005467 l2005470; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p8 p0 g7 w2004860 l2005422 w2005460 l2005463 w2005467 l2005470; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w2005466 w2005467 l2005469 l2005470; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p8 p0 g9 w2004860 l2005422 w2005460 l2005463 w2005467 l2005470; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005471 := L1 (1) (s 8 + q) (by clear * - hs2005468; omega) (by clear * - m1 hs2005468; omega)
      have l2005472 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs2005468; omega) (by clear * - hs2005468; omega)
      have A2005473 := loc2t (s 6 + q)
      have w2005474 := Wc (s 6) (s 6 + q) (by ring)
      have w2005475 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs2005476 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005473 (by clear * - hA m1 m2 m3 m4 hs2004861 hs2005462 hs2005468; omega) (by clear * - hs2005441 hs2005462 hs2005468; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 j5 p2 p3 p4 p5 p6 g2 g3 g5 w2005432 w2005433 l2005435 l2005436 w2005466 l2005471 w2005475 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 p6 g2 g3 g5 w2005432 w2005433 l2005435 l2005436 w2005466 l2005471 w2005475 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j5 p2 p3 p4 p5 p6 p0 g0 g2 g3 g5 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005474 w2005475 hR; omega); (next => clear * - hR; omega)
      clear A2005473
      rcases hs2005476 with hs2005476 | hs2005476
      ·
        have l2005477 := L9 (0) (s 6 + q) (by clear * - hs2005476; omega) (by clear * - hs2005476; omega)
        have l2005478 := L9 (0) (s 6 + q - 1) (by clear * - hs2005476; omega) (by clear * - hs2005476; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 p6 p0 g0 w2004860 l2005422 w2005475 l2005478; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j5 p1 p2 p3 p4 p5 p6 p0 g0 g2 g3 g5 w2004859 w2004860 l2005421 l2005422 w2005432 w2005433 l2005435 l2005436 w2005474 w2005475 l2005477 l2005478; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 p6 p0 g2 w2004860 l2005422 w2005475 l2005478; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 p6 p0 g3 w2004860 l2005422 w2005475 l2005478; omega
        have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 p6 p0 g5 w2004860 l2005422 w2005475 l2005478; omega
        have e6 : v 6 = 1 := by clear * - j6 g6 w2005474 w2005475 l2005477 l2005478; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 p6 p0 g7 w2004860 l2005422 w2005475 l2005478; omega
        have e8 : v 8 = 1 := by clear * - j0 j5 j8 j9 k9 p1 p5 p6 p8 p9 p0 g5 g8 w2004860 l2005422 w2005432 l2005435 w2005475 l2005478; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p1 p6 p0 g9 w2004860 l2005422 w2005475 l2005478; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
      ·
        have l2005479 := L0 (1) (s 6 + q) (by clear * - hs2005476; omega) (by clear * - hs2005476; omega)
        have l2005480 := L0 (1) (s 6 + q - 1) (by clear * - hs2005476; omega) (by clear * - hs2005476; omega)
        have A2005481 := loc2t (s 7 + q)
        have w2005482 := Wc (s 7) (s 7 + q) (by ring)
        have w2005483 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs2005484 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m6 hs2005434 hs2005468 hs2005476; omega
        clear A2005481
        have l2005485 := L0 (1) (s 7 + q) (by clear * - hs2005484; omega) (by clear * - hs2005484; omega)
        have l2005486 := L0 (1) (s 7 + q - 1) (by clear * - hs2005484; omega) (by clear * - hs2005484; omega)
        have A2005487 := loc2u (s 0 - q)
        have w2005488 := Wc (s 0 - q) (s 0) (by ring)
        have w2005489 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
        exfalso; (have hR := rU_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005487 (by clear * - m8 m9 hlast hs2005462; omega) (by clear * - hs2005476; omega); clear * - j0 j2 j3 j5 p2 p3 p4 p5 g0 g2 g3 g5 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005474 l2005479 w2005489 hR; omega)
    ·
      have l2005490 := L2 (1) (s 8 + q) (by clear * - hs2005468; omega) (by clear * - hs2005468; omega)
      have l2005491 := L2 (1) (s 8 + q - 1) (by clear * - hs2005468; omega) (by clear * - hs2005468; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p8 p9 p0 g0 g9 w2004860 l2005422 w2005460 l2005463 w2005466 w2005467 l2005490 l2005491; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j9 p1 p2 p8 p9 p0 g0 g2 g9 w2004859 w2004860 l2005421 l2005422 w2005439 l2005442 w2005460 l2005463 w2005466 w2005467 l2005490 l2005491; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w2004859 l2005421 w2005439 l2005442; omega
      have e3 : v 3 = -1 := by clear * - j3 p3 p4 p8 g3 w2005433 l2005436 w2005467 l2005491; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
      have e5 : v 5 = -1 := by clear * - j5 p5 g5 w2005432 l2005435 w2005460 l2005463; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 p8 g6 w2005439 l2005442 w2005460 l2005463 w2005467 l2005491; omega
      have e7 : v 7 = -1 := by clear * - j7 p7 p8 g7 w2005439 l2005442 w2005467 l2005491; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w2005466 w2005467 l2005490 l2005491; omega
      have e9 : v 9 = -1 := by clear * - j0 j3 j4 j9 k3 p1 p3 p4 p9 p0 g4 g9 w2004860 l2005422 w2005432 l2005435 w2005460 l2005463 w2005466 l2005490; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005492 := L4 (1) (s 8 + q) (by clear * - hs2005468; omega) (by clear * - m4 hs2005468; omega)
      have l2005493 := L3 (1) (s 8 + q - 1) (by clear * - m3 hs2005468; omega) (by clear * - hs2005468; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2005422 w2005432 l2005435 w2005460 l2005463 w2005466 l2005492; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j9 k3 p1 p2 p3 p4 p9 p0 g2 g3 g4 g9 w2004859 w2004860 l2005421 l2005422 w2005432 w2005433 l2005435 l2005436 w2005439 l2005442 w2005460 l2005463 w2005466 l2005492; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w2004859 l2005421 w2005439 l2005442; omega
      have e3 : v 3 = -1 := by clear * - j0 j9 k3 p1 p9 p0 g3 g9 w2004860 l2005422 w2005432 l2005435 w2005460 l2005463 w2005466 l2005492; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
      have e5 : v 5 = -1 := by clear * - j5 p5 g5 w2005432 l2005435 w2005460 l2005463; omega
      have e6 : v 6 = 1 := by clear * - j0 j3 j4 j6 j9 k3 p1 p3 p4 p6 p9 p0 g4 g6 g9 w2004860 l2005422 w2005432 l2005435 w2005439 l2005442 w2005460 l2005463 w2005466 l2005492; omega
      have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p9 p0 g7 g9 w2004860 l2005422 w2005432 l2005435 w2005460 l2005463 w2005466 l2005492; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w2005432 l2005435 w2005466 l2005492; omega
      have e9 : v 9 = -1 := by clear * - j0 j9 k9 p1 p9 p0 g9 w2004860 l2005422 w2005432 l2005435 w2005460 l2005463 w2005466 l2005492; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005494 := L4 (1) (s 8 + q) (by clear * - hs2005468; omega) (by clear * - hs2005468; omega)
      have l2005495 := L4 (1) (s 8 + q - 1) (by clear * - hs2005468; omega) (by clear * - hs2005468; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2005422 w2005432 l2005435 w2005460 l2005463 w2005466 l2005494; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j9 k3 p1 p2 p3 p4 p9 p0 g2 g3 g4 g9 w2004859 w2004860 l2005421 l2005422 w2005432 w2005433 l2005435 l2005436 w2005439 l2005442 w2005460 l2005463 w2005466 l2005494; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w2004859 l2005421 w2005439 l2005442; omega
      have e3 : v 3 = -1 := by clear * - j0 j9 k3 p1 p9 p0 g3 g9 w2004860 l2005422 w2005432 l2005435 w2005460 l2005463 w2005466 l2005494; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
      have e5 : v 5 = -1 := by clear * - j5 p5 g5 w2005432 l2005435 w2005460 l2005463; omega
      have e6 : v 6 = 1 := by clear * - j0 j3 j4 j6 j9 k3 p1 p3 p4 p6 p9 p0 g4 g6 g9 w2004860 l2005422 w2005432 l2005435 w2005439 l2005442 w2005460 l2005463 w2005466 l2005494; omega
      have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p9 p0 g7 g9 w2004860 l2005422 w2005432 l2005435 w2005460 l2005463 w2005466 l2005494; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w2005432 l2005435 w2005466 l2005494; omega
      have e9 : v 9 = -1 := by clear * - j0 j9 k9 p1 p9 p0 g9 w2004860 l2005422 w2005432 l2005435 w2005460 l2005463 w2005466 l2005494; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
  ·
    have l2005496 := L9 (0) (s 5 + q) (by clear * - hs2005462; omega) (by clear * - m9 hlast hs2005462; omega)
    have l2005497 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs2005462; omega) (by clear * - hs2005462; omega)
    have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2004860 l2005422 w2005460 l2005496; omega
    have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 p0 g2 g3 g4 g5 w2004859 w2004860 l2005421 l2005422 w2005432 w2005433 l2005435 l2005436 w2005439 l2005442 w2005460 l2005496; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2004860 l2005422 w2005460 l2005496; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2004860 l2005422 w2005460 l2005496; omega
    have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2004860 l2005422 w2005460 l2005496; omega
    have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 k3 k5 p1 p3 p4 p5 p6 p0 g4 g6 w2004860 l2005422 w2005439 l2005442 w2005460 l2005496; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w2004860 l2005422 w2005460 l2005496; omega
    have e8 : v 8 = 1 := by clear * - j8 p5 p8 g8 w2005432 l2005435 w2005461 l2005497; omega
    have e9 : v 9 = -1 := by clear * - j0 k9 p1 p0 g9 w2004860 l2005422 w2005460 l2005496; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
  ·
    have l2005498 := L9 (0) (s 5 + q) (by clear * - hs2005462; omega) (by clear * - hs2005462; omega)
    have l2005499 := L9 (0) (s 5 + q - 1) (by clear * - hs2005462; omega) (by clear * - hs2005462; omega)
    have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2004860 l2005422 w2005460 l2005498; omega
    have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k3 p1 p2 p3 p4 p5 p0 g2 g3 g4 g5 w2004859 w2004860 l2005421 l2005422 w2005432 w2005433 l2005435 l2005436 w2005439 l2005442 w2005460 w2005461 l2005498 l2005499; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2004860 l2005422 w2005460 l2005498; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2004860 l2005422 w2005460 l2005498; omega
    have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2004860 l2005422 w2005460 l2005498; omega
    have e6 : v 6 = 1 := by clear * - j0 j3 j4 j6 k3 p1 p3 p4 p5 p6 p0 g4 g6 w2004860 l2005422 w2005439 l2005442 w2005460 w2005461 l2005498 l2005499; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w2004860 l2005422 w2005460 l2005498; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j8 j9 k9 p1 p5 p8 p9 p0 g5 g8 w2004860 l2005422 w2005432 l2005435 w2005460 l2005498; omega
    have e9 : v 9 = -1 := by clear * - j0 k9 p1 p0 g9 w2004860 l2005422 w2005460 l2005498; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
  ·
    have l2005500 := L0 (1) (s 5 + q) (by clear * - hs2005462; omega) (by clear * - hq1 m5 hs2004861; omega)
    have l2005501 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs2005462; omega) (by clear * - hs2005462; omega)
    have A2005502 := loc2t (s 6 + q)
    have w2005503 := Wc (s 6) (s 6 + q) (by ring)
    have w2005504 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2005505 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hq1 m5 hs2004861 hs2005462; omega
    clear A2005502
    have l2005506 := L0 (1) (s 6 + q) (by clear * - hs2005505; omega) (by clear * - hs2005505; omega)
    have l2005507 := L0 (1) (s 6 + q - 1) (by clear * - hs2005505; omega) (by clear * - hs2005505; omega)
    have A2005508 := loc2t (s 8 + q)
    have w2005509 := Wc (s 8) (s 8 + q) (by ring)
    have w2005510 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2005511 : s 8 + q = (s 1 + 1 * K) := by have hR := rT_22_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005508 (by clear * - hs2005434 hs2005441 hs2005505; omega) (by clear * - hq1 m8 m9 hlast hs2005462; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j9 p9 p0 g0 g9 w2005509 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005510 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005510 hR; omega); (next => clear * - j0 j2 j9 p2 p9 p0 g0 g2 g9 w2004859 l2005421 w2005503 l2005506 w2005509 hR; omega); (next => clear * - j0 j2 j3 j8 p2 p3 p5 p8 p0 g0 g2 g3 g8 w2004859 l2005421 w2005432 l2005435 w2005461 l2005501 w2005503 l2005506 w2005509 hR; omega); (next => clear * - j0 j2 j3 j8 p2 p3 p5 p8 p0 g0 g2 g3 g8 w2004859 l2005421 w2005432 l2005435 w2005461 l2005501 w2005503 l2005506 w2005509 hR; omega); (next => clear * - j0 j2 j3 j9 p2 p3 p4 p9 p0 g0 g2 g3 g9 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005503 l2005506 w2005509 hR; omega); (next => clear * - j0 j2 j3 j9 p2 p3 p4 p9 p0 g0 g2 g3 g9 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005503 l2005506 w2005509 hR; omega)
    clear A2005508
    have l2005512 := L1 (1) (s 8 + q) (by clear * - hs2005511; omega) (by clear * - m1 hs2005511; omega)
    have l2005513 := L0 (1) (s 8 + q - 1) (by clear * - m5 hs2005434 hs2005441 hs2005462; omega) (by clear * - hs2005511; omega)
    have A2005514 := loc2t (s 7 + q)
    have w2005515 := Wc (s 7) (s 7 + q) (by ring)
    have w2005516 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2005517 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m5 m6 hs2005434 hs2005462 hs2005511; omega
    clear A2005514
    have l2005518 := L0 (1) (s 7 + q) (by clear * - hs2005517; omega) (by clear * - hs2005517; omega)
    have l2005519 := L0 (1) (s 7 + q - 1) (by clear * - hs2005517; omega) (by clear * - hs2005517; omega)
    have A2005520 := loc2u (s 0 - q)
    have w2005521 := Wc (s 0 - q) (s 0) (by ring)
    have w2005522 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2005523 : s 0 - q = (s 5 - 1 * K) := by clear * - hs2005462; omega
    clear A2005520
    have l2005524 := L5 (-1) (s 0 - q) (by clear * - hs2005462; omega) (by clear * - hs2005505; omega)
    have l2005525 := L4 (-1) (s 0 - q - 1) (by clear * - m8 m9 hlast hs2005434; omega) (by clear * - hs2005462; omega)
    have A2005526 := loc2u (s 1 - q)
    have w2005527 := Wc (s 1 - q) (s 1) (by ring)
    have w2005528 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2005529 : s 1 - q = (s 8 - 1 * K) := by clear * - hs2005511; omega
    clear A2005526
    have l2005530 := L8 (-1) (s 1 - q) (by clear * - hs2005511; omega) (by clear * - m8 hs2005511; omega)
    have l2005531 := L7 (-1) (s 1 - q - 1) (by clear * - hs2005517; omega) (by clear * - hs2005511; omega)
    have A2005532 := loc2u (s 4 - q)
    have w2005533 := Wc (s 4 - q) (s 4) (by ring)
    have w2005534 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2005535 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005532 (by clear * - m1 m2 m3 hs2005511; omega) (by clear * - m8 m9 hlast hs2004861 hs2005434 hs2005505; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005509 l2005512 w2005534 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005509 l2005512 w2005534 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004859 l2005421 w2005503 l2005506 w2005534 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004859 l2005421 w2005503 l2005506 w2005534 hR; omega); (next => clear * - hR; omega)
    clear A2005532
    have l2005536 := L0 (0) (s 4 - q) (by clear * - hs2005535; omega) (by clear * - hs2005535; omega)
    have l2005537 := L0 (0) (s 4 - q - 1) (by clear * - hs2005535; omega) (by clear * - hs2005535; omega)
    have A2005538 := loc2u (s 5 - q)
    have w2005539 := Wc (s 5 - q) (s 5) (by ring)
    have w2005540 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2005541 : ((s 0 + 0 * K) < s 5 - q ∧ s 5 - q < (s 1 + 0 * K)) := by clear * - m5 m8 m9 hlast hs2004861 hs2005434 hs2005462 hs2005535; omega
    clear A2005538
    have l2005542 := L0 (0) (s 5 - q) (by clear * - hs2005541; omega) (by clear * - hs2005541; omega)
    have l2005543 := L0 (0) (s 5 - q - 1) (by clear * - hs2005541; omega) (by clear * - hs2005541; omega)
    have A2005544 := loc2u (s 8 - q)
    have w2005545 := Wc (s 8 - q) (s 8) (by ring)
    have w2005546 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    exfalso; (have hR := rU_30_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005544 (by clear * - hs2005434; omega) (by clear * - m8 m9 hlast hs2005462; omega); clear * - j0 j2 j3 j9 p2 p3 p4 p9 p0 g0 g2 g3 g9 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005503 l2005506 w2005545 hR; omega)
  ·
    have l2005547 := L0 (1) (s 5 + q) (by clear * - hs2005462; omega) (by clear * - hs2005462; omega)
    have l2005548 := L0 (1) (s 5 + q - 1) (by clear * - hs2005462; omega) (by clear * - hs2005462; omega)
    have A2005549 := loc2t (s 6 + q)
    have w2005550 := Wc (s 6) (s 6 + q) (by ring)
    have w2005551 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2005552 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hq1 m5 hs2004861 hs2005462; omega
    clear A2005549
    have l2005553 := L0 (1) (s 6 + q) (by clear * - hs2005552; omega) (by clear * - hs2005552; omega)
    have l2005554 := L0 (1) (s 6 + q - 1) (by clear * - hs2005552; omega) (by clear * - hs2005552; omega)
    have A2005555 := loc2t (s 8 + q)
    have w2005556 := Wc (s 8) (s 8 + q) (by ring)
    have w2005557 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2005558 : s 8 + q = (s 1 + 1 * K) := by have hR := rT_22_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005555 (by clear * - m5 hs2005434 hs2005441 hs2005462; omega) (by clear * - hq1 m8 m9 hlast hs2005462; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j9 p9 p0 g0 g9 w2005556 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005557 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005557 hR; omega); (next => clear * - j0 j2 j9 p2 p9 p0 g0 g2 g9 w2004859 l2005421 w2005550 l2005553 w2005556 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2005432 l2005435 w2005556 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2005432 l2005435 w2005556 hR; omega); (next => clear * - j0 j2 j3 j9 p2 p3 p4 p9 p0 g0 g2 g3 g9 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005550 l2005553 w2005556 hR; omega); (next => clear * - j0 j2 j3 j9 p2 p3 p4 p9 p0 g0 g2 g3 g9 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005550 l2005553 w2005556 hR; omega)
    clear A2005555
    have l2005559 := L1 (1) (s 8 + q) (by clear * - hs2005558; omega) (by clear * - m1 hs2005558; omega)
    have l2005560 := L0 (1) (s 8 + q - 1) (by clear * - m5 hs2005434 hs2005441 hs2005462; omega) (by clear * - hs2005558; omega)
    have A2005561 := loc2t (s 7 + q)
    have w2005562 := Wc (s 7) (s 7 + q) (by ring)
    have w2005563 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2005564 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m5 m6 hs2005434 hs2005462 hs2005558; omega
    clear A2005561
    have l2005565 := L0 (1) (s 7 + q) (by clear * - hs2005564; omega) (by clear * - hs2005564; omega)
    have l2005566 := L0 (1) (s 7 + q - 1) (by clear * - hs2005564; omega) (by clear * - hs2005564; omega)
    have A2005567 := loc2u (s 0 - q)
    have w2005568 := Wc (s 0 - q) (s 0) (by ring)
    have w2005569 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2005570 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) := by clear * - m8 m9 hlast hs2005434 hs2005462; omega
    clear A2005567
    have l2005571 := L4 (-1) (s 0 - q) (by clear * - hs2005570; omega) (by clear * - hs2005462; omega)
    have l2005572 := L4 (-1) (s 0 - q - 1) (by clear * - hs2005570; omega) (by clear * - hs2005462; omega)
    have A2005573 := loc2u (s 1 - q)
    have w2005574 := Wc (s 1 - q) (s 1) (by ring)
    have w2005575 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2005576 : s 1 - q = (s 8 - 1 * K) := by clear * - hs2005558; omega
    clear A2005573
    have l2005577 := L8 (-1) (s 1 - q) (by clear * - hs2005558; omega) (by clear * - m8 hs2005558; omega)
    have l2005578 := L7 (-1) (s 1 - q - 1) (by clear * - hs2005564; omega) (by clear * - hs2005558; omega)
    have A2005579 := loc2u (s 4 - q)
    have w2005580 := Wc (s 4 - q) (s 4) (by ring)
    have w2005581 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2005582 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005579 (by clear * - m1 m2 m3 hs2005558; omega) (by clear * - hq2 hs2005434 hs2005558; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005556 l2005559 w2005581 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005556 l2005559 w2005581 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004859 l2005421 w2005550 l2005553 w2005581 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004859 l2005421 w2005550 l2005553 w2005581 hR; omega); (next => clear * - hR; omega)
    clear A2005579
    have l2005583 := L0 (0) (s 4 - q) (by clear * - hs2005582; omega) (by clear * - hs2005582; omega)
    have l2005584 := L0 (0) (s 4 - q - 1) (by clear * - hs2005582; omega) (by clear * - hs2005582; omega)
    have A2005585 := loc2u (s 5 - q)
    have w2005586 := Wc (s 5 - q) (s 5) (by ring)
    have w2005587 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2005588 : ((s 0 + 0 * K) < s 5 - q ∧ s 5 - q < (s 1 + 0 * K)) := by clear * - m5 m8 m9 hlast hs2004861 hs2005434 hs2005462 hs2005582; omega
    clear A2005585
    have l2005589 := L0 (0) (s 5 - q) (by clear * - hs2005588; omega) (by clear * - hs2005588; omega)
    have l2005590 := L0 (0) (s 5 - q - 1) (by clear * - hs2005588; omega) (by clear * - hs2005588; omega)
    have A2005591 := loc2u (s 8 - q)
    have w2005592 := Wc (s 8 - q) (s 8) (by ring)
    have w2005593 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    exfalso; (have hR := rU_30_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005591 (by clear * - hs2005434; omega) (by clear * - m8 m9 hlast hs2005462; omega); clear * - j0 j9 p5 p9 p0 g0 g9 w2005461 l2005548 w2005592 hR; omega)

theorem sub2005451 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 6 + 0 * K))
    (hs2005427 : s 6 - q = (s 1 + 0 * K))
    (hs2005434 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)))
    (hs2005441 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)))
    (hs2005448 : s 3 + q = (s 7 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2005421 := L6 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m6 hs2004861; omega)
  have l2005422 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005425 := Wc (s 6 - q) (s 6) (by ring)
  have w2005426 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l2005428 := L1 (0) (s 6 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2005429 := L0 (0) (s 6 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005432 := Wc (s 4) (s 4 + q) (by ring)
  have w2005433 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l2005435 := L7 (0) (s 4 + q) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have l2005436 := L7 (0) (s 4 + q - 1) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have w2005439 := Wc (s 2) (s 2 + q) (by ring)
  have w2005440 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l2005442 := L6 (0) (s 2 + q) (by clear * - hs2005441; omega) (by clear * - hs2005441; omega)
  have l2005443 := L6 (0) (s 2 + q - 1) (by clear * - hs2005441; omega) (by clear * - hs2005441; omega)
  have w2005446 := Wc (s 3) (s 3 + q) (by ring)
  have w2005447 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l2005449 := L7 (0) (s 3 + q) (by clear * - hs2005448; omega) (by clear * - m3 hs2005434; omega)
  have l2005450 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs2005441; omega) (by clear * - hs2005448; omega)
  have A2005452 := loc2u (s 7 - q)
  have w2005453 := Wc (s 7 - q) (s 7) (by ring)
  have w2005454 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have hs2005455 : s 7 - q = (s 3 + 0 * K) := by clear * - hs2005448; omega
  clear A2005452
  have l2005456 := L3 (0) (s 7 - q) (by clear * - hs2005448; omega) (by clear * - hs2005434; omega)
  have l2005457 := L2 (0) (s 7 - q - 1) (by clear * - hs2005441; omega) (by clear * - hs2005448; omega)
  exact sub2005458 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2005427 hs2005434 hs2005441 hs2005448 hs2005455

theorem sub2005444 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 6 + 0 * K))
    (hs2005427 : s 6 - q = (s 1 + 0 * K))
    (hs2005434 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)))
    (hs2005441 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2005421 := L6 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m6 hs2004861; omega)
  have l2005422 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005425 := Wc (s 6 - q) (s 6) (by ring)
  have w2005426 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l2005428 := L1 (0) (s 6 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2005429 := L0 (0) (s 6 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005432 := Wc (s 4) (s 4 + q) (by ring)
  have w2005433 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l2005435 := L7 (0) (s 4 + q) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have l2005436 := L7 (0) (s 4 + q - 1) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have w2005439 := Wc (s 2) (s 2 + q) (by ring)
  have w2005440 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l2005442 := L6 (0) (s 2 + q) (by clear * - hs2005441; omega) (by clear * - hs2005441; omega)
  have l2005443 := L6 (0) (s 2 + q - 1) (by clear * - hs2005441; omega) (by clear * - hs2005441; omega)
  have A2005445 := loc2t (s 3 + q)
  have w2005446 := Wc (s 3) (s 3 + q) (by ring)
  have w2005447 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs2005448 : s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005445 (by clear * - m2 hs2005441; omega) (by clear * - m3 hs2005434; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w2004859 l2005421 w2005446 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A2005445
  rcases hs2005448 with hs2005448 | hs2005448
  ·
    have l2005449 := L7 (0) (s 3 + q) (by clear * - hs2005448; omega) (by clear * - m3 hs2005434; omega)
    have l2005450 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs2005441; omega) (by clear * - hs2005448; omega)
    exact sub2005451 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2005427 hs2005434 hs2005441 hs2005448
  ·
    have l2005594 := L7 (0) (s 3 + q) (by clear * - hs2005448; omega) (by clear * - hs2005448; omega)
    have l2005595 := L7 (0) (s 3 + q - 1) (by clear * - hs2005448; omega) (by clear * - hs2005448; omega)
    have A2005596 := loc2u (s 7 - q)
    have w2005597 := Wc (s 7 - q) (s 7) (by ring)
    have w2005598 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    have hs2005599 : ((s 2 + 0 * K) < s 7 - q ∧ s 7 - q < (s 3 + 0 * K)) := by clear * - hs2005441 hs2005448; omega
    clear A2005596
    have l2005600 := L2 (0) (s 7 - q) (by clear * - hs2005441; omega) (by clear * - hs2005448; omega)
    have l2005601 := L2 (0) (s 7 - q - 1) (by clear * - hs2005441; omega) (by clear * - hs2005448; omega)
    have A2005602 := loc2t (s 6 + q)
    have w2005603 := Wc (s 6) (s 6 + q) (by ring)
    have w2005604 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2005605 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 8 + 0 * K) ∨ ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005602 (by clear * - m3 m4 m5 hs2005448; omega) (by clear * - hq1 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j8 p5 p6 p8 g5 g8 w2005432 l2005435 w2005604 hR; omega); (next => clear * - j5 j8 p5 p6 p8 g5 g8 w2005432 l2005435 w2005604 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j5 p2 p3 p4 p5 p6 p0 g0 g2 g3 g5 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005603 w2005604 hR; omega); (next => clear * - hR; omega)
    clear A2005602
    rcases hs2005605 with hs2005605 | hs2005605 | hs2005605 | hs2005605
    ·
      have l2005606 := L7 (0) (s 6 + q) (by clear * - hs2005605; omega) (by clear * - hs2005605; omega)
      have l2005607 := L7 (0) (s 6 + q - 1) (by clear * - hs2005605; omega) (by clear * - hs2005605; omega)
      have A2005608 := loc2t (s 5 + q)
      have w2005609 := Wc (s 5) (s 5 + q) (by ring)
      have w2005610 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs2005611 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - m3 m4 m5 hs2005448 hs2005605; omega
      clear A2005608
      have l2005612 := L7 (0) (s 5 + q) (by clear * - hs2005611; omega) (by clear * - hs2005611; omega)
      have l2005613 := L7 (0) (s 5 + q - 1) (by clear * - hs2005611; omega) (by clear * - hs2005611; omega)
      have A2005614 := loc2t (s 8 + q)
      have w2005615 := Wc (s 8) (s 8 + q) (by ring)
      have w2005616 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs2005617 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) ∨ s 8 + q = (s 4 + 1 * K) ∨ ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) := by have hR := rT_24_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005614 (by clear * - hA hs2004861 hs2005441 hs2005605; omega) (by clear * - m0 m8 m9 hlast hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005616 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005616 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2005432 l2005435 w2005615 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2005432 l2005435 w2005615 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2005432 l2005435 w2005615 hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2005432 l2005435 w2005615 hR; omega)
      clear A2005614
      rcases hs2005617 with hs2005617 | hs2005617 | hs2005617
      ·
        have l2005618 := L2 (1) (s 8 + q) (by clear * - hs2005617; omega) (by clear * - hs2005617; omega)
        have l2005619 := L2 (1) (s 8 + q - 1) (by clear * - hs2005617; omega) (by clear * - hs2005617; omega)
        have e0 : v 0 = -1 := by clear * - j0 j9 p1 p3 p6 p9 p0 g0 g9 w2004860 l2005422 w2005447 l2005595 w2005604 l2005607 w2005615 l2005618; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j9 p1 p2 p3 p6 p9 p0 g0 g2 g9 w2004859 w2004860 l2005421 l2005422 w2005439 l2005442 w2005447 l2005595 w2005604 l2005607 w2005615 l2005618; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w2004859 l2005421 w2005439 l2005442; omega
        have e3 : v 3 = -1 := by clear * - j3 p4 g3 w2005433 l2005436 w2005447 l2005595; omega
        have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
        have e5 : v 5 = -1 := by clear * - j5 p5 p6 g5 w2005432 l2005435 w2005604 l2005607; omega
        have e6 : v 6 = 1 := by clear * - j6 p3 g6 w2005439 l2005442 w2005447 l2005595 w2005604 l2005607; omega
        have e7 : v 7 = -1 := by clear * - j7 p3 p7 g7 w2005439 l2005442 w2005447 l2005595; omega
        have e8 : v 8 = 1 := by clear * - j8 p3 p8 g8 w2005447 l2005595 w2005615 l2005618; omega
        have e9 : v 9 = -1 := by clear * - j0 j3 j4 j9 k3 p1 p3 p4 p6 p9 p0 g4 g9 w2004860 l2005422 w2005432 l2005435 w2005604 l2005607 w2005615 l2005618; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
      ·
        have l2005620 := L4 (1) (s 8 + q) (by clear * - hs2005617; omega) (by clear * - m4 hs2005617; omega)
        have l2005621 := L3 (1) (s 8 + q - 1) (by clear * - m3 hs2005617; omega) (by clear * - hs2005617; omega)
        have e0 : v 0 = -1 := by clear * - j0 j9 p1 p6 p9 p0 g0 g9 w2004860 l2005422 w2005432 l2005435 w2005604 l2005607 w2005615 l2005620; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j9 p1 p2 p3 p4 p6 p9 p0 g0 g2 g3 g9 w2004859 w2004860 l2005421 l2005422 w2005432 w2005433 l2005435 l2005436 w2005439 l2005442 w2005447 l2005595 w2005604 l2005607 w2005615 l2005620; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w2004859 l2005421 w2005439 l2005442; omega
        have e3 : v 3 = -1 := by clear * - j3 p4 g3 w2005433 l2005436 w2005447 l2005595; omega
        have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
        have e5 : v 5 = -1 := by clear * - j5 p5 p6 g5 w2005432 l2005435 w2005604 l2005607; omega
        have e6 : v 6 = 1 := by clear * - j6 p3 g6 w2005439 l2005442 w2005447 l2005595 w2005604 l2005607; omega
        have e7 : v 7 = -1 := by clear * - j7 p3 p7 g7 w2005439 l2005442 w2005447 l2005595; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w2005432 l2005435 w2005615 l2005620; omega
        have e9 : v 9 = -1 := by clear * - j0 j9 k9 p1 p6 p9 p0 g9 w2004860 l2005422 w2005432 l2005435 w2005604 l2005607 w2005615 l2005620; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
      ·
        have l2005622 := L4 (1) (s 8 + q) (by clear * - hs2005617; omega) (by clear * - hs2005617; omega)
        have l2005623 := L4 (1) (s 8 + q - 1) (by clear * - hs2005617; omega) (by clear * - hs2005617; omega)
        have e0 : v 0 = -1 := by clear * - j0 j9 p1 p6 p9 p0 g0 g9 w2004860 l2005422 w2005432 l2005435 w2005604 l2005607 w2005615 l2005622; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j9 p1 p2 p3 p4 p6 p9 p0 g0 g2 g3 g9 w2004859 w2004860 l2005421 l2005422 w2005432 w2005433 l2005435 l2005436 w2005439 l2005442 w2005447 l2005595 w2005604 l2005607 w2005615 l2005622; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w2004859 l2005421 w2005439 l2005442; omega
        have e3 : v 3 = -1 := by clear * - j3 p4 g3 w2005433 l2005436 w2005447 l2005595; omega
        have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
        have e5 : v 5 = -1 := by clear * - j5 p5 p6 g5 w2005432 l2005435 w2005604 l2005607; omega
        have e6 : v 6 = 1 := by clear * - j6 p3 g6 w2005439 l2005442 w2005447 l2005595 w2005604 l2005607; omega
        have e7 : v 7 = -1 := by clear * - j7 p3 p7 g7 w2005439 l2005442 w2005447 l2005595; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w2005432 l2005435 w2005615 l2005622; omega
        have e9 : v 9 = -1 := by clear * - j0 j9 k9 p1 p6 p9 p0 g9 w2004860 l2005422 w2005432 l2005435 w2005604 l2005607 w2005615 l2005622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005624 := L8 (0) (s 6 + q) (by clear * - hs2005605; omega) (by clear * - m8 hs2005605; omega)
      have l2005625 := L7 (0) (s 6 + q - 1) (by clear * - m3 m4 m5 hs2005448; omega) (by clear * - hs2005605; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p3 p6 p9 p0 g0 g9 w2004860 l2005422 w2005439 l2005442 w2005447 l2005595 w2005603 w2005604 l2005624 l2005625; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j9 p1 p2 p3 p6 p9 p0 g0 g2 g9 w2004859 w2004860 l2005421 l2005422 w2005439 l2005442 w2005447 l2005595 w2005603 w2005604 l2005624 l2005625; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w2004859 l2005421 w2005439 l2005442; omega
      have e3 : v 3 = -1 := by clear * - j3 p4 g3 w2005433 l2005436 w2005447 l2005595; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
      have e5 : v 5 = -1 := by clear * - j5 p5 p6 g5 w2005432 l2005435 w2005604 l2005625; omega
      have e6 : v 6 = 1 := by clear * - j6 p3 g6 w2005439 l2005442 w2005447 l2005595 w2005604 l2005625; omega
      have e7 : v 7 = -1 := by clear * - j7 p3 p7 g7 w2005439 l2005442 w2005447 l2005595; omega
      have e8 : v 8 = 1 := by clear * - j8 p3 p8 g8 w2005439 l2005442 w2005447 l2005595 w2005603 l2005624; omega
      have e9 : v 9 = -1 := by clear * - j0 j3 j4 j9 k3 p1 p3 p4 p6 p9 p0 g4 g9 w2004860 l2005422 w2005432 l2005435 w2005439 l2005442 w2005603 w2005604 l2005624 l2005625; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005626 := L9 (0) (s 6 + q) (by clear * - hs2005605; omega) (by clear * - hs2005605; omega)
      have l2005627 := L9 (0) (s 6 + q - 1) (by clear * - hs2005605; omega) (by clear * - hs2005605; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p6 p0 g0 w2004860 l2005422 w2005604 l2005627; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j5 p1 p2 p3 p4 p5 p6 p0 g0 g2 g3 g5 w2004859 w2004860 l2005421 l2005422 w2005432 w2005433 l2005435 l2005436 w2005603 w2005604 l2005626 l2005627; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p6 p0 g2 w2004860 l2005422 w2005604 l2005627; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p6 p0 g3 w2004860 l2005422 w2005604 l2005627; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p6 p0 g5 w2004860 l2005422 w2005604 l2005627; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w2005603 w2005604 l2005626 l2005627; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p6 p0 g7 w2004860 l2005422 w2005604 l2005627; omega
      have e8 : v 8 = 1 := by clear * - j0 j5 j8 j9 k9 p1 p5 p6 p8 p9 p0 g5 g8 w2004860 l2005422 w2005432 l2005435 w2005604 l2005627; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p6 p0 g9 w2004860 l2005422 w2005604 l2005627; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005628 := L0 (1) (s 6 + q) (by clear * - hs2005605; omega) (by clear * - hs2005605; omega)
      have l2005629 := L0 (1) (s 6 + q - 1) (by clear * - hs2005605; omega) (by clear * - hs2005605; omega)
      have A2005630 := loc2t (s 8 + q)
      have w2005631 := Wc (s 8) (s 8 + q) (by ring)
      have w2005632 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs2005633 : s 8 + q = (s 1 + 1 * K) := by have hR := rT_22_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005630 (by clear * - hs2005434 hs2005441 hs2005605; omega) (by clear * - hq1 m8 m9 hlast hs2005605; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j9 p9 p0 g0 g9 w2005631 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005632 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005632 hR; omega); (next => clear * - j0 j2 j9 p2 p9 p0 g0 g2 g9 w2004859 l2005421 w2005603 l2005628 w2005631 hR; omega); (next => clear * - j3 j8 p8 g3 g8 w2005447 l2005595 w2005631 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2005432 l2005435 w2005631 hR; omega); (next => clear * - j0 j2 j3 j9 p2 p3 p4 p9 p0 g0 g2 g3 g9 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005603 l2005628 w2005631 hR; omega); (next => clear * - j0 j2 j3 j9 p2 p3 p4 p9 p0 g0 g2 g3 g9 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005603 l2005628 w2005631 hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2005432 l2005435 w2005631 hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2005432 l2005435 w2005631 hR; omega)
      clear A2005630
      have l2005634 := L1 (1) (s 8 + q) (by clear * - hs2005633; omega) (by clear * - m1 hs2005633; omega)
      have l2005635 := L0 (1) (s 8 + q - 1) (by clear * - hs2005434 hs2005441 hs2005605; omega) (by clear * - hs2005633; omega)
      have A2005636 := loc2t (s 7 + q)
      have w2005637 := Wc (s 7) (s 7 + q) (by ring)
      have w2005638 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs2005639 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - hs2005434 hs2005441 hs2005605 hs2005633; omega
      clear A2005636
      have l2005640 := L0 (1) (s 7 + q) (by clear * - hs2005639; omega) (by clear * - hs2005639; omega)
      have l2005641 := L0 (1) (s 7 + q - 1) (by clear * - hs2005639; omega) (by clear * - hs2005639; omega)
      have A2005642 := loc2u (s 1 - q)
      have w2005643 := Wc (s 1 - q) (s 1) (by ring)
      have w2005644 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs2005645 : s 1 - q = (s 8 - 1 * K) := by clear * - hs2005633; omega
      clear A2005642
      have l2005646 := L8 (-1) (s 1 - q) (by clear * - hs2005645; omega) (by clear * - m8 hs2005633; omega)
      have l2005647 := L7 (-1) (s 1 - q - 1) (by clear * - hs2005639; omega) (by clear * - hs2005645; omega)
      have A2005648 := loc2u (s 4 - q)
      have w2005649 := Wc (s 4 - q) (s 4) (by ring)
      have w2005650 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs2005651 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005648 (by clear * - m1 m3 hs2005441 hs2005448 hs2005633; omega) (by clear * - hA m1 hs2005434 hs2005441 hs2005633; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005631 l2005634 w2005650 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005631 l2005634 w2005650 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004859 l2005421 w2005603 l2005628 w2005650 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004859 l2005421 w2005603 l2005628 w2005650 hR; omega); (next => clear * - hR; omega)
      clear A2005648
      have l2005652 := L0 (0) (s 4 - q) (by clear * - hs2005651; omega) (by clear * - hs2005651; omega)
      have l2005653 := L0 (0) (s 4 - q - 1) (by clear * - hs2005651; omega) (by clear * - hs2005651; omega)
      have A2005654 := loc2u (s 5 - q)
      have w2005655 := Wc (s 5 - q) (s 5) (by ring)
      have w2005656 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs2005657 : ((s 0 + 0 * K) < s 5 - q ∧ s 5 - q < (s 1 + 0 * K)) := by clear * - m4 m5 hs2004861 hs2005651; omega
      clear A2005654
      have l2005658 := L0 (0) (s 5 - q) (by clear * - hs2005657; omega) (by clear * - hs2005657; omega)
      have l2005659 := L0 (0) (s 5 - q - 1) (by clear * - hs2005657; omega) (by clear * - hs2005657; omega)
      have A2005660 := loc2u (s 8 - q)
      have w2005661 := Wc (s 8 - q) (s 8) (by ring)
      have w2005662 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
      exfalso; (have hR := rU_30_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005660 (by clear * - hs2005434; omega) (by clear * - m8 m9 hlast hs2005605; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j9 p9 p0 g0 g9 w2005649 l2005652 w2005661 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2005631 l2005634 w2005649 l2005652 w2005661 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2005631 l2005634 w2005649 l2005652 w2005661 hR; omega))

theorem sub2005679 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 6 + 0 * K))
    (hs2005427 : s 6 - q = (s 1 + 0 * K))
    (hs2005434 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)))
    (hs2005441 : s 2 + q = (s 7 + 0 * K))
    (hs2005669 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)))
    (hs2005676 : s 7 - q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2005421 := L6 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m6 hs2004861; omega)
  have l2005422 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005425 := Wc (s 6 - q) (s 6) (by ring)
  have w2005426 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l2005428 := L1 (0) (s 6 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2005429 := L0 (0) (s 6 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005432 := Wc (s 4) (s 4 + q) (by ring)
  have w2005433 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l2005435 := L7 (0) (s 4 + q) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have l2005436 := L7 (0) (s 4 + q - 1) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have w2005439 := Wc (s 2) (s 2 + q) (by ring)
  have w2005440 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l2005663 := L7 (0) (s 2 + q) (by clear * - hs2005441; omega) (by clear * - m2 m3 hs2005434; omega)
  have l2005664 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs2004861; omega) (by clear * - hs2005441; omega)
  have w2005667 := Wc (s 3) (s 3 + q) (by ring)
  have w2005668 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l2005670 := L7 (0) (s 3 + q) (by clear * - hs2005669; omega) (by clear * - hs2005669; omega)
  have l2005671 := L7 (0) (s 3 + q - 1) (by clear * - hs2005669; omega) (by clear * - hs2005669; omega)
  have w2005674 := Wc (s 7 - q) (s 7) (by ring)
  have w2005675 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l2005677 := L2 (0) (s 7 - q) (by clear * - hs2005441; omega) (by clear * - hs2005669; omega)
  have l2005678 := L1 (0) (s 7 - q - 1) (by clear * - m6 hs2004861; omega) (by clear * - hs2005441; omega)
  have A2005680 := loc2t (s 5 + q)
  have w2005681 := Wc (s 5) (s 5 + q) (by ring)
  have w2005682 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs2005683 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) ∨ s 5 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005680 (by clear * - m3 m4 hs2005669; omega) (by clear * - hq1 m5 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2005432 l2005435 w2005681 hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2005432 l2005435 w2005681 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A2005680
  rcases hs2005683 with hs2005683 | hs2005683 | hs2005683 | hs2005683 | hs2005683
  ·
    have l2005684 := L7 (0) (s 5 + q) (by clear * - hs2005683; omega) (by clear * - hs2005683; omega)
    have l2005685 := L7 (0) (s 5 + q - 1) (by clear * - hs2005683; omega) (by clear * - hs2005683; omega)
    have A2005686 := loc2t (s 8 + q)
    have w2005687 := Wc (s 8) (s 8 + q) (by ring)
    have w2005688 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2005689 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) ∨ s 8 + q = (s 4 + 1 * K) ∨ ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) := by have hR := rT_18_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005686 (by clear * - hq1 hq2; omega) (by clear * - m0 m8 m9 hlast hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2005688 hR; omega); (next => clear * - j8 g8 w2005688 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p0 g0 g8 w2005687 w2005688 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2005687 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005688 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005688 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2005432 l2005435 w2005687 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2005432 l2005435 w2005687 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2005432 l2005435 w2005687 hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w2005432 l2005435 w2005687 hR; omega)
    clear A2005686
    rcases hs2005689 with hs2005689 | hs2005689 | hs2005689 | hs2005689 | hs2005689
    ·
      have l2005690 := L9 (0) (s 8 + q) (by clear * - hs2005689; omega) (by clear * - hs2005689; omega)
      have l2005691 := L9 (0) (s 8 + q - 1) (by clear * - hs2005689; omega) (by clear * - hs2005689; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p8 p0 g0 w2004860 l2005422 w2005681 l2005684 w2005688 l2005691; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p8 p0 g2 g3 w2004860 l2005422 w2005433 l2005436 w2005439 l2005663 w2005681 l2005684 w2005688 l2005691; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p8 p0 g2 w2004860 l2005422 w2005681 l2005684 w2005688 l2005691; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p8 p0 g3 w2004860 l2005422 w2005681 l2005684 w2005688 l2005691; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p8 p0 g5 w2004860 l2005422 w2005681 l2005684 w2005688 l2005691; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 k7 p1 p6 p7 p8 p0 g6 w2004860 l2005422 w2005681 l2005684 w2005688 l2005691; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p8 p0 g7 w2004860 l2005422 w2005681 l2005684 w2005688 l2005691; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w2005687 w2005688 l2005690 l2005691; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p8 p0 g9 w2004860 l2005422 w2005681 l2005684 w2005688 l2005691; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005692 := L1 (1) (s 8 + q) (by clear * - hs2005689; omega) (by clear * - m1 hs2005689; omega)
      have l2005693 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs2005689; omega) (by clear * - hs2005689; omega)
      have A2005694 := loc2t (s 6 + q)
      have w2005695 := Wc (s 6) (s 6 + q) (by ring)
      have w2005696 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs2005697 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005694 (by clear * - hA m1 m2 m3 m4 hs2004861 hs2005683 hs2005689; omega) (by clear * - m6 hs2005683 hs2005689; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 j5 p2 p3 p4 p5 p6 g2 g3 g5 w2005432 w2005433 l2005435 l2005436 w2005687 l2005692 w2005696 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 p6 g2 g3 g5 w2005432 w2005433 l2005435 l2005436 w2005687 l2005692 w2005696 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j5 p2 p3 p4 p5 p6 p0 g0 g2 g3 g5 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005695 w2005696 hR; omega); (next => clear * - hR; omega)
      clear A2005694
      rcases hs2005697 with hs2005697 | hs2005697
      ·
        have l2005698 := L9 (0) (s 6 + q) (by clear * - hs2005697; omega) (by clear * - hs2005697; omega)
        have l2005699 := L9 (0) (s 6 + q - 1) (by clear * - hs2005697; omega) (by clear * - hs2005697; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 p6 p0 g0 w2004860 l2005422 w2005696 l2005699; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j5 p1 p2 p3 p4 p5 p6 p0 g0 g2 g3 g5 w2004859 w2004860 l2005421 l2005422 w2005432 w2005433 l2005435 l2005436 w2005695 w2005696 l2005698 l2005699; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 p6 p0 g2 w2004860 l2005422 w2005696 l2005699; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 p6 p0 g3 w2004860 l2005422 w2005696 l2005699; omega
        have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 p6 p0 g5 w2004860 l2005422 w2005696 l2005699; omega
        have e6 : v 6 = 1 := by clear * - j6 g6 w2005695 w2005696 l2005698 l2005699; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 p6 p0 g7 w2004860 l2005422 w2005696 l2005699; omega
        have e8 : v 8 = 1 := by clear * - j0 j5 j8 j9 k9 p1 p5 p6 p8 p9 p0 g5 g8 w2004860 l2005422 w2005432 l2005435 w2005696 l2005699; omega
        have e9 : v 9 = -1 := by clear * - j0 k9 p1 p6 p0 g9 w2004860 l2005422 w2005696 l2005699; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
      ·
        have l2005700 := L0 (1) (s 6 + q) (by clear * - hs2005697; omega) (by clear * - hs2005697; omega)
        have l2005701 := L0 (1) (s 6 + q - 1) (by clear * - hs2005697; omega) (by clear * - hs2005697; omega)
        have A2005702 := loc2t (s 7 + q)
        have w2005703 := Wc (s 7) (s 7 + q) (by ring)
        have w2005704 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs2005705 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m6 hs2005683 hs2005689 hs2005697; omega
        clear A2005702
        have l2005706 := L0 (1) (s 7 + q) (by clear * - hs2005705; omega) (by clear * - hs2005705; omega)
        have l2005707 := L0 (1) (s 7 + q - 1) (by clear * - hs2005705; omega) (by clear * - hs2005705; omega)
        have A2005708 := loc2u (s 0 - q)
        have w2005709 := Wc (s 0 - q) (s 0) (by ring)
        have w2005710 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
        exfalso; (have hR := rU_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005708 (by clear * - m8 m9 hlast hs2005683; omega) (by clear * - hs2005697; omega); clear * - j0 j2 j3 j5 p2 p3 p4 p5 g0 g2 g3 g5 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005695 l2005700 w2005710 hR; omega)
    ·
      have l2005711 := L2 (1) (s 8 + q) (by clear * - hs2005689; omega) (by clear * - hs2005689; omega)
      have l2005712 := L2 (1) (s 8 + q - 1) (by clear * - hs2005689; omega) (by clear * - hs2005689; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2005422 w2005439 l2005663 w2005681 l2005684 w2005687 l2005711; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j9 k2 p1 p2 p9 p0 g2 g9 w2004860 l2005422 w2005439 l2005663 w2005681 l2005684 w2005687 l2005711; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 j7 j9 k7 p1 p2 p7 p9 p0 g2 g9 w2004859 w2004860 l2005421 l2005422 w2005681 l2005684 w2005687 l2005711; omega
      have e3 : v 3 = -1 := by clear * - j3 p3 p4 g3 w2005433 l2005436 w2005439 l2005663; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
      have e5 : v 5 = -1 := by clear * - j5 p5 g5 w2005432 l2005435 w2005681 l2005684; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j9 k7 p1 p6 p7 p9 p0 g6 g9 w2004860 l2005422 w2005439 l2005663 w2005681 l2005684 w2005687 l2005711; omega
      have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p9 p0 g7 g9 w2004860 l2005422 w2005439 l2005663 w2005681 l2005684 w2005687 l2005711; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w2005439 l2005663 w2005687 l2005711; omega
      have e9 : v 9 = -1 := by clear * - j0 j3 j4 j9 k3 p1 p3 p4 p9 p0 g4 g9 w2004860 l2005422 w2005432 l2005435 w2005681 l2005684 w2005687 l2005711; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005713 := L4 (1) (s 8 + q) (by clear * - hs2005689; omega) (by clear * - m4 hs2005689; omega)
      have l2005714 := L3 (1) (s 8 + q - 1) (by clear * - m3 hs2005689; omega) (by clear * - hs2005689; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2005422 w2005432 l2005435 w2005681 l2005684 w2005687 l2005713; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p9 p0 g2 g3 g9 w2004860 l2005422 w2005432 w2005433 l2005435 l2005436 w2005439 l2005663 w2005681 l2005684 w2005687 l2005713; omega
      have e2 : v 2 = -1 := by clear * - j0 j9 k2 p1 p9 p0 g2 g9 w2004860 l2005422 w2005432 l2005435 w2005681 l2005684 w2005687 l2005713; omega
      have e3 : v 3 = -1 := by clear * - j3 p3 p4 g3 w2005433 l2005436 w2005439 l2005663; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
      have e5 : v 5 = -1 := by clear * - j5 p5 g5 w2005432 l2005435 w2005681 l2005684; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j9 k7 p1 p6 p7 p9 p0 g6 g9 w2004860 l2005422 w2005432 l2005435 w2005681 l2005684 w2005687 l2005713; omega
      have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p9 p0 g7 g9 w2004860 l2005422 w2005432 l2005435 w2005681 l2005684 w2005687 l2005713; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w2005432 l2005435 w2005687 l2005713; omega
      have e9 : v 9 = -1 := by clear * - j0 j9 k9 p1 p9 p0 g9 w2004860 l2005422 w2005432 l2005435 w2005681 l2005684 w2005687 l2005713; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005715 := L4 (1) (s 8 + q) (by clear * - hs2005689; omega) (by clear * - hs2005689; omega)
      have l2005716 := L4 (1) (s 8 + q - 1) (by clear * - hs2005689; omega) (by clear * - hs2005689; omega)
      have e0 : v 0 = -1 := by clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2005422 w2005432 l2005435 w2005681 l2005684 w2005687 l2005715; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p9 p0 g2 g3 g9 w2004860 l2005422 w2005432 w2005433 l2005435 l2005436 w2005439 l2005663 w2005681 l2005684 w2005687 l2005715; omega
      have e2 : v 2 = -1 := by clear * - j0 j9 k2 p1 p9 p0 g2 g9 w2004860 l2005422 w2005432 l2005435 w2005681 l2005684 w2005687 l2005715; omega
      have e3 : v 3 = -1 := by clear * - j3 p3 p4 g3 w2005433 l2005436 w2005439 l2005663; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
      have e5 : v 5 = -1 := by clear * - j5 p5 g5 w2005432 l2005435 w2005681 l2005684; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j9 k7 p1 p6 p7 p9 p0 g6 g9 w2004860 l2005422 w2005432 l2005435 w2005681 l2005684 w2005687 l2005715; omega
      have e7 : v 7 = -1 := by clear * - j0 j9 k7 p1 p9 p0 g7 g9 w2004860 l2005422 w2005432 l2005435 w2005681 l2005684 w2005687 l2005715; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w2005432 l2005435 w2005687 l2005715; omega
      have e9 : v 9 = -1 := by clear * - j0 j9 k9 p1 p9 p0 g9 w2004860 l2005422 w2005432 l2005435 w2005681 l2005684 w2005687 l2005715; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
  ·
    have l2005717 := L9 (0) (s 5 + q) (by clear * - hs2005683; omega) (by clear * - m9 hlast hs2005683; omega)
    have l2005718 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs2005683; omega) (by clear * - hs2005683; omega)
    have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2004860 l2005422 w2005681 l2005717; omega
    have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j7 k5 k7 p1 p2 p3 p4 p5 p7 p0 g2 g3 g4 g5 w2004859 w2004860 l2005421 l2005422 w2005432 w2005433 l2005435 l2005436 w2005681 l2005717; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2004860 l2005422 w2005681 l2005717; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2004860 l2005422 w2005681 l2005717; omega
    have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2004860 l2005422 w2005681 l2005717; omega
    have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 j7 k5 k7 p1 p5 p6 p7 p0 g4 g6 w2004860 l2005422 w2005433 l2005436 w2005681 l2005717; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w2004860 l2005422 w2005681 l2005717; omega
    have e8 : v 8 = 1 := by clear * - j8 p5 p8 g8 w2005432 l2005435 w2005682 l2005718; omega
    have e9 : v 9 = -1 := by clear * - j0 k9 p1 p0 g9 w2004860 l2005422 w2005681 l2005717; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
  ·
    have l2005719 := L9 (0) (s 5 + q) (by clear * - hs2005683; omega) (by clear * - hs2005683; omega)
    have l2005720 := L9 (0) (s 5 + q - 1) (by clear * - hs2005683; omega) (by clear * - hs2005683; omega)
    have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2004860 l2005422 w2005681 l2005719; omega
    have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j5 j7 j8 j9 k7 k9 p1 p2 p3 p4 p5 p7 p8 p9 p0 g2 g3 g5 g8 w2004859 w2004860 l2005421 l2005422 w2005432 w2005433 l2005435 l2005436 w2005681 l2005719; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2004860 l2005422 w2005681 l2005719; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2004860 l2005422 w2005681 l2005719; omega
    have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005435 l2005436; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2004860 l2005422 w2005681 l2005719; omega
    have e6 : v 6 = 1 := by clear * - j0 j4 j6 j7 k7 p1 p5 p6 p7 p0 g4 g6 w2004860 l2005422 w2005433 l2005436 w2005681 w2005682 l2005719 l2005720; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w2004860 l2005422 w2005681 l2005719; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j8 j9 k9 p1 p5 p8 p9 p0 g5 g8 w2004860 l2005422 w2005432 l2005435 w2005681 l2005719; omega
    have e9 : v 9 = -1 := by clear * - j0 k9 p1 p0 g9 w2004860 l2005422 w2005681 l2005719; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
  ·
    have l2005721 := L0 (1) (s 5 + q) (by clear * - hs2005683; omega) (by clear * - m0 hs2005683; omega)
    have l2005722 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs2005683; omega) (by clear * - hs2005683; omega)
    have A2005723 := loc2t (s 6 + q)
    have w2005724 := Wc (s 6) (s 6 + q) (by ring)
    have w2005725 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2005726 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hq1 m5 hs2004861 hs2005683; omega
    clear A2005723
    have l2005727 := L0 (1) (s 6 + q) (by clear * - hs2005726; omega) (by clear * - hs2005726; omega)
    have l2005728 := L0 (1) (s 6 + q - 1) (by clear * - hs2005726; omega) (by clear * - hs2005726; omega)
    have A2005729 := loc2t (s 7 + q)
    have w2005730 := Wc (s 7) (s 7 + q) (by ring)
    have w2005731 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2005732 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005729 (by clear * - m6 hs2005726; omega) (by clear * - hq1 hs2005441; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005433 l2005436 w2005730 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005433 l2005436 w2005730 hR; omega)
    clear A2005729
    have l2005733 := L0 (1) (s 7 + q) (by clear * - hs2005732; omega) (by clear * - hs2005732; omega)
    have l2005734 := L0 (1) (s 7 + q - 1) (by clear * - hs2005732; omega) (by clear * - hs2005732; omega)
    have A2005735 := loc2t (s 8 + q)
    have w2005736 := Wc (s 8) (s 8 + q) (by ring)
    have w2005737 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2005738 : s 8 + q = (s 1 + 1 * K) := by have hR := rT_22_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005735 (by clear * - m6 hs2005434 hs2005726; omega) (by clear * - hq1 m8 m9 hlast hs2005683; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j9 p9 p0 g0 g9 w2005736 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005737 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005737 hR; omega); (next => clear * - j0 j2 j9 p2 p9 p0 g0 g2 g9 w2004859 l2005421 w2005724 l2005727 w2005736 hR; omega); (next => clear * - j0 j2 j3 j8 p2 p3 p5 p8 p0 g0 g2 g3 g8 w2004859 l2005421 w2005432 l2005435 w2005682 l2005722 w2005724 l2005727 w2005736 hR; omega); (next => clear * - j0 j2 j3 j8 p2 p3 p5 p8 p0 g0 g2 g3 g8 w2004859 l2005421 w2005432 l2005435 w2005682 l2005722 w2005724 l2005727 w2005736 hR; omega); (next => clear * - j0 j2 j3 j9 p2 p3 p4 p9 p0 g0 g2 g3 g9 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005724 l2005727 w2005736 hR; omega); (next => clear * - j0 j2 j3 j9 p2 p3 p4 p9 p0 g0 g2 g3 g9 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005724 l2005727 w2005736 hR; omega)
    clear A2005735
    have l2005739 := L1 (1) (s 8 + q) (by clear * - hs2005738; omega) (by clear * - m1 hs2005738; omega)
    have l2005740 := L0 (1) (s 8 + q - 1) (by clear * - m5 m6 hs2005434 hs2005683; omega) (by clear * - hs2005738; omega)
    have A2005741 := loc2u (s 0 - q)
    have w2005742 := Wc (s 0 - q) (s 0) (by ring)
    have w2005743 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2005744 : s 0 - q = (s 5 - 1 * K) := by clear * - hs2005683; omega
    clear A2005741
    have l2005745 := L5 (-1) (s 0 - q) (by clear * - hs2005683; omega) (by clear * - hs2005726; omega)
    have l2005746 := L4 (-1) (s 0 - q - 1) (by clear * - m8 m9 hlast hs2005434; omega) (by clear * - hs2005744; omega)
    have A2005747 := loc2u (s 1 - q)
    have w2005748 := Wc (s 1 - q) (s 1) (by ring)
    have w2005749 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2005750 : s 1 - q = (s 8 - 1 * K) := by clear * - hs2005738; omega
    clear A2005747
    have l2005751 := L8 (-1) (s 1 - q) (by clear * - hs2005738; omega) (by clear * - m8 hs2005738; omega)
    have l2005752 := L7 (-1) (s 1 - q - 1) (by clear * - hs2005732; omega) (by clear * - hs2005738; omega)
    have A2005753 := loc2u (s 4 - q)
    have w2005754 := Wc (s 4 - q) (s 4) (by ring)
    have w2005755 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2005756 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005753 (by clear * - m1 m2 m3 hs2005738; omega) (by clear * - hq2 hs2005434 hs2005738; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005736 l2005739 w2005755 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005736 l2005739 w2005755 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004859 l2005421 w2005724 l2005727 w2005755 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004859 l2005421 w2005724 l2005727 w2005755 hR; omega); (next => clear * - hR; omega)
    clear A2005753
    have l2005757 := L0 (0) (s 4 - q) (by clear * - hs2005756; omega) (by clear * - hs2005756; omega)
    have l2005758 := L0 (0) (s 4 - q - 1) (by clear * - hs2005756; omega) (by clear * - hs2005756; omega)
    have A2005759 := loc2u (s 5 - q)
    have w2005760 := Wc (s 5 - q) (s 5) (by ring)
    have w2005761 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2005762 : ((s 0 + 0 * K) < s 5 - q ∧ s 5 - q < (s 1 + 0 * K)) := by clear * - m1 m2 m3 m5 hs2004861 hs2005434 hs2005683 hs2005738; omega
    clear A2005759
    have l2005763 := L0 (0) (s 5 - q) (by clear * - hs2005762; omega) (by clear * - hs2005762; omega)
    have l2005764 := L0 (0) (s 5 - q - 1) (by clear * - hs2005762; omega) (by clear * - hs2005762; omega)
    have A2005765 := loc2u (s 8 - q)
    have w2005766 := Wc (s 8 - q) (s 8) (by ring)
    have w2005767 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    exfalso; (have hR := rU_30_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005765 (by clear * - hs2005434; omega) (by clear * - m8 m9 hlast hs2005683; omega); clear * - j0 j2 j3 j9 p2 p3 p4 p9 p0 g0 g2 g3 g9 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005724 l2005727 w2005766 hR; omega)
  ·
    have l2005768 := L0 (1) (s 5 + q) (by clear * - hs2005683; omega) (by clear * - hs2005683; omega)
    have l2005769 := L0 (1) (s 5 + q - 1) (by clear * - hs2005683; omega) (by clear * - hs2005683; omega)
    have A2005770 := loc2t (s 6 + q)
    have w2005771 := Wc (s 6) (s 6 + q) (by ring)
    have w2005772 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2005773 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hq1 m5 hs2004861 hs2005683; omega
    clear A2005770
    have l2005774 := L0 (1) (s 6 + q) (by clear * - hs2005773; omega) (by clear * - hs2005773; omega)
    have l2005775 := L0 (1) (s 6 + q - 1) (by clear * - hs2005773; omega) (by clear * - hs2005773; omega)
    have A2005776 := loc2t (s 7 + q)
    have w2005777 := Wc (s 7) (s 7 + q) (by ring)
    have w2005778 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2005779 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005776 (by clear * - m5 m6 hs2005683; omega) (by clear * - hq1 hs2005441; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005433 l2005436 w2005777 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005433 l2005436 w2005777 hR; omega)
    clear A2005776
    have l2005780 := L0 (1) (s 7 + q) (by clear * - hs2005779; omega) (by clear * - hs2005779; omega)
    have l2005781 := L0 (1) (s 7 + q - 1) (by clear * - hs2005779; omega) (by clear * - hs2005779; omega)
    have A2005782 := loc2t (s 8 + q)
    have w2005783 := Wc (s 8) (s 8 + q) (by ring)
    have w2005784 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2005785 : s 8 + q = (s 1 + 1 * K) := by have hR := rT_22_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005782 (by clear * - m5 m6 hs2005434 hs2005683; omega) (by clear * - hq1 m8 m9 hlast hs2005683; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j9 p9 p0 g0 g9 w2005783 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005784 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p8 g2 g3 w2005433 l2005436 w2005784 hR; omega); (next => clear * - j0 j2 j9 p2 p9 p0 g0 g2 g9 w2004859 l2005421 w2005771 l2005774 w2005783 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2005432 l2005435 w2005783 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2005432 l2005435 w2005783 hR; omega); (next => clear * - j0 j2 j3 j9 p2 p3 p4 p9 p0 g0 g2 g3 g9 w2004859 l2005421 w2005432 w2005433 l2005435 l2005436 w2005771 l2005774 w2005783 hR; omega); (next => clear * - j0 j9 p5 p9 p0 g0 g9 w2005682 l2005769 w2005783 hR; omega)
    clear A2005782
    have l2005786 := L1 (1) (s 8 + q) (by clear * - hs2005785; omega) (by clear * - m1 hs2005785; omega)
    have l2005787 := L0 (1) (s 8 + q - 1) (by clear * - m5 m6 hs2005434 hs2005683; omega) (by clear * - hs2005785; omega)
    have A2005788 := loc2u (s 0 - q)
    have w2005789 := Wc (s 0 - q) (s 0) (by ring)
    have w2005790 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2005791 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) := by clear * - m8 m9 hlast hs2005434 hs2005683; omega
    clear A2005788
    have l2005792 := L4 (-1) (s 0 - q) (by clear * - hs2005791; omega) (by clear * - hs2005683; omega)
    have l2005793 := L4 (-1) (s 0 - q - 1) (by clear * - hs2005791; omega) (by clear * - hs2005683; omega)
    have A2005794 := loc2u (s 1 - q)
    have w2005795 := Wc (s 1 - q) (s 1) (by ring)
    have w2005796 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2005797 : s 1 - q = (s 8 - 1 * K) := by clear * - hs2005785; omega
    clear A2005794
    have l2005798 := L8 (-1) (s 1 - q) (by clear * - hs2005797; omega) (by clear * - m8 hs2005785; omega)
    have l2005799 := L7 (-1) (s 1 - q - 1) (by clear * - hs2005779; omega) (by clear * - hs2005785; omega)
    have A2005800 := loc2u (s 4 - q)
    have w2005801 := Wc (s 4 - q) (s 4) (by ring)
    have w2005802 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2005803 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005800 (by clear * - m1 m2 m3 hs2005785; omega) (by clear * - m5 m8 m9 hlast hs2004861 hs2005434 hs2005683; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005783 l2005786 w2005802 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005783 l2005786 w2005802 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004859 l2005421 w2005771 l2005774 w2005802 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004859 l2005421 w2005771 l2005774 w2005802 hR; omega); (next => clear * - hR; omega)
    clear A2005800
    have l2005804 := L0 (0) (s 4 - q) (by clear * - hs2005803; omega) (by clear * - hs2005803; omega)
    have l2005805 := L0 (0) (s 4 - q - 1) (by clear * - hs2005803; omega) (by clear * - hs2005803; omega)
    have A2005806 := loc2u (s 5 - q)
    have w2005807 := Wc (s 5 - q) (s 5) (by ring)
    have w2005808 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2005809 : ((s 0 + 0 * K) < s 5 - q ∧ s 5 - q < (s 1 + 0 * K)) := by clear * - m5 m8 m9 hlast hs2004861 hs2005434 hs2005683 hs2005803; omega
    clear A2005806
    have l2005810 := L0 (0) (s 5 - q) (by clear * - hs2005809; omega) (by clear * - hs2005809; omega)
    have l2005811 := L0 (0) (s 5 - q - 1) (by clear * - hs2005809; omega) (by clear * - hs2005809; omega)
    have A2005812 := loc2u (s 8 - q)
    have w2005813 := Wc (s 8 - q) (s 8) (by ring)
    have w2005814 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    exfalso; (have hR := rU_30_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005812 (by clear * - hs2005434; omega) (by clear * - m8 m9 hlast hs2005683; omega); clear * - j0 j9 p5 p9 p0 g0 g9 w2005682 l2005769 w2005813 hR; omega)

theorem sub2005672 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 6 + 0 * K))
    (hs2005427 : s 6 - q = (s 1 + 0 * K))
    (hs2005434 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)))
    (hs2005441 : s 2 + q = (s 7 + 0 * K))
    (hs2005669 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2005421 := L6 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m6 hs2004861; omega)
  have l2005422 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005425 := Wc (s 6 - q) (s 6) (by ring)
  have w2005426 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l2005428 := L1 (0) (s 6 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2005429 := L0 (0) (s 6 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005432 := Wc (s 4) (s 4 + q) (by ring)
  have w2005433 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l2005435 := L7 (0) (s 4 + q) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have l2005436 := L7 (0) (s 4 + q - 1) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have w2005439 := Wc (s 2) (s 2 + q) (by ring)
  have w2005440 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l2005663 := L7 (0) (s 2 + q) (by clear * - hs2005441; omega) (by clear * - m2 m3 hs2005434; omega)
  have l2005664 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs2004861; omega) (by clear * - hs2005441; omega)
  have w2005667 := Wc (s 3) (s 3 + q) (by ring)
  have w2005668 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l2005670 := L7 (0) (s 3 + q) (by clear * - hs2005669; omega) (by clear * - hs2005669; omega)
  have l2005671 := L7 (0) (s 3 + q - 1) (by clear * - hs2005669; omega) (by clear * - hs2005669; omega)
  have A2005673 := loc2u (s 7 - q)
  have w2005674 := Wc (s 7 - q) (s 7) (by ring)
  have w2005675 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have hs2005676 : s 7 - q = (s 2 + 0 * K) := by clear * - hs2005441; omega
  clear A2005673
  have l2005677 := L2 (0) (s 7 - q) (by clear * - hs2005441; omega) (by clear * - hs2005669; omega)
  have l2005678 := L1 (0) (s 7 - q - 1) (by clear * - m6 hs2004861; omega) (by clear * - hs2005441; omega)
  exact sub2005679 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2005427 hs2005434 hs2005441 hs2005669 hs2005676

theorem sub2005665 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 6 + 0 * K))
    (hs2005427 : s 6 - q = (s 1 + 0 * K))
    (hs2005434 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)))
    (hs2005441 : s 2 + q = (s 7 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2005421 := L6 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m6 hs2004861; omega)
  have l2005422 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005425 := Wc (s 6 - q) (s 6) (by ring)
  have w2005426 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l2005428 := L1 (0) (s 6 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2005429 := L0 (0) (s 6 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005432 := Wc (s 4) (s 4 + q) (by ring)
  have w2005433 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l2005435 := L7 (0) (s 4 + q) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have l2005436 := L7 (0) (s 4 + q - 1) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have w2005439 := Wc (s 2) (s 2 + q) (by ring)
  have w2005440 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l2005663 := L7 (0) (s 2 + q) (by clear * - hs2005441; omega) (by clear * - m2 m3 hs2005434; omega)
  have l2005664 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs2004861; omega) (by clear * - hs2005441; omega)
  have A2005666 := loc2t (s 3 + q)
  have w2005667 := Wc (s 3) (s 3 + q) (by ring)
  have w2005668 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs2005669 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m2 m3 hs2005434 hs2005441; omega
  clear A2005666
  have l2005670 := L7 (0) (s 3 + q) (by clear * - hs2005669; omega) (by clear * - hs2005669; omega)
  have l2005671 := L7 (0) (s 3 + q - 1) (by clear * - hs2005669; omega) (by clear * - hs2005669; omega)
  exact sub2005672 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2005427 hs2005434 hs2005441 hs2005669

theorem sub2005437 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 6 + 0 * K))
    (hs2005427 : s 6 - q = (s 1 + 0 * K))
    (hs2005434 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2005421 := L6 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m6 hs2004861; omega)
  have l2005422 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005425 := Wc (s 6 - q) (s 6) (by ring)
  have w2005426 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l2005428 := L1 (0) (s 6 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2005429 := L0 (0) (s 6 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005432 := Wc (s 4) (s 4 + q) (by ring)
  have w2005433 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l2005435 := L7 (0) (s 4 + q) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have l2005436 := L7 (0) (s 4 + q - 1) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
  have A2005438 := loc2t (s 2 + q)
  have w2005439 := Wc (s 2) (s 2 + q) (by ring)
  have w2005440 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs2005441 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005438 (by clear * - m1 hs2004861; omega) (by clear * - m2 m3 hs2005434; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p3 p4 g2 g3 w2005433 l2005436 w2005440 hR; omega)
  clear A2005438
  rcases hs2005441 with hs2005441 | hs2005441
  ·
    have l2005442 := L6 (0) (s 2 + q) (by clear * - hs2005441; omega) (by clear * - hs2005441; omega)
    have l2005443 := L6 (0) (s 2 + q - 1) (by clear * - hs2005441; omega) (by clear * - hs2005441; omega)
    exact sub2005444 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2005427 hs2005434 hs2005441
  ·
    have l2005663 := L7 (0) (s 2 + q) (by clear * - hs2005441; omega) (by clear * - m2 m3 hs2005434; omega)
    have l2005664 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs2004861; omega) (by clear * - hs2005441; omega)
    exact sub2005665 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2005427 hs2005434 hs2005441

theorem sub2005430 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 6 + 0 * K))
    (hs2005427 : s 6 - q = (s 1 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2005421 := L6 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m6 hs2004861; omega)
  have l2005422 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2004861; omega) (by clear * - hs2004861; omega)
  have w2005425 := Wc (s 6 - q) (s 6) (by ring)
  have w2005426 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l2005428 := L1 (0) (s 6 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2005429 := L0 (0) (s 6 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  have A2005431 := loc2t (s 4 + q)
  have w2005432 := Wc (s 4) (s 4 + q) (by ring)
  have w2005433 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs2005434 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005431 (by clear * - m1 m2 m3 hs2004861; omega) (by clear * - hq1 m4 m5 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004859 l2005421 w2005433 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004859 l2005421 w2005433 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j9 k5 p1 p5 p9 p0 g4 g9 w2004860 l2005422 w2005433 hR; omega); (next => clear * - j0 j4 j5 j9 k5 p1 p5 p9 p0 g4 g9 w2004860 l2005422 w2005433 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 p0 g0 g4 w2005432 w2005433 hR; omega); (next => clear * - hR; omega)
  clear A2005431
  rcases hs2005434 with hs2005434 | hs2005434 | hs2005434 | hs2005434
  ·
    have l2005435 := L7 (0) (s 4 + q) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
    have l2005436 := L7 (0) (s 4 + q - 1) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
    exact sub2005437 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2005427 hs2005434
  ·
    have l2005815 := L8 (0) (s 4 + q) (by clear * - hs2005434; omega) (by clear * - m8 hs2005434; omega)
    have l2005816 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs2005434; omega) (by clear * - hs2005434; omega)
    have A2005817 := loc2t (s 5 + q)
    have w2005818 := Wc (s 5) (s 5 + q) (by ring)
    have w2005819 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2005820 : s 5 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) ∨ s 5 + q = (s 0 + 1 * K) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005817 (by clear * - m4 hs2005434; omega) (by clear * - hq1 m5 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j6 j7 j8 j9 k7 p1 p6 p7 p8 p9 p0 g6 g8 g9 w2004860 l2005422 w2005818 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j9 p5 p9 p0 g0 g9 w2005432 l2005815 w2005819 hR; omega)
    clear A2005817
    rcases hs2005820 with hs2005820 | hs2005820 | hs2005820
    ·
      have l2005821 := L9 (0) (s 5 + q) (by clear * - hs2005820; omega) (by clear * - m9 hlast hs2005820; omega)
      have l2005822 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs2005434; omega) (by clear * - hs2005820; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2004860 l2005422 w2005818 l2005821; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g6 w2004859 w2004860 l2005421 l2005422 w2005433 l2005816 w2005818 l2005821; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2004860 l2005422 w2005818 l2005821; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2004860 l2005422 w2005818 l2005821; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 k5 k7 p1 p5 p6 p7 p0 g4 g6 w2004860 l2005422 w2005433 l2005816 w2005818 l2005821; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2004860 l2005422 w2005818 l2005821; omega
      have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 j7 k5 k7 p1 p5 p6 p7 p0 g4 g6 w2004860 l2005422 w2005433 l2005816 w2005818 l2005821; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w2004860 l2005422 w2005818 l2005821; omega
      have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p1 p5 p6 p7 p8 p0 g6 g8 w2004860 l2005422 w2005432 l2005815 w2005818 l2005821; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p0 g9 w2004860 l2005422 w2005818 l2005821; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005823 := L9 (0) (s 5 + q) (by clear * - hs2005820; omega) (by clear * - hs2005820; omega)
      have l2005824 := L9 (0) (s 5 + q - 1) (by clear * - hs2005820; omega) (by clear * - hs2005820; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2004860 l2005422 w2005818 l2005823; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j6 j7 k7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g6 w2004859 w2004860 l2005421 l2005422 w2005433 l2005816 w2005818 w2005819 l2005823 l2005824; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2004860 l2005422 w2005818 l2005823; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2004860 l2005422 w2005818 l2005823; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j6 j7 k7 p1 p5 p6 p7 p0 g4 g6 w2004860 l2005422 w2005433 l2005816 w2005818 w2005819 l2005823 l2005824; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2004860 l2005422 w2005818 l2005823; omega
      have e6 : v 6 = 1 := by clear * - j0 j4 j6 j7 k7 p1 p5 p6 p7 p0 g4 g6 w2004860 l2005422 w2005433 l2005816 w2005818 w2005819 l2005823 l2005824; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w2004860 l2005422 w2005818 l2005823; omega
      have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k7 p1 p5 p6 p7 p8 p0 g6 g8 w2004860 l2005422 w2005432 l2005815 w2005818 w2005819 l2005823 l2005824; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p0 g9 w2004860 l2005422 w2005818 l2005823; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005825 := L0 (1) (s 5 + q) (by clear * - hs2005820; omega) (by clear * - m0 hs2005820; omega)
      have l2005826 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs2005820; omega) (by clear * - hs2005820; omega)
      have A2005827 := loc2t (s 6 + q)
      have w2005828 := Wc (s 6) (s 6 + q) (by ring)
      have w2005829 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005827 (by clear * - m5 hs2005820; omega) (by clear * - hq1 hs2004861; omega); clear * - j0 j5 j6 j9 k5 p5 p6 p9 p0 g6 g9 w2005432 l2005815 w2005828 hR; omega)
  ·
    have l2005830 := L9 (0) (s 4 + q) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
    have l2005831 := L9 (0) (s 4 + q - 1) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
    have A2005832 := loc2t (s 0 + q)
    have w2005833 := Wc (s 0) (s 0 + q) (by ring)
    have w2005834 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2005835 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_2_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005832 (by clear * - hq1 hq2; omega) (by clear * - m0 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w2005833 hR; omega); (next => clear * - j1 p1 g1 w2005833 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w2005433 l2005831 w2005833 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w2005433 l2005831 w2005833 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 p0 g0 g4 w2005433 l2005831 w2005833 hR; omega); (next => clear * - j0 j4 p0 g0 g4 w2005433 l2005831 w2005833 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A2005832
    rcases hs2005835 with hs2005835 | hs2005835 | hs2005835 | hs2005835 | hs2005835
    ·
      have l2005836 := L0 (0) (s 0 + q) (by clear * - hs2005835; omega) (by clear * - hs2005835; omega)
      have l2005837 := L0 (0) (s 0 + q - 1) (by clear * - hs2005835; omega) (by clear * - hs2005835; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w2005834 l2005837; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p0 g2 g3 g4 w2005432 w2005433 l2005830 l2005831 w2005834 l2005837; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2005834 l2005837; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2005834 l2005837; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005830 l2005831; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2005834 l2005837; omega
      have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 j7 j8 j9 k5 k7 k9 p5 p6 p7 p8 p9 g4 g6 g8 w2005433 l2005831 w2005834 l2005837; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2005834 l2005837; omega
      have e8 : v 8 = 1 := by clear * - j0 j2 j3 j7 j8 j9 k7 k9 p2 p3 p4 p7 p8 p9 g2 g3 g8 w2004859 l2005421 w2005433 l2005831 w2005834 l2005837; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 g9 w2005834 l2005837; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005838 := L3 (0) (s 0 + q) (by clear * - hs2005835; omega) (by clear * - m3 hs2005835; omega)
      have l2005839 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2005835; omega) (by clear * - hs2005835; omega)
      have e0 : v 0 = -1 := by clear * - j0 p4 p0 g0 w2005433 l2005831 w2005833 l2005838; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 k2 k3 p1 p2 p3 p4 p0 g2 g3 w2005433 l2005831 w2005833 l2005838; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p4 p0 g2 w2005433 l2005831 w2005833 l2005838; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p4 p0 g3 w2005433 l2005831 w2005833 l2005838; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005830 l2005831; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p4 p0 g5 w2005433 l2005831 w2005833 l2005838; omega
      have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 j7 j8 j9 k5 k7 k9 p4 p5 p6 p7 p8 p9 p0 g4 g6 g8 w2005433 l2005831 w2005833 l2005838; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p4 p0 g7 w2005433 l2005831 w2005833 l2005838; omega
      have e8 : v 8 = 1 := by clear * - j0 j2 j3 j7 j8 j9 k7 k9 p2 p3 p4 p7 p8 p9 p0 g2 g3 g8 w2004859 l2005421 w2005433 l2005831 w2005833 l2005838; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p4 p0 g9 w2005433 l2005831 w2005833 l2005838; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005840 := L3 (0) (s 0 + q) (by clear * - hs2005835; omega) (by clear * - hs2005835; omega)
      have l2005841 := L3 (0) (s 0 + q - 1) (by clear * - hs2005835; omega) (by clear * - hs2005835; omega)
      have e0 : v 0 = -1 := by clear * - j0 p4 p0 g0 w2005433 l2005831 w2005833 l2005840; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 k2 k3 p1 p2 p3 p4 p0 g2 g3 w2005433 l2005831 w2005833 l2005840; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p4 p0 g2 w2005433 l2005831 w2005833 l2005840; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p4 p0 g3 w2005433 l2005831 w2005833 l2005840; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005830 l2005831; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p4 p0 g5 w2005433 l2005831 w2005833 l2005840; omega
      have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 j7 j8 j9 k5 k7 k9 p4 p5 p6 p7 p8 p9 p0 g4 g6 g8 w2005433 l2005831 w2005833 l2005840; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p4 p0 g7 w2005433 l2005831 w2005833 l2005840; omega
      have e8 : v 8 = 1 := by clear * - j0 j2 j3 j7 j8 j9 k7 k9 p2 p3 p4 p7 p8 p9 p0 g2 g3 g8 w2004859 l2005421 w2005433 l2005831 w2005833 l2005840; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p4 p0 g9 w2005433 l2005831 w2005833 l2005840; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005842 := L5 (0) (s 0 + q) (by clear * - hs2005835; omega) (by clear * - m0 hs2004861; omega)
      have l2005843 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs2005835; omega) (by clear * - hs2005835; omega)
      have A2005844 := loc2t (s 5 + q)
      have w2005845 := Wc (s 5) (s 5 + q) (by ring)
      have w2005846 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs2005847 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m4 hs2005434 hs2005835; omega
      clear A2005844
      have l2005848 := L9 (0) (s 5 + q) (by clear * - hs2005847; omega) (by clear * - hs2005847; omega)
      have l2005849 := L9 (0) (s 5 + q - 1) (by clear * - hs2005847; omega) (by clear * - hs2005847; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2004860 l2005422 w2005845 l2005848; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p0 g2 g3 g4 w2004860 l2005422 w2005432 w2005433 l2005830 l2005831 w2005845 l2005848; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2004860 l2005422 w2005845 l2005848; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2004860 l2005422 w2005845 l2005848; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005830 l2005831; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2004860 l2005422 w2005845 l2005848; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k9 p1 p6 p7 p8 p9 p0 g6 g8 w2004860 l2005422 w2005845 l2005848; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p0 g7 w2004860 l2005422 w2005845 l2005848; omega
      have e8 : v 8 = 1 := by clear * - j0 j2 j3 j7 j8 j9 k7 k9 p1 p2 p3 p4 p7 p8 p9 p0 g2 g3 g8 w2004859 w2004860 l2005421 l2005422 w2005433 l2005831 w2005845 l2005848; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p0 g9 w2004860 l2005422 w2005845 l2005848; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005850 := L5 (0) (s 0 + q) (by clear * - hs2005835; omega) (by clear * - hs2005835; omega)
      have l2005851 := L5 (0) (s 0 + q - 1) (by clear * - hs2005835; omega) (by clear * - hs2005835; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 g0 w2004860 l2005422 w2005834 l2005851; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 p0 g2 g3 g4 w2004860 l2005422 w2005432 w2005433 l2005830 l2005831 w2005834 l2005851; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w2004860 l2005422 w2005834 l2005851; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w2004860 l2005422 w2005834 l2005851; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2005432 w2005433 l2005830 l2005831; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w2004860 l2005422 w2005834 l2005851; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 j9 k7 k9 p1 p6 p7 p8 p9 p0 g6 g8 w2004860 l2005422 w2005834 l2005851; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w2004860 l2005422 w2005834 l2005851; omega
      have e8 : v 8 = 1 := by clear * - j0 j2 j3 j7 j8 j9 k7 k9 p1 p2 p3 p4 p7 p8 p9 g2 g3 g8 w2004859 w2004860 l2005421 l2005422 w2005433 l2005831 w2005834 l2005851; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 g9 w2004860 l2005422 w2005834 l2005851; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
  ·
    have l2005852 := L0 (1) (s 4 + q) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
    have l2005853 := L0 (1) (s 4 + q - 1) (by clear * - hs2005434; omega) (by clear * - hs2005434; omega)
    have A2005854 := loc2t (s 5 + q)
    have w2005855 := Wc (s 5) (s 5 + q) (by ring)
    have w2005856 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2005857 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m4 m5 hs2004861 hs2005434; omega
    clear A2005854
    have l2005858 := L0 (1) (s 5 + q) (by clear * - hs2005857; omega) (by clear * - hs2005857; omega)
    have l2005859 := L0 (1) (s 5 + q - 1) (by clear * - hs2005857; omega) (by clear * - hs2005857; omega)
    have A2005860 := loc2t (s 6 + q)
    have w2005861 := Wc (s 6) (s 6 + q) (by ring)
    have w2005862 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2005863 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hq1 m4 m5 hs2004861 hs2005434; omega
    clear A2005860
    have l2005864 := L0 (1) (s 6 + q) (by clear * - hs2005863; omega) (by clear * - hs2005863; omega)
    have l2005865 := L0 (1) (s 6 + q - 1) (by clear * - hs2005863; omega) (by clear * - hs2005863; omega)
    have A2005866 := loc2t (s 8 + q)
    have w2005867 := Wc (s 8) (s 8 + q) (by ring)
    have w2005868 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2005869 : s 8 + q = (s 1 + 1 * K) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005866 (by clear * - m4 m5 m6 m7 hs2005434; omega) (by clear * - hq1 m8 m9 hlast hs2005434; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j9 p9 p0 g0 g9 w2005867 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w2005861 l2005864 w2005868 hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w2005861 l2005864 w2005868 hR; omega); (next => clear * - j0 j7 j9 p7 p8 p9 p0 g0 g7 g9 w2005861 l2005864 w2005867 w2005868 hR; omega); (next => clear * - j3 j8 p3 g3 g8 w2005867 w2005868 hR; omega); (next => clear * - j0 j2 j3 j7 j8 j9 k7 p2 p3 p7 p8 p9 p0 g2 g3 g8 g9 w2004859 l2005421 w2005861 l2005864 w2005867 hR; omega)
    clear A2005866
    have l2005870 := L1 (1) (s 8 + q) (by clear * - hs2005869; omega) (by clear * - m1 hs2005869; omega)
    have l2005871 := L0 (1) (s 8 + q - 1) (by clear * - m4 m5 m6 m7 hs2005434; omega) (by clear * - hs2005869; omega)
    have A2005872 := loc2t (s 7 + q)
    have w2005873 := Wc (s 7) (s 7 + q) (by ring)
    have w2005874 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2005875 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 hs2005434 hs2005869; omega
    clear A2005872
    have l2005876 := L0 (1) (s 7 + q) (by clear * - hs2005875; omega) (by clear * - hs2005875; omega)
    have l2005877 := L0 (1) (s 7 + q - 1) (by clear * - hs2005875; omega) (by clear * - hs2005875; omega)
    have A2005878 := loc2u (s 1 - q)
    have w2005879 := Wc (s 1 - q) (s 1) (by ring)
    have w2005880 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2005881 : s 1 - q = (s 8 - 1 * K) := by clear * - hs2005869; omega
    clear A2005878
    have l2005882 := L8 (-1) (s 1 - q) (by clear * - hs2005869; omega) (by clear * - m8 hs2005869; omega)
    have l2005883 := L7 (-1) (s 1 - q - 1) (by clear * - hs2005875; omega) (by clear * - hs2005869; omega)
    have A2005884 := loc2u (s 4 - q)
    have w2005885 := Wc (s 4 - q) (s 4) (by ring)
    have w2005886 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2005887 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by clear * - hq1 m4 m5 hs2004861 hs2005434; omega
    clear A2005884
    have l2005888 := L0 (0) (s 4 - q) (by clear * - hs2005887; omega) (by clear * - hs2005887; omega)
    have l2005889 := L0 (0) (s 4 - q - 1) (by clear * - hs2005887; omega) (by clear * - hs2005887; omega)
    have A2005890 := loc2u (s 5 - q)
    have w2005891 := Wc (s 5 - q) (s 5) (by ring)
    have w2005892 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2005893 : ((s 0 + 0 * K) < s 5 - q ∧ s 5 - q < (s 1 + 0 * K)) := by clear * - hq1 m4 m5 hs2004861 hs2005434; omega
    clear A2005890
    have l2005894 := L0 (0) (s 5 - q) (by clear * - hs2005893; omega) (by clear * - hs2005893; omega)
    have l2005895 := L0 (0) (s 5 - q - 1) (by clear * - hs2005893; omega) (by clear * - hs2005893; omega)
    have A2005896 := loc2u (s 8 - q)
    have w2005897 := Wc (s 8 - q) (s 8) (by ring)
    have w2005898 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    exfalso; (have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005896 (by clear * - hq1 hs2005869; omega) (by clear * - m8 m9 hlast hs2005434; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j7 p1 p7 p8 g1 g7 w2005861 l2005864 w2005898 hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w2005861 l2005864 w2005898 hR; omega); (next => clear * - j0 j7 j9 p7 p8 p9 p0 g0 g7 g9 w2005861 l2005864 w2005897 w2005898 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2005867 l2005870 w2005897 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2005867 l2005870 w2005897 hR; omega))

theorem sub2005423 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004861 : s 1 + q = (s 6 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2005421 := L6 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m6 hs2004861; omega)
  have l2005422 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2004861; omega) (by clear * - hs2004861; omega)
  have A2005424 := loc2u (s 6 - q)
  have w2005425 := Wc (s 6 - q) (s 6) (by ring)
  have w2005426 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have hs2005427 : s 6 - q = (s 1 + 0 * K) := by clear * - hs2004861; omega
  clear A2005424
  have l2005428 := L1 (0) (s 6 - q) (by clear * - hs2004861; omega) (by clear * - m1 hs2004861; omega)
  have l2005429 := L0 (0) (s 6 - q - 1) (by clear * - m0 hs2004861; omega) (by clear * - hs2004861; omega)
  exact sub2005430 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861 hs2005427

theorem sub2004857 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2004858 := loc2t (s 1 + q)
  have w2004859 := Wc (s 1) (s 1 + q) (by ring)
  have w2004860 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs2004861 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) ∨ s 1 + q = (s 8 + 0 * K) ∨ ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by have hR := rT_4_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004858 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2004860 hR; omega); (next => clear * - j1 g1 w2004860 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p3 g1 g3 w2004859 w2004860 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2004859 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2004859 w2004860 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2004859 w2004860 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w2004859 hR; omega); (next => clear * - j1 p1 g1 w2004859 hR; omega)
  clear A2004858
  rcases hs2004861 with hs2004861 | hs2004861 | hs2004861 | hs2004861 | hs2004861 | hs2004861 | hs2004861 | hs2004861 | hs2004861
  ·
    have l2004862 := L2 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
    have l2004863 := L2 (0) (s 1 + q - 1) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
    have A2004864 := loc2u (s 4 - q)
    have w2004865 := Wc (s 4 - q) (s 4) (by ring)
    have w2004866 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2004867 : ((s 2 + 0 * K) < s 4 - q ∧ s 4 - q < (s 3 + 0 * K)) := by have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004864 (by clear * - m3 hs2004861; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j3 p3 p4 g1 g3 w2004860 l2004863 w2004866 hR; omega); (next => clear * - j1 j3 p3 p4 g1 g3 w2004860 l2004863 w2004866 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 p4 g4 w2004865 hR; omega); (next => clear * - j4 p4 g4 w2004865 hR; omega)
    clear A2004864
    have l2004868 := L2 (0) (s 4 - q) (by clear * - hs2004867; omega) (by clear * - hs2004867; omega)
    have l2004869 := L2 (0) (s 4 - q - 1) (by clear * - hs2004867; omega) (by clear * - hs2004867; omega)
    have A2004870 := loc2u (s 8 - q)
    have w2004871 := Wc (s 8 - q) (s 8) (by ring)
    have w2004872 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs2004873 : ((s 6 + 0 * K) < s 8 - q ∧ s 8 - q < (s 7 + 0 * K)) := by have hR := rU_26_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004870 (by clear * - m4 m5 m6 m7 hs2004867; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2004863 w2004871 hR; omega); (next => clear * - j3 j8 p3 g3 g8 w2004871 w2004872 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k5 k7 p1 p3 p4 p5 p6 p7 p8 p9 p0 g3 g4 g6 g8 g9 w2004860 l2004863 w2004871 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2004863 w2004865 l2004868 w2004871 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2004863 w2004865 l2004868 w2004871 hR; omega); (next => clear * - j5 j8 p5 g5 g8 w2004871 w2004872 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 p1 p5 p6 p7 p8 p9 p0 g5 g6 g8 g9 w2004860 l2004863 w2004865 l2004868 w2004871 hR; omega); (next => clear * - j0 j5 j7 j9 k7 p1 p5 p7 p8 p9 p0 g5 g9 w2004860 l2004863 w2004865 l2004868 w2004871 w2004872 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w2004871 hR; omega); (next => clear * - j8 p8 g8 w2004871 hR; omega)
    clear A2004870
    have l2004874 := L6 (0) (s 8 - q) (by clear * - hs2004873; omega) (by clear * - hs2004873; omega)
    have l2004875 := L6 (0) (s 8 - q - 1) (by clear * - hs2004873; omega) (by clear * - hs2004873; omega)
    have A2004876 := loc2t (s 0 + q)
    have w2004877 := Wc (s 0) (s 0 + q) (by ring)
    have w2004878 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2004879 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m8 m9 hlast hs2004861 hs2004867 hs2004873; omega
    clear A2004876
    have l2004880 := L2 (0) (s 0 + q) (by clear * - hs2004879; omega) (by clear * - hs2004879; omega)
    have l2004881 := L2 (0) (s 0 + q - 1) (by clear * - hs2004879; omega) (by clear * - hs2004879; omega)
    have A2004882 := loc2t (s 3 + q)
    have w2004883 := Wc (s 3) (s 3 + q) (by ring)
    have w2004884 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004882 (by clear * - hA m0 m3 m4 m5 m8 m9 hlast hs2004861 hs2004873; omega) (by clear * - m3 m4 m5 hs2004873; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j4 j5 j6 k5 p1 p4 p5 p6 g4 g6 w2004860 l2004863 w2004878 l2004881 w2004883 hR; omega); (next => clear * - j0 j3 j9 p1 p3 p8 p9 p0 g0 g3 g9 w2004860 l2004863 w2004871 w2004872 l2004874 l2004875 w2004883 hR; omega); (next => clear * - j0 j3 j9 p1 p3 p8 p9 p0 g0 g3 g9 w2004860 l2004863 w2004871 w2004872 l2004874 l2004875 w2004883 hR; omega))
  ·
    have l2004885 := L4 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m4 hs2004861; omega)
    have l2004886 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004861; omega) (by clear * - hs2004861; omega)
    exact sub2004887 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861
  ·
    have l2005321 := L4 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
    have l2005322 := L4 (0) (s 1 + q - 1) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
    exact sub2005323 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861
  ·
    have l2005392 := L5 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
    have l2005393 := L5 (0) (s 1 + q - 1) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
    have A2005394 := loc2t (s 4 + q)
    have w2005395 := Wc (s 4) (s 4 + q) (by ring)
    have w2005396 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2005397 : s 4 + q = (s 8 + 0 * K) := by have hR := rT_12_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005394 (by clear * - m1 m2 m3 hs2004861; omega) (by clear * - hq1 m4 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004859 l2005392 w2005396 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004859 l2005392 w2005396 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w2004859 l2005392 w2005395 w2005396 hR; omega); (next => clear * - j2 j3 j6 p2 p3 p4 p6 g2 g3 g6 w2004859 l2005392 w2005396 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w2004859 l2005392 w2005395 w2005396 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w2004859 l2005392 w2005395 w2005396 hR; omega); (next => clear * - j0 j2 j3 j6 j7 j8 j9 k7 p1 p2 p3 p4 p6 p7 p8 p9 p0 g2 g3 g6 g8 g9 w2004859 w2004860 l2005392 l2005393 w2005396 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004859 w2004860 l2005392 l2005393 w2005396 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004859 w2004860 l2005392 l2005393 w2005396 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2004859 l2005392 w2005395 hR; omega)
    clear A2005394
    have l2005398 := L8 (0) (s 4 + q) (by clear * - hs2005397; omega) (by clear * - m8 hs2005397; omega)
    have l2005399 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs2005397; omega) (by clear * - hs2005397; omega)
    have A2005400 := loc2t (s 3 + q)
    have w2005401 := Wc (s 3) (s 3 + q) (by ring)
    have w2005402 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2005403 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005400 (by clear * - m1 m2 hs2004861; omega) (by clear * - m3 hs2005397; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w2004859 l2005392 w2005401 hR; omega); (next => clear * - j2 j3 j6 p2 p3 p6 g2 g3 g6 w2004859 l2005392 w2005401 hR; omega); (next => clear * - j2 j3 j6 p2 p3 p6 g2 g3 g6 w2004859 l2005392 w2005401 hR; omega); (next => clear * - j2 j6 p2 p3 p6 g2 g6 w2004859 l2005392 w2005402 hR; omega); (next => clear * - hR; omega)
    clear A2005400
    have l2005404 := L7 (0) (s 3 + q) (by clear * - hs2005403; omega) (by clear * - hs2005403; omega)
    have l2005405 := L7 (0) (s 3 + q - 1) (by clear * - hs2005403; omega) (by clear * - hs2005403; omega)
    have A2005406 := loc2t (s 5 + q)
    have w2005407 := Wc (s 5) (s 5 + q) (by ring)
    have w2005408 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2005409 : s 5 + q = (s 0 + 1 * K) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005406 (by clear * - m4 hs2005397; omega) (by clear * - hq1 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j6 j7 j9 k7 p1 p2 p3 p4 p6 p7 p9 p0 g2 g3 g6 g9 w2004859 w2004860 l2005392 l2005393 w2005396 l2005399 w2005407 hR; omega); (next => clear * - j0 j2 j3 j6 j7 k7 p1 p2 p3 p4 p6 p7 p0 g2 g3 g6 w2004859 w2004860 l2005392 l2005393 w2005396 l2005399 w2005407 hR; omega); (next => clear * - j0 j2 j3 j6 j7 k7 p1 p2 p3 p4 p6 p7 p0 g2 g3 g6 w2004859 w2004860 l2005392 l2005393 w2005396 l2005399 w2005407 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p1 g1 g5 w2004859 l2005392 w2005408 hR; omega)
    clear A2005406
    have l2005410 := L0 (1) (s 5 + q) (by clear * - hs2005409; omega) (by clear * - hq1 hs2004861; omega)
    have l2005411 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs2005409; omega) (by clear * - hs2005409; omega)
    have A2005412 := loc2t (s 0 + q)
    have w2005413 := Wc (s 0) (s 0 + q) (by ring)
    have w2005414 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2005415 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_2_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005412 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2005409; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j6 j7 k7 p2 p3 p4 p6 p7 g2 g3 g6 w2004859 l2005392 w2005396 l2005399 w2005414 hR; omega); (next => clear * - j1 p1 g1 w2005413 hR; omega); (next => clear * - j1 p1 g1 w2005413 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j3 j6 j7 k7 p1 p3 p4 p6 p7 g1 g3 g6 w2004859 l2005392 w2005396 l2005399 w2005413 w2005414 hR; omega); (next => clear * - j0 j2 j3 j6 j7 k7 p1 p2 p3 p4 p6 p7 g2 g3 g6 w2004859 w2004860 l2005392 l2005393 w2005396 l2005399 w2005414 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 g0 g2 g3 w2004859 w2004860 l2005392 l2005393 w2005414 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 g0 g2 g3 w2004859 w2004860 l2005392 l2005393 w2005414 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2004859 l2005392 w2005413 hR; omega)
    clear A2005412
    have l2005416 := L2 (0) (s 0 + q) (by clear * - hs2005415; omega) (by clear * - m2 hs2005415; omega)
    have l2005417 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2005415; omega) (by clear * - hs2005415; omega)
    have A2005418 := loc2t (s 7 + q)
    have w2005419 := Wc (s 7) (s 7 + q) (by ring)
    have w2005420 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005418 (by clear * - m6 hs2004861 hs2005409; omega) (by clear * - m8 m9 hlast hs2005403 hs2005415; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j6 p1 p6 p7 g1 g6 w2004859 l2005392 w2005420 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2005396 l2005399 w2005413 l2005416 w2005419 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w2005396 l2005399 w2005413 l2005416 w2005419 hR; omega))
  ·
    have l2005421 := L6 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m6 hs2004861; omega)
    have l2005422 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2004861; omega) (by clear * - hs2004861; omega)
    exact sub2005423 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004861
  ·
    have l2005899 := L6 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
    have l2005900 := L6 (0) (s 1 + q - 1) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
    have A2005901 := loc2t (s 8 + q)
    have w2005902 := Wc (s 8) (s 8 + q) (by ring)
    have w2005903 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2005904 : s 8 + q = (s 1 + 1 * K) := by have hR := rT_18_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005901 (by clear * - hq1 hq2; omega) (by clear * - m0 m8 m9 hlast hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2005903 hR; omega); (next => clear * - j0 j7 p1 p7 p8 p0 g0 g7 w2004860 l2005900 w2005902 w2005903 hR; omega); (next => clear * - j0 j7 p1 p7 p8 p0 g0 g7 w2004860 l2005900 w2005903 hR; omega); (next => clear * - j0 j7 p1 p7 p8 p0 g0 g7 w2004860 l2005900 w2005903 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2005902 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p7 p8 g1 g7 w2004860 l2005900 w2005903 hR; omega); (next => clear * - j1 j7 p7 p8 g1 g7 w2004860 l2005900 w2005903 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 j9 k3 k5 p1 p2 p3 p4 p5 p6 p9 p0 g2 g4 g6 g9 w2004859 w2004860 l2005899 l2005900 w2005902 hR; omega); (next => clear * - j3 j8 p3 g3 g8 w2005902 w2005903 hR; omega); (next => clear * - j0 j2 j3 j7 j8 j9 k7 p1 p2 p3 p7 p8 p9 p0 g2 g3 g8 g9 w2004859 w2004860 l2005899 l2005900 w2005902 hR; omega); (next => clear * - j0 j5 j6 j9 k5 p1 p5 p6 p9 p0 g6 g9 w2004860 l2005900 w2005902 hR; omega); (next => clear * - j0 j5 j6 j9 k5 p1 p5 p6 p9 p0 g6 g9 w2004860 l2005900 w2005902 hR; omega); (next => clear * - j5 j8 p5 g5 g8 w2005902 w2005903 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k7 p1 p6 p7 p8 p9 p0 g6 g8 g9 w2004860 l2005900 w2005902 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2005900 w2005902 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2005900 w2005902 hR; omega)
    clear A2005901
    have l2005905 := L1 (1) (s 8 + q) (by clear * - hs2005904; omega) (by clear * - m1 hs2005904; omega)
    have l2005906 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs2005904; omega) (by clear * - hs2005904; omega)
    have A2005907 := loc2u (s 1 - q)
    have w2005908 := Wc (s 1 - q) (s 1) (by ring)
    have w2005909 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2005910 : s 1 - q = (s 8 - 1 * K) := by clear * - hs2005904; omega
    clear A2005907
    have l2005911 := L8 (-1) (s 1 - q) (by clear * - hs2005904; omega) (by clear * - m8 hs2005904; omega)
    have l2005912 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs2005904; omega) (by clear * - hs2005910; omega)
    have A2005913 := loc2u (s 4 - q)
    have w2005914 := Wc (s 4 - q) (s 4) (by ring)
    have w2005915 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2005916 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005913 (by clear * - m1 m2 m3 hs2005910; omega) (by clear * - m4 m5 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005902 l2005905 w2005915 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2005902 l2005905 w2005915 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004859 w2004860 l2005899 l2005900 w2005915 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004859 w2004860 l2005899 l2005900 w2005915 hR; omega); (next => clear * - hR; omega)
    clear A2005913
    have l2005917 := L0 (0) (s 4 - q) (by clear * - hs2005916; omega) (by clear * - hs2005916; omega)
    have l2005918 := L0 (0) (s 4 - q - 1) (by clear * - hs2005916; omega) (by clear * - hs2005916; omega)
    have A2005919 := loc2u (s 5 - q)
    have w2005920 := Wc (s 5 - q) (s 5) (by ring)
    have w2005921 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2005922 : ((s 0 + 0 * K) < s 5 - q ∧ s 5 - q < (s 1 + 0 * K)) := by clear * - m4 m5 hs2004861 hs2005916; omega
    clear A2005919
    have l2005923 := L0 (0) (s 5 - q) (by clear * - hs2005922; omega) (by clear * - hs2005922; omega)
    have l2005924 := L0 (0) (s 5 - q - 1) (by clear * - hs2005922; omega) (by clear * - hs2005922; omega)
    have A2005925 := loc2u (s 6 - q)
    have w2005926 := Wc (s 6 - q) (s 6) (by ring)
    have w2005927 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs2005928 : ((s 0 + 0 * K) < s 6 - q ∧ s 6 - q < (s 1 + 0 * K)) := by clear * - m4 m5 hs2004861 hs2005916; omega
    clear A2005925
    have l2005929 := L0 (0) (s 6 - q) (by clear * - hs2005928; omega) (by clear * - hs2004861; omega)
    have l2005930 := L0 (0) (s 6 - q - 1) (by clear * - hs2005928; omega) (by clear * - hs2004861; omega)
    have A2005931 := loc2u (s 8 - q)
    have w2005932 := Wc (s 8 - q) (s 8) (by ring)
    have w2005933 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    exfalso; (have hR := rU_24_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005931 (by clear * - m7 hs2004861; omega) (by clear * - hA m8 m9 hlast hs2004861 hs2005904 hs2005916; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j7 p7 p8 g1 g7 w2004860 l2005900 w2005933 hR; omega); (next => clear * - j1 j7 p7 p8 g1 g7 w2004860 l2005900 w2005933 hR; omega); (next => clear * - j0 j2 j9 p1 p2 p9 p0 g0 g2 g9 w2004859 w2004860 l2005899 l2005900 w2005932 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2005902 l2005905 w2005932 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2005902 l2005905 w2005932 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2005914 l2005917 w2005932 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2005914 l2005917 w2005932 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2005902 l2005905 w2005914 l2005917 w2005932 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2005902 l2005905 w2005914 l2005917 w2005932 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2005900 w2005932 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004860 l2005900 w2005932 hR; omega))
  ·
    have l2005934 := L7 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
    have l2005935 := L7 (0) (s 1 + q - 1) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
    have A2005936 := loc2t (s 4 + q)
    have w2005937 := Wc (s 4) (s 4 + q) (by ring)
    have w2005938 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2005939 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005936 (by clear * - m1 m2 m3 hs2004861; omega) (by clear * - hq1 m4 m5 m6 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004859 l2005934 w2005938 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004859 l2005934 w2005938 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w2004859 l2005934 w2005938 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w2004859 l2005934 w2005938 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004859 w2004860 l2005934 l2005935 w2005938 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004859 w2004860 l2005934 l2005935 w2005938 hR; omega); (next => clear * - hR; omega)
    clear A2005936
    have l2005940 := L0 (1) (s 4 + q) (by clear * - hs2005939; omega) (by clear * - hs2005939; omega)
    have l2005941 := L0 (1) (s 4 + q - 1) (by clear * - hs2005939; omega) (by clear * - hs2005939; omega)
    have A2005942 := loc2t (s 5 + q)
    have w2005943 := Wc (s 5) (s 5 + q) (by ring)
    have w2005944 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2005945 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m4 m5 m6 hs2004861 hs2005939; omega
    clear A2005942
    have l2005946 := L0 (1) (s 5 + q) (by clear * - hs2005945; omega) (by clear * - hs2005945; omega)
    have l2005947 := L0 (1) (s 5 + q - 1) (by clear * - hs2005945; omega) (by clear * - hs2005945; omega)
    have A2005948 := loc2t (s 6 + q)
    have w2005949 := Wc (s 6) (s 6 + q) (by ring)
    have w2005950 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005948 (by clear * - m4 m5 hs2005939; omega) (by clear * - hq1 m6 hs2004861; omega); clear * - j1 j7 p1 p7 g1 g7 w2004859 l2005934 w2005949 hR; omega)
  ·
    have l2005951 := L8 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - m8 hs2004861; omega)
    have l2005952 := L7 (0) (s 1 + q - 1) (by clear * - m7 hs2004861; omega) (by clear * - hs2004861; omega)
    have A2005953 := loc2t (s 8 + q)
    have w2005954 := Wc (s 8) (s 8 + q) (by ring)
    have w2005955 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2005956 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005953 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2004861; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2005955 hR; omega); (next => clear * - j8 g8 w2005955 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p0 g0 g8 w2005954 w2005955 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2005954 hR; omega)
    clear A2005953
    have l2005957 := L9 (0) (s 8 + q) (by clear * - hs2005956; omega) (by clear * - hs2005956; omega)
    have l2005958 := L9 (0) (s 8 + q - 1) (by clear * - hs2005956; omega) (by clear * - hs2005956; omega)
    have A2005959 := loc2t (s 3 + q)
    have w2005960 := Wc (s 3) (s 3 + q) (by ring)
    have w2005961 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2005962 : s 3 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005959 (by clear * - m1 m2 hs2004861; omega) (by clear * - m3 m4 m5 m6 m7 hs2005956; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w2004859 l2005951 w2005960 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A2005959
    rcases hs2005962 with hs2005962 | hs2005962
    ·
      have l2005963 := L9 (0) (s 3 + q) (by clear * - hs2005962; omega) (by clear * - m3 m4 m5 m6 m7 hs2005956; omega)
      have l2005964 := L8 (0) (s 3 + q - 1) (by clear * - m1 m2 hs2004861; omega) (by clear * - hs2005962; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p8 p0 g0 w2004860 l2005952 w2005955 l2005958; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p8 p0 g0 g2 g3 w2004859 w2004860 l2005951 l2005952 w2005954 w2005955 l2005957 l2005958 w2005960 l2005963; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p8 p0 g2 w2004860 l2005952 w2005955 l2005958; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p8 p0 g3 w2004860 l2005952 w2005955 l2005958; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 k5 k7 p1 p4 p5 p6 p7 p8 p0 g4 g6 w2004860 l2005952 w2005955 l2005958 w2005960 l2005963; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p8 p0 g5 w2004860 l2005952 w2005955 l2005958; omega
      have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 j7 k5 k7 p1 p4 p5 p6 p7 p8 p0 g4 g6 w2004860 l2005952 w2005955 l2005958 w2005960 l2005963; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p8 p0 g7 w2004860 l2005952 w2005955 l2005958; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w2005954 w2005955 l2005957 l2005958; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p8 p0 g9 w2004860 l2005952 w2005955 l2005958; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
    ·
      have l2005965 := L9 (0) (s 3 + q) (by clear * - hs2005962; omega) (by clear * - hs2005962; omega)
      have l2005966 := L9 (0) (s 3 + q - 1) (by clear * - hs2005962; omega) (by clear * - hs2005962; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p8 p0 g0 w2004860 l2005952 w2005955 l2005958; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p8 p0 g0 g2 g3 w2004859 w2004860 l2005951 l2005952 w2005954 w2005955 l2005957 l2005958 w2005960 l2005965; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p8 p0 g2 w2004860 l2005952 w2005955 l2005958; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p8 p0 g3 w2004860 l2005952 w2005955 l2005958; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 k5 k7 p1 p4 p5 p6 p7 p8 p0 g4 g6 w2004860 l2005952 w2005955 l2005958 w2005960 l2005965; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p8 p0 g5 w2004860 l2005952 w2005955 l2005958; omega
      have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 j7 k5 k7 p1 p4 p5 p6 p7 p8 p0 g4 g6 w2004860 l2005952 w2005955 l2005958 w2005960 l2005965; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p8 p0 g7 w2004860 l2005952 w2005955 l2005958; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w2005954 w2005955 l2005957 l2005958; omega
      have e9 : v 9 = -1 := by clear * - j0 k9 p1 p8 p0 g9 w2004860 l2005952 w2005955 l2005958; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T87
  ·
    have l2005967 := L9 (0) (s 1 + q) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
    have l2005968 := L9 (0) (s 1 + q - 1) (by clear * - hs2004861; omega) (by clear * - hs2004861; omega)
    have A2005969 := loc2t (s 4 + q)
    have w2005970 := Wc (s 4) (s 4 + q) (by ring)
    have w2005971 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2005972 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005969 (by clear * - m1 m2 m3 hs2004861; omega) (by clear * - hq1 m4 m5 m6 m7 m8 hs2004861; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004859 l2005967 w2005971 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004859 l2005967 w2005971 hR; omega); (next => clear * - hR; omega)
    clear A2005969
    have l2005973 := L0 (1) (s 4 + q) (by clear * - hs2005972; omega) (by clear * - hs2005972; omega)
    have l2005974 := L0 (1) (s 4 + q - 1) (by clear * - hs2005972; omega) (by clear * - hs2005972; omega)
    have A2005975 := loc2t (s 5 + q)
    have w2005976 := Wc (s 5) (s 5 + q) (by ring)
    have w2005977 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2005978 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m4 m5 m6 m7 m8 hs2004861 hs2005972; omega
    clear A2005975
    have l2005979 := L0 (1) (s 5 + q) (by clear * - hs2005978; omega) (by clear * - hs2005978; omega)
    have l2005980 := L0 (1) (s 5 + q - 1) (by clear * - hs2005978; omega) (by clear * - hs2005978; omega)
    have A2005981 := loc2t (s 6 + q)
    have w2005982 := Wc (s 6) (s 6 + q) (by ring)
    have w2005983 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2005984 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hq1 m4 m5 m6 m7 m8 hs2004861 hs2005972; omega
    clear A2005981
    have l2005985 := L0 (1) (s 6 + q) (by clear * - hs2005984; omega) (by clear * - hs2005984; omega)
    have l2005986 := L0 (1) (s 6 + q - 1) (by clear * - hs2005984; omega) (by clear * - hs2005984; omega)
    have A2005987 := loc2t (s 7 + q)
    have w2005988 := Wc (s 7) (s 7 + q) (by ring)
    have w2005989 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2005990 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - hq1 m4 m5 m6 m7 m8 hs2004861 hs2005972; omega
    clear A2005987
    have l2005991 := L0 (1) (s 7 + q) (by clear * - hs2005990; omega) (by clear * - hs2005990; omega)
    have l2005992 := L0 (1) (s 7 + q - 1) (by clear * - hs2005990; omega) (by clear * - hs2005990; omega)
    have A2005993 := loc2t (s 8 + q)
    have w2005994 := Wc (s 8) (s 8 + q) (by ring)
    have w2005995 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2005993 (by clear * - m4 m5 m6 m7 hs2005972; omega) (by clear * - hq1 m8 hs2004861; omega); clear * - j1 j9 p1 p9 g1 g9 w2004859 l2005967 w2005994 hR; omega)

end J10CycleWords
