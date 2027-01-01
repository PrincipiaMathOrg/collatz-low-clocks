import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 10

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+--+-+-+, -+--+-++- of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub6395 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs6374 : s 0 + q = (s 2 + 0 * K))
    (hs6383 : s 2 - q = (s 0 + 0 * K))
    (hs6390 : s 8 + q = (s 1 + 1 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w6372 := Wc (s 0) (s 0 + q) (by ring)
  have w6373 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l6377 := L2 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - m2 hs6374; omega)
  have l6378 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs6374; omega) (by clear * - hs6374; omega)
  have w6381 := Wc (s 2 - q) (s 2) (by ring)
  have w6382 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l6384 := L0 (0) (s 2 - q) (by clear * - hs6374; omega) (by clear * - m0 hs6374; omega)
  have l6385 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs6374; omega) (by clear * - hs6374; omega)
  have w6388 := Wc (s 8) (s 8 + q) (by ring)
  have w6389 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l6393 := L1 (1) (s 8 + q) (by clear * - hs6390; omega) (by clear * - m1 hs6390; omega)
  have l6394 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs6390; omega) (by clear * - hs6390; omega)
  have A6396 := loc2u (s 1 - q)
  have w6397 := Wc (s 1 - q) (s 1) (by ring)
  have w6398 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs6399 : s 1 - q = (s 8 - 1 * K) := by clear * - hs6390; omega
  clear A6396
  have l6400 := L8 (-1) (s 1 - q) (by clear * - hs6390; omega) (by clear * - m8 hlast hs6399; omega)
  have l6401 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs6390; omega) (by clear * - hs6390; omega)
  have A6402 := loc2u (s 0 - q)
  have w6403 := Wc (s 0 - q) (s 0) (by ring)
  have w6404 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs6405 : ((s 2 - 1 * K) < s 0 - q ∧ s 0 - q < (s 3 - 1 * K)) ∨ s 0 - q = (s 3 - 1 * K) ∨ ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) := by clear * - hq1 m0 m2 m3 m4 m5 m6 m8 hlast j0 j3 j6 j7 j8 k2 k7 p3 p6 p7 p8 p0 g2 g3 g6 g8 w6372 hs6374 l6377 hs6390 w6403 w6404 A6402; rcases A6402 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A6402
  rcases hs6405 with hs6405 | hs6405 | hs6405 | hs6405 | hs6405 | hs6405
  ·
    have l6406 := L2 (-1) (s 0 - q) (by clear * - hs6405; omega) (by clear * - hs6405; omega)
    have l6407 := L2 (-1) (s 0 - q - 1) (by clear * - hs6405; omega) (by clear * - hs6405; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6372 l6377 w6404 l6407; omega
    have e1 : v 1 = 1 := by clear * - j1 p1 g1 w6372 w6373 l6377 l6378 w6404 l6407; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6372 l6377 w6404 l6407; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6372 l6377 w6404 l6407; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w6372 l6377 w6404 l6407; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6372 l6377 w6404 l6407; omega
    have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w6372 l6377 w6404 l6407; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w6372 l6377 w6404 l6407; omega
    have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6372 l6377 w6389 l6394 w6404 l6407; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
  ·
    have l6408 := L3 (-1) (s 0 - q) (by clear * - hs6405; omega) (by clear * - m3 hs6405; omega)
    have l6409 := L2 (-1) (s 0 - q - 1) (by clear * - hq1 hs6374; omega) (by clear * - hs6405; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6372 l6377 w6404 l6409; omega
    have e1 : v 1 = 1 := by clear * - j1 p1 g1 w6372 w6373 l6377 l6378 w6404 l6409; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6372 l6377 w6404 l6409; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6372 l6377 w6404 l6409; omega
    have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k5 k7 p4 p5 p6 p7 p8 p0 g4 g6 g8 w6372 l6377 w6403 w6404 l6408 l6409; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6372 l6377 w6404 l6409; omega
    have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k5 k7 p4 p5 p6 p7 p8 p0 g4 g6 g8 w6372 l6377 w6403 w6404 l6408 l6409; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w6372 l6377 w6404 l6409; omega
    have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6372 l6377 w6389 l6394 w6404 l6409; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
  ·
    have l6410 := L4 (-1) (s 0 - q) (by clear * - hs6405; omega) (by clear * - hs6405; omega)
    have l6411 := L4 (-1) (s 0 - q - 1) (by clear * - hs6405; omega) (by clear * - hs6405; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6403 w6404 l6410 l6411; omega
    have e1 : v 1 = 1 := by clear * - j1 p1 g1 w6373 l6378 w6403 w6404 l6410 l6411; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6403 w6404 l6410 l6411; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6403 w6404 l6410 l6411; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w6403 w6404 l6410 l6411; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6403 w6404 l6410 l6411; omega
    have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w6403 w6404 l6410 l6411; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w6403 w6404 l6410 l6411; omega
    have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6389 l6394 w6403 w6404 l6410 l6411; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
  ·
    have l6412 := L5 (-1) (s 0 - q) (by clear * - hs6405; omega) (by clear * - m5 hs6405; omega)
    have l6413 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs6405; omega) (by clear * - hs6405; omega)
    have A6414 := loc2t (s 5 + q)
    have w6415 := Wc (s 5) (s 5 + q) (by ring)
    have w6416 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs6417 : s 5 + q = (s 0 + 1 * K) := by clear * - hs6405; omega
    clear A6414
    have l6418 := L0 (1) (s 5 + q) (by clear * - hs6405; omega) (by clear * - m5 m6 m7 hs6399; omega)
    have l6419 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs6417; omega) (by clear * - hs6405; omega)
    have A6420 := loc2t (s 6 + q)
    have w6421 := Wc (s 6) (s 6 + q) (by ring)
    have w6422 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs6423 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 m7 hs6399 hs6405; omega
    clear A6420
    have l6424 := L0 (1) (s 6 + q) (by clear * - hs6423; omega) (by clear * - hs6423; omega)
    have l6425 := L0 (1) (s 6 + q - 1) (by clear * - hs6423; omega) (by clear * - hs6423; omega)
    have A6426 := loc2t (s 7 + q)
    have w6427 := Wc (s 7) (s 7 + q) (by ring)
    have w6428 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs6429 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m6 m7 hs6390 hs6423; omega
    clear A6426
    have l6430 := L0 (1) (s 7 + q) (by clear * - hs6429; omega) (by clear * - hs6429; omega)
    have l6431 := L0 (1) (s 7 + q - 1) (by clear * - hs6429; omega) (by clear * - hs6429; omega)
    have A6432 := loc2u (s 3 - q)
    have w6433 := Wc (s 3 - q) (s 3) (by ring)
    have w6434 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs6435 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 hs6374 hs6405 w6433 A6432; rcases A6432 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6432
    have l6436 := L0 (0) (s 3 - q) (by clear * - hs6435; omega) (by clear * - hs6435; omega)
    have l6437 := L0 (0) (s 3 - q - 1) (by clear * - hs6435; omega) (by clear * - hs6435; omega)
    have A6438 := loc2u (s 4 - q)
    have w6439 := Wc (s 4 - q) (s 4) (by ring)
    have w6440 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs6441 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) ∨ s 4 - q = (s 1 + 0 * K) := by clear * - hA m3 m4 m5 m6 m7 j1 j3 p1 p3 p4 g1 g3 w6372 hs6374 l6377 hs6390 hs6417 hs6435 w6440 A6438; rcases A6438 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6438
    rcases hs6441 with hs6441 | hs6441
    ·
      have l6442 := L0 (0) (s 4 - q) (by clear * - hs6441; omega) (by clear * - hs6441; omega)
      have l6443 := L0 (0) (s 4 - q - 1) (by clear * - hs6441; omega) (by clear * - hs6441; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w6404 l6413 w6439 l6442; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w6373 l6378 w6404 l6413 w6439 l6442; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6404 l6413 w6439 l6442; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6404 l6413 w6439 l6442; omega
      have e4 : v 4 = 1 := by clear * - j4 p4 g4 w6433 l6436 w6439 l6442; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6404 l6413 w6439 l6442; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 g6 w6403 l6412 w6421 l6424; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w6404 l6413 w6439 l6442; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6389 l6394 w6404 l6413 w6439 l6442; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
    ·
      have l6444 := L1 (0) (s 4 - q) (by clear * - hs6441; omega) (by clear * - hA m1 m4 hs6374 hs6405 hs6429; omega)
      have l6445 := L0 (0) (s 4 - q - 1) (by clear * - m3 hs6435; omega) (by clear * - hs6441; omega)
      have A6446 := loc2t (s 1 + q)
      have w6447 := Wc (s 1) (s 1 + q) (by ring)
      have w6448 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs6449 : s 1 + q = (s 4 + 0 * K) := by clear * - hs6441; omega
      clear A6446
      have l6450 := L4 (0) (s 1 + q) (by clear * - hs6441; omega) (by clear * - m4 hs6441; omega)
      have l6451 := L3 (0) (s 1 + q - 1) (by clear * - hs6435; omega) (by clear * - hs6441; omega)
      have A6452 := loc2t (s 2 + q)
      have w6453 := Wc (s 2) (s 2 + q) (by ring)
      have w6454 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs6455 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 j1 j7 p1 p2 p7 g1 g7 hs6374 hs6390 hs6405 w6421 l6424 hs6441 w6454 A6452; rcases A6452 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6452
      have l6456 := L8 (0) (s 2 + q) (by clear * - hs6455; omega) (by clear * - hs6455; omega)
      have l6457 := L8 (0) (s 2 + q - 1) (by clear * - hs6455; omega) (by clear * - hs6455; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6372 l6377 w6453 l6456; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w6372 w6373 l6377 l6378 w6453 l6456; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6372 l6377 w6453 l6456; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6372 l6377 w6453 l6456; omega
      have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 k3 k5 p3 p4 p5 p6 p0 g4 g6 w6372 l6377 w6421 l6424 w6453 l6456; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6372 l6377 w6453 l6456; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 g6 w6403 l6412 w6421 l6424; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w6372 l6377 w6453 l6456; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w6372 l6377 w6389 l6394 w6453 l6456; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
  ·
    have l6458 := L6 (-1) (s 0 - q) (by clear * - hs6405; omega) (by clear * - hs6405; omega)
    have l6459 := L6 (-1) (s 0 - q - 1) (by clear * - hs6405; omega) (by clear * - hs6405; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6403 w6404 l6458 l6459; omega
    have e1 : v 1 = 1 := by clear * - j1 p1 g1 w6373 l6378 w6403 w6404 l6458 l6459; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6403 w6404 l6458 l6459; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6403 w6404 l6458 l6459; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w6403 w6404 l6458 l6459; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6403 w6404 l6458 l6459; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w6403 w6404 l6458 l6459; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w6403 w6404 l6458 l6459; omega
    have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6389 l6394 w6403 w6404 l6458 l6459; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
  ·
    have l6460 := L7 (-1) (s 0 - q) (by clear * - hs6405; omega) (by clear * - m0 hs6399; omega)
    have l6461 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs6405; omega) (by clear * - hs6405; omega)
    have A6462 := loc2t (s 2 + q)
    have w6463 := Wc (s 2) (s 2 + q) (by ring)
    have w6464 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs6465 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j2 j8 p8 g2 g8 hs6374 hs6405 w6463 w6464 A6462; rcases A6462 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6462
    rcases hs6465 with hs6465 | hs6465
    ·
      have l6466 := L7 (0) (s 2 + q) (by clear * - hs6465; omega) (by clear * - hs6465; omega)
      have l6467 := L7 (0) (s 2 + q - 1) (by clear * - hs6465; omega) (by clear * - hs6465; omega)
      have A6468 := loc2t (s 1 + q)
      have w6469 := Wc (s 1) (s 1 + q) (by ring)
      have w6470 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs6471 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j1 j7 p7 g1 g7 hs6374 hs6390 hs6405 hs6465 w6469 w6470 A6468; rcases A6468 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6468
      have l6472 := L7 (0) (s 1 + q) (by clear * - hs6471; omega) (by clear * - hs6471; omega)
      have l6473 := L7 (0) (s 1 + q - 1) (by clear * - hs6471; omega) (by clear * - hs6471; omega)
      have A6474 := loc2t (s 3 + q)
      have w6475 := Wc (s 3) (s 3 + q) (by ring)
      have w6476 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (clear * - m2 m3 m4 m5 m6 j1 j3 j8 p1 p2 p3 p8 g1 g3 g8 w6372 hs6374 l6377 hs6405 w6464 hs6465 l6467 w6475 A6474; rcases A6474 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l6477 := L8 (0) (s 2 + q) (by clear * - hs6465; omega) (by clear * - hs6465; omega)
      have l6478 := L8 (0) (s 2 + q - 1) (by clear * - hs6465; omega) (by clear * - hs6465; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6372 l6377 w6463 l6477; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w6372 w6373 l6377 l6378 w6463 l6477; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6372 l6377 w6463 l6477; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6372 l6377 w6463 l6477; omega
      have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w6372 l6377 w6463 l6477; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6372 l6377 w6463 l6477; omega
      have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w6372 l6377 w6463 l6477; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w6372 l6377 w6463 l6477; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w6372 l6377 w6389 l6394 w6463 l6477; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23

theorem sub6386 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs6374 : s 0 + q = (s 2 + 0 * K))
    (hs6383 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w6372 := Wc (s 0) (s 0 + q) (by ring)
  have w6373 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l6377 := L2 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - m2 hs6374; omega)
  have l6378 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs6374; omega) (by clear * - hs6374; omega)
  have w6381 := Wc (s 2 - q) (s 2) (by ring)
  have w6382 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l6384 := L0 (0) (s 2 - q) (by clear * - hs6374; omega) (by clear * - m0 hs6374; omega)
  have l6385 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs6374; omega) (by clear * - hs6374; omega)
  have A6387 := loc2t (s 8 + q)
  have w6388 := Wc (s 8) (s 8 + q) (by ring)
  have w6389 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs6390 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j8 g8 hs6374 w6389 A6387; rcases A6387 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A6387
  rcases hs6390 with hs6390 | hs6390 | hs6390
  ·
    have l6391 := L0 (1) (s 8 + q) (by clear * - hs6390; omega) (by clear * - hs6390; omega)
    have l6392 := L0 (1) (s 8 + q - 1) (by clear * - hs6390; omega) (by clear * - hs6390; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6388 l6391; omega
    have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w6373 l6378 w6388 l6391; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6388 l6391; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6388 l6391; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6388 l6391; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6388 l6391; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6388 l6391; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w6388 l6391; omega
    have e8 : v 8 = 1 := by clear * - j8 g8 w6388 w6389 l6391 l6392; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
  ·
    have l6393 := L1 (1) (s 8 + q) (by clear * - hs6390; omega) (by clear * - m1 hs6390; omega)
    have l6394 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs6390; omega) (by clear * - hs6390; omega)
    exact sub6395 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs6374 hs6383 hs6390
  ·
    have l6479 := L1 (1) (s 8 + q) (by clear * - hs6390; omega) (by clear * - hs6390; omega)
    have l6480 := L1 (1) (s 8 + q - 1) (by clear * - hs6390; omega) (by clear * - hs6390; omega)
    have A6481 := loc2u (s 0 - q)
    have w6482 := Wc (s 0 - q) (s 0) (by ring)
    have w6483 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs6484 : s 0 - q = (s 5 - 1 * K) ∨ s 0 - q = (s 7 - 1 * K) := by clear * - hq1 hA m2 m3 m4 m5 m6 j1 j3 j7 j8 p1 p3 p7 p8 p0 g1 g3 g7 g8 w6372 hs6374 l6377 w6389 l6480 w6482 w6483 A6481; rcases A6481 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6481
    rcases hs6484 with hs6484 | hs6484
    ·
      have l6485 := L5 (-1) (s 0 - q) (by clear * - hs6484; omega) (by clear * - m5 hs6484; omega)
      have l6486 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs6484; omega) (by clear * - hs6484; omega)
      have A6487 := loc2t (s 3 + q)
      have w6488 := Wc (s 3) (s 3 + q) (by ring)
      have w6489 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs6490 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j2 j3 j7 j8 p2 p3 p7 p8 g2 g3 g7 g8 hs6374 w6389 hs6390 l6480 hs6484 w6488 A6487; rcases A6487 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6487
      have l6491 := L5 (0) (s 3 + q) (by clear * - hs6490; omega) (by clear * - hs6490; omega)
      have l6492 := L5 (0) (s 3 + q - 1) (by clear * - hs6490; omega) (by clear * - hs6490; omega)
      have A6493 := loc2t (s 2 + q)
      have w6494 := Wc (s 2) (s 2 + q) (by ring)
      have w6495 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (clear * - hA m0 m2 m3 m6 m7 j2 j3 p3 g2 g3 hs6374 hs6390 hs6484 w6488 hs6490 l6491 w6495 A6493; rcases A6493 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l6496 := L7 (-1) (s 0 - q) (by clear * - hs6484; omega) (by clear * - m0 hs6390; omega)
      have l6497 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs6484; omega) (by clear * - hs6484; omega)
      have A6498 := loc2t (s 2 + q)
      have w6499 := Wc (s 2) (s 2 + q) (by ring)
      have w6500 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs6501 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m0 m2 m3 m4 m5 m6 j1 j8 p1 g1 g8 w6372 hs6374 l6377 w6389 hs6390 l6480 hs6484 w6499 A6498; rcases A6498 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6498
      have l6502 := L7 (0) (s 2 + q) (by clear * - hs6501; omega) (by clear * - hs6501; omega)
      have l6503 := L7 (0) (s 2 + q - 1) (by clear * - hs6501; omega) (by clear * - hs6501; omega)
      have A6504 := loc2t (s 3 + q)
      have w6505 := Wc (s 3) (s 3 + q) (by ring)
      have w6506 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (clear * - m2 m3 m4 m5 m6 j1 j3 j8 p1 p3 p8 g1 g3 g8 w6372 l6377 w6389 hs6390 l6480 hs6484 hs6501 w6505 A6504; rcases A6504 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub6379 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs6374 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w6372 := Wc (s 0) (s 0 + q) (by ring)
  have w6373 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l6377 := L2 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - m2 hs6374; omega)
  have l6378 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs6374; omega) (by clear * - hs6374; omega)
  have A6380 := loc2u (s 2 - q)
  have w6381 := Wc (s 2 - q) (s 2) (by ring)
  have w6382 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs6383 : s 2 - q = (s 0 + 0 * K) := by clear * - hs6374; omega
  clear A6380
  have l6384 := L0 (0) (s 2 - q) (by clear * - hs6374; omega) (by clear * - m0 hs6374; omega)
  have l6385 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs6374; omega) (by clear * - hs6374; omega)
  exact sub6386 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs6374 hs6383

theorem sub6518 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs6374 : s 0 + q = (s 3 + 0 * K))
    (hs6515 : s 3 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w6372 := Wc (s 0) (s 0 + q) (by ring)
  have w6373 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l6509 := L3 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - m3 hs6374; omega)
  have l6510 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs6374; omega) (by clear * - hs6374; omega)
  have w6513 := Wc (s 3 - q) (s 3) (by ring)
  have w6514 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l6516 := L0 (0) (s 3 - q) (by clear * - hs6374; omega) (by clear * - m0 hs6374; omega)
  have l6517 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs6374; omega) (by clear * - hs6374; omega)
  have A6519 := loc2t (s 8 + q)
  have w6520 := Wc (s 8) (s 8 + q) (by ring)
  have w6521 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs6522 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j8 p2 p0 g2 g8 w6373 hs6374 l6510 w6521 A6519; rcases A6519 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A6519
  rcases hs6522 with hs6522 | hs6522 | hs6522
  ·
    have l6523 := L0 (1) (s 8 + q) (by clear * - hs6522; omega) (by clear * - hs6522; omega)
    have l6524 := L0 (1) (s 8 + q - 1) (by clear * - hs6522; omega) (by clear * - hs6522; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6520 l6523; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6520 l6523; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6520 l6523; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6520 l6523; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w6373 l6510 w6520 l6523; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6520 l6523; omega
    have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w6373 l6510 w6520 l6523; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w6520 l6523; omega
    have e8 : v 8 = 1 := by clear * - j8 g8 w6520 w6521 l6523 l6524; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
  ·
    have l6525 := L1 (1) (s 8 + q) (by clear * - hs6522; omega) (by clear * - m1 hs6522; omega)
    have l6526 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs6522; omega) (by clear * - hs6522; omega)
    have A6527 := loc2u (s 1 - q)
    have w6528 := Wc (s 1 - q) (s 1) (by ring)
    have w6529 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs6530 : s 1 - q = (s 8 - 1 * K) := by clear * - hs6522; omega
    clear A6527
    have l6531 := L8 (-1) (s 1 - q) (by clear * - hs6522; omega) (by clear * - m8 hlast hs6522; omega)
    have l6532 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs6522; omega) (by clear * - hs6522; omega)
    have A6533 := loc2u (s 2 - q)
    have w6534 := Wc (s 2 - q) (s 2) (by ring)
    have w6535 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs6536 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by clear * - m1 m2 hs6374 hs6522; omega
    clear A6533
    have l6537 := L8 (-1) (s 2 - q) (by clear * - hs6536; omega) (by clear * - hs6536; omega)
    have l6538 := L8 (-1) (s 2 - q - 1) (by clear * - hs6536; omega) (by clear * - hs6536; omega)
    have A6539 := loc2t (s 1 + q)
    have w6540 := Wc (s 1) (s 1 + q) (by ring)
    have w6541 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs6542 : s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m3 m4 m5 j0 j2 j3 j5 j6 j7 j8 k7 p1 p2 p3 p5 p6 p7 p8 p0 g2 g3 g5 g6 g8 w6373 hs6374 l6510 hs6522 hs6536 w6540 w6541 A6539; rcases A6539 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6539
    rcases hs6542 with hs6542 | hs6542 | hs6542 | hs6542
    ·
      have l6543 := L4 (0) (s 1 + q) (by clear * - hs6542; omega) (by clear * - m4 hs6542; omega)
      have l6544 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs6374; omega) (by clear * - hs6542; omega)
      have A6545 := loc2t (s 4 + q)
      have w6546 := Wc (s 4) (s 4 + q) (by ring)
      have w6547 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs6548 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hA m0 m2 m3 m4 m5 m6 m7 j0 j4 j5 j6 j7 j8 k5 k7 p4 p5 p6 p7 p8 p0 g4 g6 g8 w6372 l6509 hs6522 hs6536 hs6542 w6547 A6545; rcases A6545 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6545
      have l6549 := L0 (1) (s 4 + q) (by clear * - hs6548; omega) (by clear * - hs6548; omega)
      have l6550 := L0 (1) (s 4 + q - 1) (by clear * - hs6548; omega) (by clear * - hs6548; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p2 g0 g2 w6373 l6510 w6540 l6543 w6546 l6549; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w6540 l6543 w6546 l6549; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p0 g2 w6373 l6510 w6520 l6525; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p2 g2 g3 w6373 l6510 w6540 l6543 w6546 l6549; omega
      have e4 : v 4 = 1 := by clear * - j4 p4 g4 w6372 l6509 w6546 l6549; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p2 g2 g5 w6373 l6510 w6540 l6543 w6546 l6549; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j5 j6 j7 j8 k5 k7 p2 p5 p6 p7 p8 p0 g2 g6 g8 w6373 l6510 w6540 l6543 w6546 l6549; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p2 g2 g7 w6373 l6510 w6540 l6543 w6546 l6549; omega
      have e8 : v 8 = 1 := by clear * - j2 j8 p2 p0 g2 g8 w6373 l6510 w6521 l6526 w6540 l6543 w6546 l6549; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
    ·
      have l6551 := L4 (0) (s 1 + q) (by clear * - hs6542; omega) (by clear * - hs6542; omega)
      have l6552 := L4 (0) (s 1 + q - 1) (by clear * - hs6542; omega) (by clear * - hs6542; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w6373 l6510 w6540 w6541 l6551 l6552; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w6540 w6541 l6551 l6552; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p0 g2 w6373 l6510 w6520 l6525; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w6373 l6510 w6540 w6541 l6551 l6552; omega
      have e4 : v 4 = 1 := by clear * - j4 p1 p4 g4 w6372 l6509 w6541 l6552; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w6373 l6510 w6540 w6541 l6551 l6552; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j5 j6 j7 j8 k5 k7 p1 p2 p5 p6 p7 p8 p0 g2 g6 g8 w6373 l6510 w6540 w6541 l6551 l6552; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w6373 l6510 w6540 w6541 l6551 l6552; omega
      have e8 : v 8 = 1 := by clear * - j2 j8 p1 p2 p0 g2 g8 w6373 l6510 w6521 l6526 w6540 w6541 l6551 l6552; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
    ·
      have l6553 := L6 (0) (s 1 + q) (by clear * - hs6542; omega) (by clear * - m6 hs6542; omega)
      have l6554 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs6542; omega) (by clear * - hs6542; omega)
      have A6555 := loc2t (s 6 + q)
      have w6556 := Wc (s 6) (s 6 + q) (by ring)
      have w6557 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs6558 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hA m3 m4 m5 m6 m7 j0 j6 j7 j8 k7 p1 p6 p7 p8 p0 g6 g8 hs6374 hs6522 hs6536 w6541 hs6542 l6554 w6557 A6555; rcases A6555 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6555
      have l6559 := L0 (1) (s 6 + q) (by clear * - hs6558; omega) (by clear * - hs6558; omega)
      have l6560 := L0 (1) (s 6 + q - 1) (by clear * - hs6558; omega) (by clear * - hs6558; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p2 g0 g2 w6373 l6510 w6540 l6553 w6556 l6559; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w6540 l6553 w6556 l6559; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p0 g2 w6373 l6510 w6520 l6525; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p2 g2 g3 w6373 l6510 w6540 l6553 w6556 l6559; omega
      have e4 : v 4 = 1 := by clear * - j0 j2 j4 j5 j6 k5 p2 p4 p5 p6 g2 g4 g6 w6372 w6373 l6509 l6510 w6540 l6553 w6556 l6559; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p2 g2 g5 w6373 l6510 w6540 l6553 w6556 l6559; omega
      have e6 : v 6 = 1 := by clear * - j6 p1 p6 g6 w6541 l6554 w6556 l6559; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p2 g2 g7 w6373 l6510 w6540 l6553 w6556 l6559; omega
      have e8 : v 8 = 1 := by clear * - j2 j8 p2 p0 g2 g8 w6373 l6510 w6521 l6526 w6540 l6553 w6556 l6559; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
    ·
      have l6561 := L6 (0) (s 1 + q) (by clear * - hs6542; omega) (by clear * - hs6542; omega)
      have l6562 := L6 (0) (s 1 + q - 1) (by clear * - hs6542; omega) (by clear * - hs6542; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w6373 l6510 w6540 w6541 l6561 l6562; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w6540 w6541 l6561 l6562; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p0 g2 w6373 l6510 w6520 l6525; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w6373 l6510 w6540 w6541 l6561 l6562; omega
      have e4 : v 4 = 1 := by clear * - j0 j2 j4 j5 j6 k5 p1 p2 p4 p5 p6 g2 g4 g6 w6372 w6373 l6509 l6510 w6540 w6541 l6561 l6562; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w6373 l6510 w6540 w6541 l6561 l6562; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j4 j5 j6 k5 p1 p2 p4 p5 p6 g2 g4 g6 w6372 w6373 l6509 l6510 w6540 w6541 l6561 l6562; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w6373 l6510 w6540 w6541 l6561 l6562; omega
      have e8 : v 8 = 1 := by clear * - j2 j8 p1 p2 p0 g2 g8 w6373 l6510 w6521 l6526 w6540 w6541 l6561 l6562; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
  ·
    have l6563 := L2 (1) (s 8 + q) (by clear * - hs6522; omega) (by clear * - hs6522; omega)
    have l6564 := L2 (1) (s 8 + q - 1) (by clear * - hs6522; omega) (by clear * - hs6522; omega)
    have A6565 := loc2t (s 1 + q)
    have w6566 := Wc (s 1) (s 1 + q) (by ring)
    have w6567 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs6568 : s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m3 m4 m5 j0 j2 j3 j5 j6 j7 j8 k7 p1 p2 p3 p5 p6 p7 p8 p0 g2 g3 g5 g6 g8 w6373 hs6374 l6510 hs6522 w6566 w6567 A6565; rcases A6565 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6565
    rcases hs6568 with hs6568 | hs6568 | hs6568 | hs6568
    ·
      have l6569 := L4 (0) (s 1 + q) (by clear * - hs6568; omega) (by clear * - m4 hs6568; omega)
      have l6570 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs6374; omega) (by clear * - hs6568; omega)
      have A6571 := loc2u (s 1 - q)
      have w6572 := Wc (s 1 - q) (s 1) (by ring)
      have w6573 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs6574 : ((s 4 - 1 * K) < s 1 - q ∧ s 1 - q < (s 5 - 1 * K)) ∨ s 1 - q = (s 6 - 1 * K) ∨ ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - hq1 m0 m1 m4 m5 j0 j2 j5 j6 j7 j8 k7 p1 p2 p5 p6 p7 p8 p0 g2 g5 g6 g8 w6373 hs6374 l6510 hs6522 hs6568 w6572 w6573 A6571; rcases A6571 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6571
      rcases hs6574 with hs6574 | hs6574 | hs6574
      ·
        have l6575 := L4 (-1) (s 1 - q) (by clear * - hs6574; omega) (by clear * - hs6574; omega)
        have l6576 := L4 (-1) (s 1 - q - 1) (by clear * - hs6574; omega) (by clear * - hs6574; omega)
        have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w6373 l6510 w6566 l6569 w6573 l6576; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w6566 l6569 w6573 l6576; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w6373 l6510 w6566 l6569 w6573 l6576; omega
        have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w6373 l6510 w6566 l6569 w6573 l6576; omega
        have e4 : v 4 = 1 := by clear * - j4 p1 p4 g4 w6372 l6509 w6573 l6576; omega
        have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w6373 l6510 w6566 l6569 w6573 l6576; omega
        have e6 : v 6 = 1 := by clear * - j0 j2 j5 j6 j7 j8 k5 k7 p1 p2 p5 p6 p7 p8 p0 g2 g6 g8 w6373 l6510 w6566 l6569 w6573 l6576; omega
        have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w6373 l6510 w6566 l6569 w6573 l6576; omega
        have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6373 l6510 w6521 l6564; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
      ·
        have l6577 := L6 (-1) (s 1 - q) (by clear * - hs6574; omega) (by clear * - m6 hs6574; omega)
        have l6578 := L5 (-1) (s 1 - q - 1) (by clear * - m5 hs6574; omega) (by clear * - hs6574; omega)
        have A6579 := loc2t (s 6 + q)
        have w6580 := Wc (s 6) (s 6 + q) (by ring)
        have w6581 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        have hs6582 : s 6 + q = (s 1 + 1 * K) := by clear * - hs6574; omega
        clear A6579
        have l6583 := L1 (1) (s 6 + q) (by clear * - hs6574; omega) (by clear * - m1 hs6574; omega)
        have l6584 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs6574; omega) (by clear * - hs6574; omega)
        have A6585 := loc2u (s 0 - q)
        have w6586 := Wc (s 0 - q) (s 0) (by ring)
        have w6587 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
        have hs6588 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) := by clear * - m0 m1 m4 m5 m6 j0 j3 j6 j7 j8 k7 p3 p6 p7 p8 p0 g3 g6 g8 hs6374 w6521 hs6522 l6564 hs6568 hs6574 w6586 w6587 A6585; rcases A6585 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A6585
        rcases hs6588 with hs6588 | hs6588
        ·
          have l6589 := L4 (-1) (s 0 - q) (by clear * - hs6588; omega) (by clear * - hs6588; omega)
          have l6590 := L4 (-1) (s 0 - q - 1) (by clear * - hs6588; omega) (by clear * - hs6588; omega)
          have e0 : v 0 = -1 := by clear * - j0 g0 w6586 w6587 l6589 l6590; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w6566 l6569 w6586 l6589; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6586 w6587 l6589 l6590; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6586 w6587 l6589 l6590; omega
          have e4 : v 4 = 1 := by clear * - j4 p4 g4 w6372 l6509 w6586 l6589; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6586 w6587 l6589 l6590; omega
          have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 k7 p1 p6 p7 p8 p0 g6 g8 w6573 l6578 w6586 w6587 l6589 l6590; omega
          have e7 : v 7 = -1 := by clear * - j0 k7 g7 w6586 w6587 l6589 l6590; omega
          have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6373 l6510 w6521 l6564; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
        ·
          have l6591 := L5 (-1) (s 0 - q) (by clear * - hs6588; omega) (by clear * - m5 hs6588; omega)
          have l6592 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs6588; omega) (by clear * - hs6588; omega)
          have A6593 := loc2t (s 5 + q)
          have w6594 := Wc (s 5) (s 5 + q) (by ring)
          have w6595 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
          have hs6596 : s 5 + q = (s 0 + 1 * K) := by clear * - hs6588; omega
          clear A6593
          have l6597 := L0 (1) (s 5 + q) (by clear * - hs6588; omega) (by clear * - m5 hs6574; omega)
          have l6598 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs6588; omega) (by clear * - hs6588; omega)
          have A6599 := loc2u (s 4 - q)
          have w6600 := Wc (s 4 - q) (s 4) (by ring)
          have w6601 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
          have hs6602 : s 4 - q = (s 1 + 0 * K) := by clear * - hs6568; omega
          clear A6599
          have l6603 := L1 (0) (s 4 - q) (by clear * - hs6568; omega) (by clear * - m1 hs6568; omega)
          have l6604 := L0 (0) (s 4 - q - 1) (by clear * - m3 hs6374; omega) (by clear * - hs6568; omega)
          have A6605 := loc2u (s 6 - q)
          have w6606 := Wc (s 6 - q) (s 6) (by ring)
          have w6607 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
          have hs6608 : ((s 2 + 0 * K) < s 6 - q ∧ s 6 - q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m4 m6 j0 j2 j3 j6 j7 j8 k7 p1 p2 p3 p6 p7 p8 p0 g2 g3 g6 g8 w6373 hs6374 l6510 hs6522 hs6568 w6573 hs6574 l6578 hs6588 w6606 w6607 A6605; rcases A6605 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          clear A6605
          have l6609 := L2 (0) (s 6 - q) (by clear * - hs6608; omega) (by clear * - hs6608; omega)
          have l6610 := L2 (0) (s 6 - q - 1) (by clear * - hs6608; omega) (by clear * - hs6608; omega)
          have A6611 := loc2t (s 3 + q)
          have w6612 := Wc (s 3) (s 3 + q) (by ring)
          have w6613 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
          have hs6614 : s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m6 j2 j3 j8 p2 p3 g2 g3 g8 hs6374 w6521 hs6522 l6564 hs6568 w6572 hs6574 l6577 hs6588 hs6608 w6612 A6611; rcases A6611 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          clear A6611
          rcases hs6614 with hs6614 | hs6614
          ·
            have l6615 := L7 (0) (s 3 + q) (by clear * - hs6614; omega) (by clear * - m7 hs6614; omega)
            have l6616 := L6 (0) (s 3 + q - 1) (by clear * - hs6608; omega) (by clear * - hs6614; omega)
            rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p6 g0 w6373 l6510 w6573 l6578 w6607 l6610; omega) with h6617 | h6617
            ·
              rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j4 p4 p8 g4 w6373 l6510 w6521 l6564 w6587 l6592 w6612 l6615; omega) with h6618 | h6618
              ·
                have e0 : v 0 = -2 := by clear * - h6617; omega
                have e1 : v 1 = 2 := by clear * - j0 j1 j2 p1 p2 p6 g2 w6373 l6510 w6572 w6573 l6577 l6578 w6606 w6607 l6609 l6610 h6617; omega
                have e2 : v 2 = -1 := by clear * - j2 p2 g2 w6572 l6577 w6606 l6609; omega
                have e3 : v 3 = -1 := by clear * - j3 p3 p8 g3 w6521 l6564 w6612 l6615; omega
                have e4 : v 4 = 1 := by clear * - h6618; omega
                have e5 : v 5 = -1 := by clear * - j0 j4 j5 p4 p5 p6 g5 w6372 w6373 l6509 l6510 w6607 l6610 h6617 h6618; omega
                have e6 : v 6 = 1 := by clear * - j6 g6 w6606 w6607 l6609 l6610; omega
                have e7 : v 7 = -1 := by clear * - j7 p7 p8 g7 w6521 l6564 w6606 l6609; omega
                have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6373 l6510 w6521 l6564; omega
                rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T4
              ·
                have e0 : v 0 = -2 := by clear * - h6617; omega
                have e1 : v 1 = 2 := by clear * - j0 j1 j2 p1 p2 p8 g2 w6372 w6373 l6509 l6510 w6521 l6564 w6572 l6577 w6606 l6609 w6612 l6615 h6617; omega
                have e2 : v 2 = -1 := by clear * - j2 p2 g2 w6572 l6577 w6606 l6609; omega
                have e3 : v 3 = -1 := by clear * - j3 p3 p8 g3 w6521 l6564 w6612 l6615; omega
                have e4 : v 4 = 2 := by clear * - h6618; omega
                have e5 : v 5 = -2 := by clear * - j0 j4 j5 k5 p1 p4 p5 p8 w6373 l6510 w6521 l6564 w6573 l6578 w6612 l6615 h6617 h6618; omega
                have e6 : v 6 = 1 := by clear * - j4 j5 j6 k5 p4 p5 p6 p8 g6 w6521 l6564 w6606 l6609 w6612 l6615 h6617 h6618; omega
                have e7 : v 7 = -1 := by clear * - j7 p7 p8 g7 w6521 l6564 w6606 l6609; omega
                have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6373 l6510 w6521 l6564; omega
                rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T5
            ·
              have e0 : v 0 = -1 := by clear * - h6617; omega
              have e1 : v 1 = 1 := by clear * - j0 j1 j8 p1 p0 g1 g8 w6521 l6564 w6572 l6577 w6606 l6609 h6617; omega
              have e2 : v 2 = -1 := by clear * - k2 g2 h6617; omega
              have e3 : v 3 = -1 := by clear * - k3 g3 h6617; omega
              have e4 : v 4 = 1 := by clear * - j3 j4 j5 j6 k3 k5 p3 p4 p5 p6 g4 g6 w6606 l6609 h6617; omega
              have e5 : v 5 = -1 := by clear * - k5 g5 h6617; omega
              have e6 : v 6 = 1 := by clear * - j6 g6 w6606 w6607 l6609 l6610; omega
              have e7 : v 7 = -1 := by clear * - k7 g7 h6617; omega
              have e8 : v 8 = 1 := by clear * - j0 j1 j2 j8 k2 p1 p2 p0 g1 g8 w6521 l6564 h6617; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
          ·
            have l6619 := L7 (0) (s 3 + q) (by clear * - hs6614; omega) (by clear * - hs6614; omega)
            have l6620 := L7 (0) (s 3 + q - 1) (by clear * - hs6614; omega) (by clear * - hs6614; omega)
            rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p6 g0 w6373 l6510 w6573 l6578 w6607 l6610; omega) with h6621 | h6621
            ·
              rcases (show v 4 = 1 ∨ v 4 = 2 from by clear * - j4 p4 p8 g4 w6373 l6510 w6521 l6564 w6587 l6592 w6612 l6619; omega) with h6622 | h6622
              ·
                have e0 : v 0 = -2 := by clear * - h6621; omega
                have e1 : v 1 = 2 := by clear * - j0 j1 j2 p1 p2 p6 g2 w6373 l6510 w6572 w6573 l6577 l6578 w6606 w6607 l6609 l6610 h6621; omega
                have e2 : v 2 = -1 := by clear * - j2 p2 g2 w6572 l6577 w6606 l6609; omega
                have e3 : v 3 = -1 := by clear * - j3 p3 p8 g3 w6521 l6564 w6612 l6619; omega
                have e4 : v 4 = 1 := by clear * - h6622; omega
                have e5 : v 5 = -1 := by clear * - j0 j4 j5 p4 p5 p6 g5 w6372 w6373 l6509 l6510 w6607 l6610 h6621 h6622; omega
                have e6 : v 6 = 1 := by clear * - j6 g6 w6606 w6607 l6609 l6610; omega
                have e7 : v 7 = -1 := by clear * - j7 p7 p8 g7 w6521 l6564 w6606 l6609; omega
                have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6373 l6510 w6521 l6564; omega
                rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T4
              ·
                have e0 : v 0 = -2 := by clear * - h6621; omega
                have e1 : v 1 = 2 := by clear * - j0 j1 j2 p1 p2 p8 g2 w6372 w6373 l6509 l6510 w6521 l6564 w6572 l6577 w6606 l6609 w6612 l6619 h6621; omega
                have e2 : v 2 = -1 := by clear * - j2 p2 g2 w6572 l6577 w6606 l6609; omega
                have e3 : v 3 = -1 := by clear * - j3 p3 p8 g3 w6521 l6564 w6612 l6619; omega
                have e4 : v 4 = 2 := by clear * - h6622; omega
                have e5 : v 5 = -2 := by clear * - j0 j4 j5 k5 p1 p4 p5 p8 w6373 l6510 w6521 l6564 w6573 l6578 w6612 l6619 h6621 h6622; omega
                have e6 : v 6 = 1 := by clear * - j4 j5 j6 k5 p4 p5 p6 p8 g6 w6521 l6564 w6606 l6609 w6612 l6619 h6621 h6622; omega
                have e7 : v 7 = -1 := by clear * - j7 p7 p8 g7 w6521 l6564 w6606 l6609; omega
                have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6373 l6510 w6521 l6564; omega
                rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T5
            ·
              have e0 : v 0 = -1 := by clear * - h6621; omega
              have e1 : v 1 = 1 := by clear * - j0 j1 j8 p1 p0 g1 g8 w6521 l6564 w6572 l6577 w6606 l6609 h6621; omega
              have e2 : v 2 = -1 := by clear * - k2 g2 h6621; omega
              have e3 : v 3 = -1 := by clear * - k3 g3 h6621; omega
              have e4 : v 4 = 1 := by clear * - j3 j4 j5 j6 k3 k5 p3 p4 p5 p6 g4 g6 w6606 l6609 h6621; omega
              have e5 : v 5 = -1 := by clear * - k5 g5 h6621; omega
              have e6 : v 6 = 1 := by clear * - j6 g6 w6606 w6607 l6609 l6610; omega
              have e7 : v 7 = -1 := by clear * - k7 g7 h6621; omega
              have e8 : v 8 = 1 := by clear * - j0 j1 j2 j8 k2 p1 p2 p0 g1 g8 w6521 l6564 h6621; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
      ·
        have l6623 := L6 (-1) (s 1 - q) (by clear * - hs6574; omega) (by clear * - hs6574; omega)
        have l6624 := L6 (-1) (s 1 - q - 1) (by clear * - hs6574; omega) (by clear * - hs6574; omega)
        have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w6373 l6510 w6572 w6573 l6623 l6624; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w6572 w6573 l6623 l6624; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w6373 l6510 w6572 w6573 l6623 l6624; omega
        have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w6373 l6510 w6572 w6573 l6623 l6624; omega
        have e4 : v 4 = 1 := by clear * - j0 j2 j4 j5 j6 k5 p1 p2 p4 p5 p6 g2 g4 g6 w6372 w6373 l6509 l6510 w6572 w6573 l6623 l6624; omega
        have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w6373 l6510 w6572 w6573 l6623 l6624; omega
        have e6 : v 6 = 1 := by clear * - j0 j2 j5 j6 k5 p1 p2 p5 p6 g2 g6 w6373 l6510 w6566 l6569 w6573 l6624; omega
        have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w6373 l6510 w6572 w6573 l6623 l6624; omega
        have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6373 l6510 w6521 l6564; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
    ·
      have l6625 := L4 (0) (s 1 + q) (by clear * - hs6568; omega) (by clear * - hs6568; omega)
      have l6626 := L4 (0) (s 1 + q - 1) (by clear * - hs6568; omega) (by clear * - hs6568; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w6373 l6510 w6566 w6567 l6625 l6626; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w6566 w6567 l6625 l6626; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w6373 l6510 w6566 w6567 l6625 l6626; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w6373 l6510 w6566 w6567 l6625 l6626; omega
      have e4 : v 4 = 1 := by clear * - j4 p1 p4 g4 w6372 l6509 w6567 l6626; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w6373 l6510 w6566 w6567 l6625 l6626; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j5 j6 j7 j8 k5 k7 p1 p2 p5 p6 p7 p8 p0 g2 g6 g8 w6373 l6510 w6566 w6567 l6625 l6626; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w6373 l6510 w6566 w6567 l6625 l6626; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6373 l6510 w6521 l6564; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
    ·
      have l6627 := L6 (0) (s 1 + q) (by clear * - hs6568; omega) (by clear * - m6 hs6568; omega)
      have l6628 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs6568; omega) (by clear * - hs6568; omega)
      have A6629 := loc2u (s 1 - q)
      have w6630 := Wc (s 1 - q) (s 1) (by ring)
      have w6631 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs6632 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - hq1 m0 m1 m3 m4 m5 m8 hlast j2 j8 p2 p8 p0 g2 g8 w6373 l6510 hs6522 hs6568 w6630 A6629; rcases A6629 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6629
      have l6633 := L6 (-1) (s 1 - q) (by clear * - hs6632; omega) (by clear * - hs6632; omega)
      have l6634 := L6 (-1) (s 1 - q - 1) (by clear * - hs6632; omega) (by clear * - hs6632; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w6373 l6510 w6566 l6627 w6631 l6634; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w6566 l6627 w6631 l6634; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w6373 l6510 w6566 l6627 w6631 l6634; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w6373 l6510 w6566 l6627 w6631 l6634; omega
      have e4 : v 4 = 1 := by clear * - j0 j2 j4 j5 j6 k5 p1 p2 p4 p5 p6 g2 g4 g6 w6372 w6373 l6509 l6510 w6566 l6627 w6631 l6634; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w6373 l6510 w6566 l6627 w6631 l6634; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 g6 w6567 l6628 w6631 l6634; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w6373 l6510 w6566 l6627 w6631 l6634; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6373 l6510 w6521 l6564; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
    ·
      have l6635 := L6 (0) (s 1 + q) (by clear * - hs6568; omega) (by clear * - hs6568; omega)
      have l6636 := L6 (0) (s 1 + q - 1) (by clear * - hs6568; omega) (by clear * - hs6568; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w6373 l6510 w6566 w6567 l6635 l6636; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w6566 w6567 l6635 l6636; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w6373 l6510 w6566 w6567 l6635 l6636; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w6373 l6510 w6566 w6567 l6635 l6636; omega
      have e4 : v 4 = 1 := by clear * - j0 j2 j4 j5 j6 k5 p1 p2 p4 p5 p6 g2 g4 g6 w6372 w6373 l6509 l6510 w6566 w6567 l6635 l6636; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w6373 l6510 w6566 w6567 l6635 l6636; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j4 j5 j6 k5 p1 p2 p4 p5 p6 g2 g4 g6 w6372 w6373 l6509 l6510 w6566 w6567 l6635 l6636; omega
      have e7 : v 7 = -1 := by clear * - j0 j2 k7 p1 p2 g2 g7 w6373 l6510 w6566 w6567 l6635 l6636; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w6373 l6510 w6521 l6564; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23

theorem sub6511 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs6374 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w6372 := Wc (s 0) (s 0 + q) (by ring)
  have w6373 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l6509 := L3 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - m3 hs6374; omega)
  have l6510 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs6374; omega) (by clear * - hs6374; omega)
  have A6512 := loc2u (s 3 - q)
  have w6513 := Wc (s 3 - q) (s 3) (by ring)
  have w6514 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs6515 : s 3 - q = (s 0 + 0 * K) := by clear * - hs6374; omega
  clear A6512
  have l6516 := L0 (0) (s 3 - q) (by clear * - hs6374; omega) (by clear * - m0 hs6374; omega)
  have l6517 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs6374; omega) (by clear * - hs6374; omega)
  exact sub6518 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs6374 hs6515

theorem sub6370 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A6371 := loc2t (s 0 + q)
  have w6372 := Wc (s 0) (s 0 + q) (by ring)
  have w6373 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs6374 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j4 j5 j6 j7 j8 k5 k7 p1 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6372 w6373 A6371; rcases A6371 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A6371
  rcases hs6374 with hs6374 | hs6374 | hs6374 | hs6374 | hs6374 | hs6374 | hs6374 | hs6374 | hs6374
  ·
    have l6375 := L0 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - hs6374; omega)
    have l6376 := L0 (0) (s 0 + q - 1) (by clear * - hs6374; omega) (by clear * - hs6374; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6373 l6376; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6373 l6376; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6373 l6376; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6373 l6376; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6373 l6376; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6373 l6376; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6373 l6376; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w6373 l6376; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6373 l6376; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
  ·
    have l6377 := L2 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - m2 hs6374; omega)
    have l6378 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs6374; omega) (by clear * - hs6374; omega)
    exact sub6379 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs6374
  ·
    have l6507 := L2 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - hs6374; omega)
    have l6508 := L2 (0) (s 0 + q - 1) (by clear * - hs6374; omega) (by clear * - hs6374; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6372 w6373 l6507 l6508; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w6372 w6373 l6507 l6508; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6372 w6373 l6507 l6508; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6372 w6373 l6507 l6508; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w6372 w6373 l6507 l6508; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6372 w6373 l6507 l6508; omega
    have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w6372 w6373 l6507 l6508; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w6372 w6373 l6507 l6508; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k7 p3 p4 p5 p6 p7 p8 p0 g4 g6 g8 w6372 w6373 l6507 l6508; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
  ·
    have l6509 := L3 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - m3 hs6374; omega)
    have l6510 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs6374; omega) (by clear * - hs6374; omega)
    exact sub6511 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs6374
  ·
    have l6637 := L4 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - hs6374; omega)
    have l6638 := L4 (0) (s 0 + q - 1) (by clear * - hs6374; omega) (by clear * - hs6374; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6372 w6373 l6637 l6638; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w6372 w6373 l6637 l6638; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6372 w6373 l6637 l6638; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6372 w6373 l6637 l6638; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w6372 w6373 l6637 l6638; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6372 w6373 l6637 l6638; omega
    have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w6372 w6373 l6637 l6638; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w6372 w6373 l6637 l6638; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w6372 w6373 l6637 l6638; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
  ·
    have l6639 := L5 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - m5 hs6374; omega)
    have l6640 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs6374; omega) (by clear * - hs6374; omega)
    have A6641 := loc2u (s 0 - q)
    have w6642 := Wc (s 0 - q) (s 0) (by ring)
    have w6643 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs6644 : ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 hs6374 w6642 w6643 A6641; rcases A6641 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6641
    rcases hs6644 with hs6644 | hs6644 | hs6644
    ·
      have l6645 := L6 (-1) (s 0 - q) (by clear * - hs6644; omega) (by clear * - hs6644; omega)
      have l6646 := L6 (-1) (s 0 - q - 1) (by clear * - hs6644; omega) (by clear * - hs6644; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w6642 w6643 l6645 l6646; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w6642 w6643 l6645 l6646; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6642 w6643 l6645 l6646; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6642 w6643 l6645 l6646; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w6642 w6643 l6645 l6646; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6642 w6643 l6645 l6646; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 g6 w6372 l6639 w6642 l6645; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w6642 w6643 l6645 l6646; omega
      have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w6642 w6643 l6645 l6646; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
    ·
      have l6647 := L7 (-1) (s 0 - q) (by clear * - hs6644; omega) (by clear * - m7 hs6644; omega)
      have l6648 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs6644; omega) (by clear * - hs6644; omega)
      have A6649 := loc2t (s 5 + q)
      have w6650 := Wc (s 5) (s 5 + q) (by ring)
      have w6651 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs6652 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w6372 hs6374 l6639 hs6644 w6650 A6649; rcases A6649 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6649
      have l6653 := L7 (0) (s 5 + q) (by clear * - hs6652; omega) (by clear * - hs6652; omega)
      have l6654 := L7 (0) (s 5 + q - 1) (by clear * - hs6652; omega) (by clear * - hs6652; omega)
      have A6655 := loc2t (s 7 + q)
      have w6656 := Wc (s 7) (s 7 + q) (by ring)
      have w6657 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs6658 : s 7 + q = (s 0 + 1 * K) := by clear * - hs6644; omega
      clear A6655
      have l6659 := L0 (1) (s 7 + q) (by clear * - hs6644; omega) (by clear * - m0 hs6644; omega)
      have l6660 := L8 (0) (s 7 + q - 1) (by clear * - m8 hlast hs6644; omega) (by clear * - hs6644; omega)
      have A6661 := loc2u (s 3 - q)
      have w6662 := Wc (s 3 - q) (s 3) (by ring)
      have w6663 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs6664 : ((s 7 - 1 * K) < s 3 - q ∧ s 3 - q < (s 8 - 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j4 j8 p4 p5 p8 g4 g8 hs6374 hs6644 w6651 hs6652 l6654 w6662 A6661; rcases A6661 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6661
      have l6665 := L7 (-1) (s 3 - q) (by clear * - hs6664; omega) (by clear * - hs6664; omega)
      have l6666 := L7 (-1) (s 3 - q - 1) (by clear * - hs6664; omega) (by clear * - hs6664; omega)
      have A6667 := loc2t (s 1 + q)
      have w6668 := Wc (s 1) (s 1 + q) (by ring)
      have w6669 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs6670 : s 1 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m4 m5 m6 m8 hlast j2 j3 j5 p2 p3 p5 g2 g3 g5 hs6374 hs6644 w6651 l6654 w6662 hs6664 l6665 w6668 A6667; rcases A6667 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6667
      rcases hs6670 with hs6670 | hs6670
      ·
        have l6671 := L6 (0) (s 1 + q) (by clear * - hs6670; omega) (by clear * - m6 hs6670; omega)
        have l6672 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs6374; omega) (by clear * - hs6670; omega)
        have A6673 := loc2t (s 2 + q)
        have w6674 := Wc (s 2) (s 2 + q) (by ring)
        have w6675 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
        have hs6676 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m6 m8 hlast j2 j3 p3 g2 g3 hs6374 hs6652 w6662 l6665 hs6670 w6675 A6673; rcases A6673 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A6673
        rcases hs6676 with hs6676 | hs6676
        ·
          have l6677 := L6 (0) (s 2 + q) (by clear * - hs6676; omega) (by clear * - hs6676; omega)
          have l6678 := L6 (0) (s 2 + q - 1) (by clear * - hs6676; omega) (by clear * - hs6676; omega)
          rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p5 g0 w6373 l6640 w6642 l6647 w6651 l6654; omega) with h6679 | h6679
          ·
            have e0 : v 0 = -2 := by clear * - h6679; omega
            have e1 : v 1 = 2 := by clear * - j0 j1 j2 p1 p2 p3 g2 w6642 w6643 l6647 l6648 w6663 l6666 w6668 l6671 w6674 l6677 h6679; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 g2 w6668 l6671 w6674 l6677; omega
            have e3 : v 3 = -1 := by clear * - j3 g3 w6662 w6663 l6665 l6666; omega
            have e4 : v 4 = 1 := by clear * - j4 p4 p5 g4 w6651 l6654 w6662 l6665; omega
            have e5 : v 5 = -1 := by clear * - j5 g5 w6650 w6651 l6653 l6654; omega
            have e6 : v 6 = 1 := by clear * - j6 p3 p6 g6 w6650 l6653 w6663 l6666 w6674 l6677; omega
            have e7 : v 7 = -1 := by clear * - j7 p3 p7 g7 w6663 l6666 w6674 l6677; omega
            have e8 : v 8 = 1 := by clear * - j8 p5 p8 p0 g8 w6373 l6640 w6651 l6654; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T4
          ·
            have e0 : v 0 = -1 := by clear * - h6679; omega
            have e1 : v 1 = 1 := by clear * - j0 j1 j8 p1 p3 p8 p0 g1 g8 w6663 l6666 w6668 l6671 w6674 l6677 h6679; omega
            have e2 : v 2 = -1 := by clear * - k2 g2 h6679; omega
            have e3 : v 3 = -1 := by clear * - k3 g3 h6679; omega
            have e4 : v 4 = 1 := by clear * - j4 p4 p5 g4 w6651 l6654 w6662 l6665; omega
            have e5 : v 5 = -1 := by clear * - k5 g5 h6679; omega
            have e6 : v 6 = 1 := by clear * - j6 p3 p6 g6 w6650 l6653 w6663 l6666 w6674 l6677; omega
            have e7 : v 7 = -1 := by clear * - k7 g7 h6679; omega
            have e8 : v 8 = 1 := by clear * - j0 j5 j8 p8 p0 g5 g8 w6372 l6639 w6651 l6654 h6679; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
        ·
          have l6680 := L7 (0) (s 2 + q) (by clear * - hs6676; omega) (by clear * - m2 m3 m4 hs6652; omega)
          have l6681 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs6670; omega) (by clear * - hs6676; omega)
          have A6682 := loc2t (s 3 + q)
          have w6683 := Wc (s 3) (s 3 + q) (by ring)
          have w6684 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
          have hs6685 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m2 hs6664 hs6676; omega
          clear A6682
          have l6686 := L7 (0) (s 3 + q) (by clear * - hs6685; omega) (by clear * - hs6685; omega)
          have l6687 := L7 (0) (s 3 + q - 1) (by clear * - hs6685; omega) (by clear * - hs6685; omega)
          have A6688 := loc2t (s 4 + q)
          have w6689 := Wc (s 4) (s 4 + q) (by ring)
          have w6690 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
          have hs6691 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m2 m3 m4 hs6652 hs6676; omega
          clear A6688
          have l6692 := L7 (0) (s 4 + q) (by clear * - hs6691; omega) (by clear * - hs6691; omega)
          have l6693 := L7 (0) (s 4 + q - 1) (by clear * - hs6691; omega) (by clear * - hs6691; omega)
          have A6694 := loc2t (s 6 + q)
          have w6695 := Wc (s 6) (s 6 + q) (by ring)
          have w6696 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
          have hs6697 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 8 + 0 * K) := by clear * - m0 m3 m4 m6 j5 j8 p6 p8 g5 g8 hs6374 hs6644 w6651 l6654 hs6670 hs6676 hs6685 w6696 A6694; rcases A6694 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          clear A6694
          rcases hs6697 with hs6697 | hs6697
          ·
            have l6698 := L7 (0) (s 6 + q) (by clear * - hs6697; omega) (by clear * - hs6697; omega)
            have l6699 := L7 (0) (s 6 + q - 1) (by clear * - hs6697; omega) (by clear * - hs6697; omega)
            rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p5 g0 w6373 l6640 w6642 l6647 w6651 l6654; omega) with h6700 | h6700
            ·
              have e0 : v 0 = -2 := by clear * - h6700; omega
              have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p5 g2 g3 w6373 l6640 w6642 l6647 w6651 l6654 w6662 l6665 w6668 l6671 w6695 l6698 h6700; omega
              have e2 : v 2 = -1 := by clear * - j2 j3 p2 p3 g2 g3 w6662 l6665 w6668 l6671 w6695 l6698; omega
              have e3 : v 3 = -1 := by clear * - j3 g3 w6662 w6663 l6665 l6666; omega
              have e4 : v 4 = 1 := by clear * - j4 p4 p5 g4 w6651 l6654 w6662 l6665; omega
              have e5 : v 5 = -1 := by clear * - j5 g5 w6650 w6651 l6653 l6654; omega
              have e6 : v 6 = 1 := by clear * - j6 p6 g6 w6650 l6653 w6695 l6698; omega
              have e7 : v 7 = -1 := by clear * - j7 p7 g7 w6695 l6698; omega
              have e8 : v 8 = 1 := by clear * - j8 p5 p8 p0 g8 w6373 l6640 w6651 l6654; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T4
            ·
              have e0 : v 0 = -1 := by clear * - h6700; omega
              have e1 : v 1 = 1 := by clear * - j0 j1 j2 j8 k2 p1 p2 p3 p8 p0 g1 g8 w6663 l6666 h6700; omega
              have e2 : v 2 = -1 := by clear * - k2 g2 h6700; omega
              have e3 : v 3 = -1 := by clear * - k3 g3 h6700; omega
              have e4 : v 4 = 1 := by clear * - j4 p4 p5 g4 w6651 l6654 w6662 l6665; omega
              have e5 : v 5 = -1 := by clear * - k5 g5 h6700; omega
              have e6 : v 6 = 1 := by clear * - j6 p6 g6 w6650 l6653 w6695 l6698; omega
              have e7 : v 7 = -1 := by clear * - k7 g7 h6700; omega
              have e8 : v 8 = 1 := by clear * - j0 j8 p8 p0 g8 w6642 l6647 h6700; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
          ·
            have l6701 := L8 (0) (s 6 + q) (by clear * - hs6697; omega) (by clear * - m6 hs6658; omega)
            have l6702 := L7 (0) (s 6 + q - 1) (by clear * - m3 m4 m5 hs6685; omega) (by clear * - hs6697; omega)
            have A6703 := loc2u (s 1 - q)
            have w6704 := Wc (s 1 - q) (s 1) (by ring)
            have w6705 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
            exfalso; (clear * - m0 m1 m2 m4 m8 hlast j2 j3 p2 p3 p5 g2 g3 hs6374 w6651 hs6652 l6654 hs6658 w6662 hs6664 l6665 hs6670 w6704 A6703; rcases A6703 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
      ·
        have l6706 := L6 (0) (s 1 + q) (by clear * - hs6670; omega) (by clear * - hs6670; omega)
        have l6707 := L6 (0) (s 1 + q - 1) (by clear * - hs6670; omega) (by clear * - hs6670; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w6643 l6648 w6669 l6707; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w6668 w6669 l6706 l6707; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w6643 l6648 w6669 l6707; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w6643 l6648 w6669 l6707; omega
        have e4 : v 4 = 1 := by clear * - j4 p4 p5 g4 w6651 l6654 w6662 l6665; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w6643 l6648 w6669 l6707; omega
        have e6 : v 6 = 1 := by clear * - j6 p1 p6 g6 w6372 l6639 w6669 l6707; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w6643 l6648 w6669 l6707; omega
        have e8 : v 8 = 1 := by clear * - j8 p5 p8 p0 g8 w6373 l6640 w6651 l6654; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
    ·
      have l6708 := L8 (-1) (s 0 - q) (by clear * - hs6644; omega) (by clear * - hs6644; omega)
      have l6709 := L8 (-1) (s 0 - q - 1) (by clear * - hs6644; omega) (by clear * - hs6644; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6642 l6708; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6642 l6708; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6642 l6708; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6642 l6708; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6642 l6708; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6642 l6708; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w6372 l6639 w6642 l6708; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w6642 l6708; omega
      have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w6372 l6639 w6642 l6708; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
  ·
    have l6710 := L6 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - hs6374; omega)
    have l6711 := L6 (0) (s 0 + q - 1) (by clear * - hs6374; omega) (by clear * - hs6374; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6372 w6373 l6710 l6711; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w6372 w6373 l6710 l6711; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6372 w6373 l6710 l6711; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6372 w6373 l6710 l6711; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w6372 w6373 l6710 l6711; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6372 w6373 l6710 l6711; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w6372 w6373 l6710 l6711; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w6372 w6373 l6710 l6711; omega
    have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w6372 w6373 l6710 l6711; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
  ·
    have l6712 := L7 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - m7 hs6374; omega)
    have l6713 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs6374; omega) (by clear * - hs6374; omega)
    have A6714 := loc2t (s 7 + q)
    have w6715 := Wc (s 7) (s 7 + q) (by ring)
    have w6716 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs6717 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j8 p8 g8 hs6374 w6715 A6714; rcases A6714 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6714
    have l6718 := L7 (0) (s 7 + q) (by clear * - hs6717; omega) (by clear * - hs6717; omega)
    have l6719 := L7 (0) (s 7 + q - 1) (by clear * - hs6717; omega) (by clear * - hs6717; omega)
    have A6720 := loc2t (s 1 + q)
    have w6721 := Wc (s 1) (s 1 + q) (by ring)
    have w6722 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs6723 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 hs6374 hs6717; omega
    clear A6720
    have l6724 := L7 (0) (s 1 + q) (by clear * - hs6723; omega) (by clear * - hs6723; omega)
    have l6725 := L7 (0) (s 1 + q - 1) (by clear * - hs6723; omega) (by clear * - hs6723; omega)
    have A6726 := loc2t (s 2 + q)
    have w6727 := Wc (s 2) (s 2 + q) (by ring)
    have w6728 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs6729 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 hs6717 hs6723; omega
    clear A6726
    have l6730 := L7 (0) (s 2 + q) (by clear * - hs6729; omega) (by clear * - hs6729; omega)
    have l6731 := L7 (0) (s 2 + q - 1) (by clear * - hs6729; omega) (by clear * - hs6729; omega)
    have A6732 := loc2t (s 3 + q)
    have w6733 := Wc (s 3) (s 3 + q) (by ring)
    have w6734 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j2 j3 p2 p3 g2 g3 hs6717 w6721 hs6723 l6724 w6733 A6732; rcases A6732 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6735 := L8 (0) (s 0 + q) (by clear * - hs6374; omega) (by clear * - hs6374; omega)
    have l6736 := L8 (0) (s 0 + q - 1) (by clear * - hs6374; omega) (by clear * - hs6374; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6372 l6735; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6372 l6735; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6372 l6735; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6372 l6735; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6372 l6735; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6372 l6735; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6372 l6735; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w6372 l6735; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g8 w6372 l6735; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T23
theorem sub6777 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (hs6741 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w6739 := Wc (s 0) (s 0 + q) (by ring)
  have w6740 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l6775 := L3 (0) (s 0 + q) (by clear * - hs6741; omega) (by clear * - m3 hs6741; omega)
  have l6776 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs6741; omega) (by clear * - hs6741; omega)
  have A6778 := loc2u (s 0 - q)
  have w6779 := Wc (s 0 - q) (s 0) (by ring)
  have w6780 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs6781 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j4 j5 j6 j7 j8 k5 k8 p4 p5 p6 p7 p8 p0 g4 g6 g7 g8 hs6741 w6779 w6780 A6778; rcases A6778 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A6778
  rcases hs6781 with hs6781 | hs6781 | hs6781 | hs6781 | hs6781
  ·
    have l6782 := L4 (-1) (s 0 - q) (by clear * - hs6781; omega) (by clear * - hs6781; omega)
    have l6783 := L4 (-1) (s 0 - q - 1) (by clear * - hs6781; omega) (by clear * - hs6781; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6779 w6780 l6782 l6783; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w6779 w6780 l6782 l6783; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6779 w6780 l6782 l6783; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6779 w6780 l6782 l6783; omega
    have e4 : v 4 = 1 := by clear * - j4 p4 g4 w6739 l6775 w6779 l6782; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6779 w6780 l6782 l6783; omega
    have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w6779 w6780 l6782 l6783; omega
    have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w6779 w6780 l6782 l6783; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w6779 w6780 l6782 l6783; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
  ·
    have l6784 := L5 (-1) (s 0 - q) (by clear * - hs6781; omega) (by clear * - m5 hs6781; omega)
    have l6785 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs6781; omega) (by clear * - hs6781; omega)
    have A6786 := loc2t (s 5 + q)
    have w6787 := Wc (s 5) (s 5 + q) (by ring)
    have w6788 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs6789 : s 5 + q = (s 0 + 1 * K) := by clear * - hs6781; omega
    clear A6786
    have l6790 := L0 (1) (s 5 + q) (by clear * - hs6781; omega) (by clear * - m0 hs6781; omega)
    have l6791 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs6781; omega) (by clear * - hs6789; omega)
    have A6792 := loc2u (s 3 - q)
    have w6793 := Wc (s 3 - q) (s 3) (by ring)
    have w6794 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs6795 : s 3 - q = (s 0 + 0 * K) := by clear * - hs6741; omega
    clear A6792
    have l6796 := L0 (0) (s 3 - q) (by clear * - hs6741; omega) (by clear * - m0 hs6741; omega)
    have l6797 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs6741; omega) (by clear * - hs6741; omega)
    have A6798 := loc2t (s 3 + q)
    have w6799 := Wc (s 3) (s 3 + q) (by ring)
    have w6800 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs6801 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j3 j4 j5 j6 j7 j8 k5 k8 p4 p5 p6 p7 p8 p0 g3 g4 g6 g7 w6739 hs6741 l6775 hs6781 w6788 l6791 w6799 w6800 A6798; rcases A6798 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6798
    rcases hs6801 with hs6801 | hs6801
    ·
      have l6802 := L5 (0) (s 3 + q) (by clear * - hs6801; omega) (by clear * - hs6801; omega)
      have l6803 := L5 (0) (s 3 + q - 1) (by clear * - hs6801; omega) (by clear * - hs6801; omega)
      have A6804 := loc2t (s 1 + q)
      have w6805 := Wc (s 1) (s 1 + q) (by ring)
      have w6806 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs6807 : s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m6 m7 m8 hlast j0 j2 j3 j6 j7 j8 k8 p2 p3 p6 p7 p8 p0 g2 g3 g6 g7 w6740 hs6741 l6776 w6779 l6784 hs6801 w6805 A6804; rcases A6804 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6804
      rcases hs6807 with hs6807 | hs6807
      ·
        have l6808 := L4 (0) (s 1 + q) (by clear * - hs6807; omega) (by clear * - m4 hs6807; omega)
        have l6809 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs6741; omega) (by clear * - hs6807; omega)
        have A6810 := loc2t (s 6 + q)
        have w6811 := Wc (s 6) (s 6 + q) (by ring)
        have w6812 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        have hs6813 : ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) := by clear * - hA m0 m4 m6 m7 m8 hlast j2 j3 p2 p3 p6 g2 g3 hs6741 hs6781 w6799 hs6801 l6802 hs6807 w6812 A6810; rcases A6810 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A6810
        have l6814 := L2 (1) (s 6 + q) (by clear * - hs6813; omega) (by clear * - hs6813; omega)
        have l6815 := L2 (1) (s 6 + q - 1) (by clear * - hs6813; omega) (by clear * - hs6813; omega)
        have A6816 := loc2t (s 7 + q)
        have w6817 := Wc (s 7) (s 7 + q) (by ring)
        have w6818 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        exfalso; (clear * - m0 m1 m6 m7 m8 hlast j6 j7 p3 p6 p7 g6 g7 hs6741 w6800 hs6801 l6803 hs6807 hs6813 w6817 A6816; rcases A6816 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
      ·
        have l6819 := L4 (0) (s 1 + q) (by clear * - hs6807; omega) (by clear * - hs6807; omega)
        have l6820 := L4 (0) (s 1 + q - 1) (by clear * - hs6807; omega) (by clear * - hs6807; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w6780 l6785 w6806 l6820; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w6805 w6806 l6819 l6820; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w6780 l6785 w6806 l6820; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w6780 l6785 w6806 l6820; omega
        have e4 : v 4 = 1 := by clear * - j4 p1 p4 g4 w6739 l6775 w6806 l6820; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w6780 l6785 w6806 l6820; omega
        have e6 : v 6 = 1 := by clear * - j0 j2 j6 j7 j8 k8 p1 p2 p3 p6 p7 p8 p0 g2 g6 g7 w6740 l6776 w6800 l6803 w6805 w6806 l6819 l6820; omega
        have e7 : v 7 = 1 := by clear * - j0 j2 j6 j7 j8 k8 p1 p2 p6 p7 p8 p0 g2 g6 g7 w6740 l6776 w6779 l6784 w6805 w6806 l6819 l6820; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w6780 l6785 w6806 l6820; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
    ·
      have l6821 := L6 (0) (s 3 + q) (by clear * - hs6801; omega) (by clear * - hs6801; omega)
      have l6822 := L6 (0) (s 3 + q - 1) (by clear * - hs6801; omega) (by clear * - hs6801; omega)
      have A6823 := loc2t (s 1 + q)
      have w6824 := Wc (s 1) (s 1 + q) (by ring)
      have w6825 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs6826 : s 1 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m3 m7 m8 hlast j2 j3 j6 p1 p2 p3 p6 g2 g3 g6 hs6741 w6779 l6784 w6799 hs6801 l6821 w6824 w6825 A6823; rcases A6823 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6823
      have l6827 := L4 (0) (s 1 + q) (by clear * - hs6826; omega) (by clear * - m4 hs6826; omega)
      have l6828 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs6741; omega) (by clear * - hs6826; omega)
      have A6829 := loc2t (s 2 + q)
      have w6830 := Wc (s 2) (s 2 + q) (by ring)
      have w6831 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs6832 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m7 m8 hlast j2 j3 j6 p3 p6 g2 g3 g6 hs6741 w6799 hs6801 l6821 hs6826 w6830 w6831 A6829; rcases A6829 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6829
      have l6833 := L4 (0) (s 2 + q) (by clear * - hs6832; omega) (by clear * - hs6832; omega)
      have l6834 := L4 (0) (s 2 + q - 1) (by clear * - hs6832; omega) (by clear * - hs6832; omega)
      have A6835 := loc2t (s 4 + q)
      have w6836 := Wc (s 4) (s 4 + q) (by ring)
      have w6837 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs6838 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m3 m5 m7 j0 j2 j3 j5 j6 j8 k5 p1 p2 p3 p4 p5 p6 p8 p0 g2 g3 g6 g8 hs6781 w6799 hs6801 l6821 w6824 w6825 l6827 l6828 hs6832 w6836 w6837 A6835; rcases A6835 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6835
      have l6839 := L6 (0) (s 4 + q) (by clear * - hs6838; omega) (by clear * - hs6838; omega)
      have l6840 := L6 (0) (s 4 + q - 1) (by clear * - hs6838; omega) (by clear * - hs6838; omega)
      have A6841 := loc2t (s 6 + q)
      have w6842 := Wc (s 6) (s 6 + q) (by ring)
      have w6843 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs6844 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m7 m8 hlast j2 j3 j6 p2 p3 g2 g3 g6 hs6741 hs6781 w6799 hs6801 l6821 hs6838 w6842 w6843 A6841; rcases A6841 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6841
      have l6845 := L0 (1) (s 6 + q) (by clear * - hs6844; omega) (by clear * - hs6844; omega)
      have l6846 := L0 (1) (s 6 + q - 1) (by clear * - hs6844; omega) (by clear * - hs6844; omega)
      have A6847 := loc2t (s 7 + q)
      have w6848 := Wc (s 7) (s 7 + q) (by ring)
      have w6849 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (clear * - hA m7 m8 hlast j0 j2 j3 j5 j6 j8 k5 p2 p3 p5 p6 p7 p8 p0 g2 g3 g6 g8 w6739 l6775 w6799 l6821 hs6826 w6831 l6834 hs6838 hs6844 w6848 w6849 A6847; rcases A6847 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6850 := L6 (-1) (s 0 - q) (by clear * - hs6781; omega) (by clear * - hs6781; omega)
    have l6851 := L6 (-1) (s 0 - q - 1) (by clear * - hs6781; omega) (by clear * - hs6781; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6779 w6780 l6850 l6851; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w6779 w6780 l6850 l6851; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6779 w6780 l6850 l6851; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6779 w6780 l6850 l6851; omega
    have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 k5 p4 p5 p6 g4 g6 w6739 l6775 w6779 w6780 l6850 l6851; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6779 w6780 l6850 l6851; omega
    have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 k5 p4 p5 p6 g4 g6 w6739 l6775 w6779 w6780 l6850 l6851; omega
    have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w6779 w6780 l6850 l6851; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w6779 w6780 l6850 l6851; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
  ·
    have l6852 := L8 (-1) (s 0 - q) (by clear * - hs6781; omega) (by clear * - hq1 hq2; omega)
    have l6853 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs6781; omega) (by clear * - hs6781; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6779 l6852; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g6 g7 w6779 w6780 l6852 l6853; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6779 l6852; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6779 l6852; omega
    have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 k5 p4 p5 p6 p7 p0 g4 g6 g7 w6739 l6775 w6779 w6780 l6852 l6853; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6779 l6852; omega
    have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 j7 k5 p4 p5 p6 p7 p0 g4 g6 g7 w6739 l6775 w6779 w6780 l6852 l6853; omega
    have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 k5 p4 p5 p6 p7 p0 g4 g6 g7 w6739 l6775 w6779 w6780 l6852 l6853; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w6779 l6852; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
  ·
    have l6854 := L8 (-1) (s 0 - q) (by clear * - hs6781; omega) (by clear * - hs6781; omega)
    have l6855 := L8 (-1) (s 0 - q - 1) (by clear * - hs6781; omega) (by clear * - hs6781; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6779 l6854; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 w6779 l6854; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6779 l6854; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6779 l6854; omega
    have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k5 k8 p4 p5 p6 p7 p8 p0 g4 g6 g7 w6739 l6775 w6779 l6854; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6779 l6854; omega
    have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k5 k8 p4 p5 p6 p7 p8 p0 g4 g6 g7 w6739 l6775 w6779 l6854; omega
    have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k5 k8 p4 p5 p6 p7 p8 p0 g4 g6 g7 w6739 l6775 w6779 l6854; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w6779 l6854; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24

theorem sub6737 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A6738 := loc2t (s 0 + q)
  have w6739 := Wc (s 0) (s 0 + q) (by ring)
  have w6740 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs6741 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j4 j5 j6 j7 j8 k5 k8 p1 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 g8 w6739 w6740 A6738; rcases A6738 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A6738
  rcases hs6741 with hs6741 | hs6741 | hs6741 | hs6741 | hs6741 | hs6741 | hs6741 | hs6741 | hs6741
  ·
    have l6742 := L0 (0) (s 0 + q) (by clear * - hs6741; omega) (by clear * - hs6741; omega)
    have l6743 := L0 (0) (s 0 + q - 1) (by clear * - hs6741; omega) (by clear * - hs6741; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6740 l6743; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 w6740 l6743; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6740 l6743; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6740 l6743; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 w6740 l6743; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6740 l6743; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 w6740 l6743; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 w6740 l6743; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w6740 l6743; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
  ·
    have l6744 := L2 (0) (s 0 + q) (by clear * - hs6741; omega) (by clear * - m2 hs6741; omega)
    have l6745 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs6741; omega) (by clear * - hs6741; omega)
    have A6746 := loc2u (s 0 - q)
    have w6747 := Wc (s 0 - q) (s 0) (by ring)
    have w6748 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs6749 : ((s 2 - 1 * K) < s 0 - q ∧ s 0 - q < (s 3 - 1 * K)) ∨ s 0 - q = (s 3 - 1 * K) ∨ ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j3 j6 j7 j8 k8 p3 p6 p7 p8 p0 g3 g6 g7 g8 w6739 hs6741 l6744 w6747 w6748 A6746; rcases A6746 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6746
    rcases hs6749 with hs6749 | hs6749 | hs6749 | hs6749 | hs6749 | hs6749 | hs6749
    ·
      have l6750 := L2 (-1) (s 0 - q) (by clear * - hs6749; omega) (by clear * - hs6749; omega)
      have l6751 := L2 (-1) (s 0 - q - 1) (by clear * - hs6749; omega) (by clear * - hs6749; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w6739 l6744 w6748 l6751; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w6739 w6740 l6744 l6745 w6748 l6751; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6739 l6744 w6748 l6751; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6739 l6744 w6748 l6751; omega
      have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k8 p3 p4 p5 p6 p7 p8 p0 g4 g6 g7 w6739 l6744 w6748 l6751; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6739 l6744 w6748 l6751; omega
      have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k8 p3 p4 p5 p6 p7 p8 p0 g4 g6 g7 w6739 l6744 w6748 l6751; omega
      have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k8 p3 p4 p5 p6 p7 p8 p0 g4 g6 g7 w6739 l6744 w6748 l6751; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w6739 l6744 w6748 l6751; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
    ·
      have l6752 := L3 (-1) (s 0 - q) (by clear * - hs6749; omega) (by clear * - m3 hs6749; omega)
      have l6753 := L2 (-1) (s 0 - q - 1) (by clear * - m2 hs6749; omega) (by clear * - hs6749; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w6739 l6744 w6748 l6753; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w6739 w6740 l6744 l6745 w6748 l6753; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6739 l6744 w6748 l6753; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6739 l6744 w6748 l6753; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k5 k8 p4 p5 p6 p7 p8 p0 g4 g6 g7 w6739 l6744 w6747 w6748 l6752 l6753; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6739 l6744 w6748 l6753; omega
      have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k5 k8 p4 p5 p6 p7 p8 p0 g4 g6 g7 w6739 l6744 w6747 w6748 l6752 l6753; omega
      have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k5 k8 p4 p5 p6 p7 p8 p0 g4 g6 g7 w6739 l6744 w6747 w6748 l6752 l6753; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w6739 l6744 w6748 l6753; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
    ·
      have l6754 := L4 (-1) (s 0 - q) (by clear * - hs6749; omega) (by clear * - hs6749; omega)
      have l6755 := L4 (-1) (s 0 - q - 1) (by clear * - hs6749; omega) (by clear * - hs6749; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w6747 w6748 l6754 l6755; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w6740 l6745 w6747 w6748 l6754 l6755; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6747 w6748 l6754 l6755; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6747 w6748 l6754 l6755; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w6747 w6748 l6754 l6755; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6747 w6748 l6754 l6755; omega
      have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w6747 w6748 l6754 l6755; omega
      have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w6747 w6748 l6754 l6755; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w6747 w6748 l6754 l6755; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
    ·
      have l6756 := L5 (-1) (s 0 - q) (by clear * - hs6749; omega) (by clear * - m5 hs6749; omega)
      have l6757 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs6749; omega) (by clear * - hs6749; omega)
      have A6758 := loc2t (s 3 + q)
      have w6759 := Wc (s 3) (s 3 + q) (by ring)
      have w6760 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs6761 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j3 j6 j7 p3 p6 p7 p0 g0 g3 g6 g7 w6739 hs6741 l6744 w6747 hs6749 l6756 w6759 A6758; rcases A6758 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6758
      have l6762 := L5 (0) (s 3 + q) (by clear * - hs6761; omega) (by clear * - hs6761; omega)
      have l6763 := L5 (0) (s 3 + q - 1) (by clear * - hs6761; omega) (by clear * - hs6761; omega)
      have A6764 := loc2t (s 2 + q)
      have w6765 := Wc (s 2) (s 2 + q) (by ring)
      have w6766 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (clear * - hA m0 m1 m2 m3 m6 m7 m8 hlast j2 j3 p3 g2 g3 hs6741 hs6749 w6759 hs6761 l6762 w6766 A6764; rcases A6764 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l6767 := L6 (-1) (s 0 - q) (by clear * - hs6749; omega) (by clear * - hs6749; omega)
      have l6768 := L6 (-1) (s 0 - q - 1) (by clear * - hs6749; omega) (by clear * - hs6749; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w6747 w6748 l6767 l6768; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w6740 l6745 w6747 w6748 l6767 l6768; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6747 w6748 l6767 l6768; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6747 w6748 l6767 l6768; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w6747 w6748 l6767 l6768; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6747 w6748 l6767 l6768; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w6747 w6748 l6767 l6768; omega
      have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w6747 w6748 l6767 l6768; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w6747 w6748 l6767 l6768; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
    ·
      have l6769 := L8 (-1) (s 0 - q) (by clear * - hs6749; omega) (by clear * - hq1 hq2; omega)
      have l6770 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs6749; omega) (by clear * - hs6749; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6747 l6769; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w6740 l6745 w6747 l6769; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6747 l6769; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6747 l6769; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g6 g7 w6747 w6748 l6769 l6770; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6747 l6769; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g6 g7 w6747 w6748 l6769 l6770; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g6 g7 w6747 w6748 l6769 l6770; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w6747 l6769; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
    ·
      have l6771 := L8 (-1) (s 0 - q) (by clear * - hs6749; omega) (by clear * - hs6749; omega)
      have l6772 := L8 (-1) (s 0 - q - 1) (by clear * - hs6749; omega) (by clear * - hs6749; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6747 l6771; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w6740 l6745 w6747 l6771; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6747 l6771; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6747 l6771; omega
      have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 w6747 l6771; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6747 l6771; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 w6747 l6771; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 w6747 l6771; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w6747 l6771; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
  ·
    have l6773 := L2 (0) (s 0 + q) (by clear * - hs6741; omega) (by clear * - hs6741; omega)
    have l6774 := L2 (0) (s 0 + q - 1) (by clear * - hs6741; omega) (by clear * - hs6741; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6739 w6740 l6773 l6774; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w6739 w6740 l6773 l6774; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6739 w6740 l6773 l6774; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6739 w6740 l6773 l6774; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k8 p3 p4 p5 p6 p7 p8 p0 g4 g6 g7 w6739 w6740 l6773 l6774; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6739 w6740 l6773 l6774; omega
    have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k8 p3 p4 p5 p6 p7 p8 p0 g4 g6 g7 w6739 w6740 l6773 l6774; omega
    have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k8 p3 p4 p5 p6 p7 p8 p0 g4 g6 g7 w6739 w6740 l6773 l6774; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w6739 w6740 l6773 l6774; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
  ·
    have l6775 := L3 (0) (s 0 + q) (by clear * - hs6741; omega) (by clear * - m3 hs6741; omega)
    have l6776 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs6741; omega) (by clear * - hs6741; omega)
    exact sub6777 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs6741
  ·
    have l6856 := L4 (0) (s 0 + q) (by clear * - hs6741; omega) (by clear * - hs6741; omega)
    have l6857 := L4 (0) (s 0 + q - 1) (by clear * - hs6741; omega) (by clear * - hs6741; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6739 w6740 l6856 l6857; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w6739 w6740 l6856 l6857; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6739 w6740 l6856 l6857; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6739 w6740 l6856 l6857; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w6739 w6740 l6856 l6857; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6739 w6740 l6856 l6857; omega
    have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w6739 w6740 l6856 l6857; omega
    have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w6739 w6740 l6856 l6857; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w6739 w6740 l6856 l6857; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
  ·
    have l6858 := L5 (0) (s 0 + q) (by clear * - hs6741; omega) (by clear * - m5 hs6741; omega)
    have l6859 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs6741; omega) (by clear * - hs6741; omega)
    have A6860 := loc2t (s 5 + q)
    have w6861 := Wc (s 5) (s 5 + q) (by ring)
    have w6862 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs6863 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j6 j7 j8 k8 p6 p7 p8 p0 g6 g7 w6739 hs6741 l6858 w6861 A6860; rcases A6860 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6860
    have l6864 := L5 (0) (s 5 + q) (by clear * - hs6863; omega) (by clear * - hs6863; omega)
    have l6865 := L5 (0) (s 5 + q - 1) (by clear * - hs6863; omega) (by clear * - hs6863; omega)
    have A6866 := loc2t (s 1 + q)
    have w6867 := Wc (s 1) (s 1 + q) (by ring)
    have w6868 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs6869 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs6741 hs6863; omega
    clear A6866
    have l6870 := L5 (0) (s 1 + q) (by clear * - hs6869; omega) (by clear * - hs6869; omega)
    have l6871 := L5 (0) (s 1 + q - 1) (by clear * - hs6869; omega) (by clear * - hs6869; omega)
    have A6872 := loc2t (s 2 + q)
    have w6873 := Wc (s 2) (s 2 + q) (by ring)
    have w6874 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs6875 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs6741 hs6863; omega
    clear A6872
    have l6876 := L5 (0) (s 2 + q) (by clear * - hs6875; omega) (by clear * - hs6875; omega)
    have l6877 := L5 (0) (s 2 + q - 1) (by clear * - hs6875; omega) (by clear * - hs6875; omega)
    have A6878 := loc2t (s 3 + q)
    have w6879 := Wc (s 3) (s 3 + q) (by ring)
    have w6880 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 hs6741 hs6863 w6867 l6870 w6879 A6878; rcases A6878 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6881 := L6 (0) (s 0 + q) (by clear * - hs6741; omega) (by clear * - hs6741; omega)
    have l6882 := L6 (0) (s 0 + q - 1) (by clear * - hs6741; omega) (by clear * - hs6741; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6739 w6740 l6881 l6882; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w6739 w6740 l6881 l6882; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6739 w6740 l6881 l6882; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6739 w6740 l6881 l6882; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w6739 w6740 l6881 l6882; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6739 w6740 l6881 l6882; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 k5 p1 p2 p3 p4 p5 p6 g1 g4 g6 w6739 w6740 l6881 l6882; omega
    have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w6739 w6740 l6881 l6882; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w6739 w6740 l6881 l6882; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
  ·
    have l6883 := L8 (0) (s 0 + q) (by clear * - hs6741; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast; omega)
    have l6884 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs6741; omega) (by clear * - hs6741; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6739 l6883; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g6 g7 w6739 w6740 l6883 l6884; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6739 l6883; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6739 l6883; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g6 g7 w6739 w6740 l6883 l6884; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6739 l6883; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g6 g7 w6739 w6740 l6883 l6884; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g6 g7 w6739 w6740 l6883 l6884; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w6739 l6883; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24
  ·
    have l6885 := L8 (0) (s 0 + q) (by clear * - hs6741; omega) (by clear * - hs6741; omega)
    have l6886 := L8 (0) (s 0 + q - 1) (by clear * - hs6741; omega) (by clear * - hs6741; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6739 l6885; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 w6739 l6885; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6739 l6885; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6739 l6885; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 w6739 l6885; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6739 l6885; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 w6739 l6885; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g6 g7 w6739 l6885; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w6739 l6885; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T24

end J9CycleWords
