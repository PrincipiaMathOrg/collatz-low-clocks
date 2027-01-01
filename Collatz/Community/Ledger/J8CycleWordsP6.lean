import Collatz.Community.Ledger.J8CycleWordsBase

/-!
# `J = 8` cycle words: generated case analysis, part 6

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-+-+--, -+-+-+-+, -+-+-++-, -+-+-+++, -+-++---, -+-++--+, -+-++-+-, -+-++-++, -+-+++-- of the labels `(v 0, …, v 7)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J8CycleWords

set_option maxHeartbeats 4000000

theorem sub3361 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A3362 := loc2t (s 1 + q)
  have w3363 := Wc (s 1) (s 1 + q) (by ring)
  have w3364 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs3365 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j4 j6 j7 p1 p4 p6 p7 p0 g0 g1 g4 g6 g7 w3363 w3364 A3362; rcases A3362 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3362
  rcases hs3365 with hs3365 | hs3365 | hs3365 | hs3365 | hs3365 | hs3365
  ·
    have l3366 := L2 (0) (s 1 + q) (by clear * - hs3365; omega) (by clear * - hs3365; omega)
    have l3367 := L2 (0) (s 1 + q - 1) (by clear * - hs3365; omega) (by clear * - hs3365; omega)
    have A3368 := loc2t (s 5 + q)
    have w3369 := Wc (s 5) (s 5 + q) (by ring)
    have w3370 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3371 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 hlast j0 j1 j2 j5 j6 j7 k2 p1 p2 p6 p7 p0 g1 g5 g6 g7 w3364 hs3365 l3367 w3369 w3370 A3368; rcases A3368 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3368
    have l3372 := L6 (0) (s 5 + q) (by clear * - hs3371; omega) (by clear * - hs3371; omega)
    have l3373 := L6 (0) (s 5 + q - 1) (by clear * - hs3371; omega) (by clear * - hs3371; omega)
    have A3374 := loc2t (s 2 + q)
    have w3375 := Wc (s 2) (s 2 + q) (by ring)
    have w3376 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3377 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by clear * - m0 m3 m4 m5 m7 hlast j0 j4 j5 j7 p1 p4 p5 p7 p0 g0 g4 g5 g7 w3364 hs3365 l3367 w3370 hs3371 l3373 w3375 A3374; rcases A3374 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3374
    have l3378 := L2 (0) (s 2 + q) (by clear * - hs3377; omega) (by clear * - hs3377; omega)
    have l3379 := L2 (0) (s 2 + q - 1) (by clear * - hs3377; omega) (by clear * - hs3377; omega)
    have A3380 := loc2t (s 0 + q)
    have w3381 := Wc (s 0) (s 0 + q) (by ring)
    have w3382 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3383 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m4 m7 hlast hs3371 hs3377; omega
    clear A3380
    have l3384 := L2 (0) (s 0 + q) (by clear * - hs3383; omega) (by clear * - hs3383; omega)
    have l3385 := L2 (0) (s 0 + q - 1) (by clear * - hs3383; omega) (by clear * - hs3383; omega)
    have A3386 := loc2t (s 3 + q)
    have w3387 := Wc (s 3) (s 3 + q) (by ring)
    have w3388 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m3 m4 m7 hlast j0 j4 j5 j7 p1 p3 p4 p5 p7 p0 g0 g4 g5 g7 w3364 l3367 w3370 hs3371 l3373 hs3377 w3387 w3388 A3386; rcases A3386 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3389 := L3 (0) (s 1 + q) (by clear * - hs3365; omega) (by clear * - m3 hs3365; omega)
    have l3390 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs3365; omega) (by clear * - hs3365; omega)
    have A3391 := loc2t (s 5 + q)
    have w3392 := Wc (s 5) (s 5 + q) (by ring)
    have w3393 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j2 j4 j6 j7 k2 p1 p2 p4 p5 p6 p7 p0 g0 g4 g6 g7 w3363 w3364 hs3365 l3389 l3390 w3392 w3393 A3391; rcases A3391 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3394 := L3 (0) (s 1 + q) (by clear * - hs3365; omega) (by clear * - hs3365; omega)
    have l3395 := L3 (0) (s 1 + q - 1) (by clear * - hs3365; omega) (by clear * - hs3365; omega)
    have A3396 := loc2t (s 0 + q)
    have w3397 := Wc (s 0) (s 0 + q) (by ring)
    have w3398 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3399 : s 0 + q = (s 2 + 0 * K) := by clear * - hA m0 m1 m4 m5 m6 m7 hlast j0 j1 j2 j3 k2 p2 p3 g1 g3 w3364 hs3365 l3395 w3397 w3398 A3396; rcases A3396 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3396
    have l3400 := L2 (0) (s 0 + q) (by clear * - hs3399; omega) (by clear * - m2 hs3399; omega)
    have l3401 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3399; omega) (by clear * - hs3399; omega)
    have A3402 := loc2t (s 2 + q)
    have w3403 := Wc (s 2) (s 2 + q) (by ring)
    have w3404 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3405 : s 2 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 j0 j1 j2 j3 j6 j7 k2 p1 p2 p3 p6 p7 p0 g1 g3 g6 g7 w3364 l3395 hs3399 w3403 w3404 A3402; rcases A3402 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3402
    have l3406 := L4 (0) (s 2 + q) (by clear * - hs3405; omega) (by clear * - m4 hs3405; omega)
    have l3407 := L3 (0) (s 2 + q - 1) (by clear * - m1 hs3365; omega) (by clear * - hs3405; omega)
    have A3408 := loc2t (s 4 + q)
    have w3409 := Wc (s 4) (s 4 + q) (by ring)
    have w3410 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3411 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hA m2 m4 m5 m6 m7 hlast j1 j3 p3 g1 g3 w3364 hs3365 l3395 hs3399 w3403 hs3405 l3406 w3409 A3408; rcases A3408 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3408
    have l3412 := L0 (1) (s 4 + q) (by clear * - hs3411; omega) (by clear * - hs3411; omega)
    have l3413 := L0 (1) (s 4 + q - 1) (by clear * - hs3411; omega) (by clear * - hs3411; omega)
    have A3414 := loc2t (s 5 + q)
    have w3415 := Wc (s 5) (s 5 + q) (by ring)
    have w3416 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m4 m5 m6 m7 hlast j0 j1 j2 j3 j6 j7 k2 p1 p2 p3 p6 p7 p0 g1 g3 g6 g7 w3364 hs3365 l3395 hs3411 w3415 A3414; rcases A3414 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3417 := L4 (0) (s 1 + q) (by clear * - hs3365; omega) (by clear * - hs3365; omega)
    have l3418 := L4 (0) (s 1 + q - 1) (by clear * - hs3365; omega) (by clear * - hs3365; omega)
    have A3419 := loc2t (s 5 + q)
    have w3420 := Wc (s 5) (s 5 + q) (by ring)
    have w3421 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 hlast j0 j3 j4 j6 j7 k4 p1 p3 p4 p5 p6 p7 p0 g0 g3 g6 g7 w3363 w3364 hs3365 l3417 l3418 w3420 w3421 A3419; rcases A3419 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3422 := L5 (0) (s 1 + q) (by clear * - hs3365; omega) (by clear * - m5 hs3365; omega)
    have l3423 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs3365; omega) (by clear * - hs3365; omega)
    have A3424 := loc2t (s 0 + q)
    have w3425 := Wc (s 0) (s 0 + q) (by ring)
    have w3426 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3427 : s 0 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j2 j3 j4 j6 j7 k2 k4 p1 p2 p3 p4 p6 p7 p0 g3 g6 g7 w3363 w3364 hs3365 l3422 l3423 w3425 w3426 A3424; rcases A3424 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3424
    have l3428 := L4 (0) (s 0 + q) (by clear * - hs3427; omega) (by clear * - m0 hs3365; omega)
    have l3429 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3427; omega) (by clear * - hs3427; omega)
    have A3430 := loc2t (s 2 + q)
    have w3431 := Wc (s 2) (s 2 + q) (by ring)
    have w3432 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3433 : s 2 + q = (s 7 + 0 * K) := by clear * - m0 m1 m2 m3 m5 m6 m7 hlast j3 j6 j7 p2 p3 p6 p7 p0 g3 g6 g7 w3363 hs3365 l3422 w3426 hs3427 l3429 w3431 w3432 A3430; rcases A3430 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3430
    have l3434 := L7 (0) (s 2 + q) (by clear * - hs3433; omega) (by clear * - hq1 m2 m3 hs3427; omega)
    have l3435 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs3433; omega) (by clear * - hs3433; omega)
    have A3436 := loc2t (s 3 + q)
    have w3437 := Wc (s 3) (s 3 + q) (by ring)
    have w3438 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3439 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 hs3427 hs3433; omega
    clear A3436
    have l3440 := L7 (0) (s 3 + q) (by clear * - hs3439; omega) (by clear * - hs3439; omega)
    have l3441 := L7 (0) (s 3 + q - 1) (by clear * - hs3439; omega) (by clear * - hs3439; omega)
    have A3442 := loc2t (s 4 + q)
    have w3443 := Wc (s 4) (s 4 + q) (by ring)
    have w3444 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m4 m5 m6 j0 j2 j3 j6 j7 k2 p1 p2 p3 p6 p7 p0 g3 g6 g7 w3363 w3364 hs3365 l3422 l3423 w3426 hs3427 l3429 hs3433 hs3439 w3443 A3442; rcases A3442 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3445 := L7 (0) (s 1 + q) (by clear * - hs3365; omega) (by clear * - hs3365; omega)
    have l3446 := L7 (0) (s 1 + q - 1) (by clear * - hs3365; omega) (by clear * - hs3365; omega)
    have A3447 := loc2t (s 3 + q)
    have w3448 := Wc (s 3) (s 3 + q) (by ring)
    have w3449 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3450 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 k2 p2 p3 p0 g1 g3 w3364 hs3365 l3446 w3448 A3447; rcases A3447 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3447
    have l3451 := L7 (0) (s 3 + q) (by clear * - hs3450; omega) (by clear * - hs3450; omega)
    have l3452 := L7 (0) (s 3 + q - 1) (by clear * - hs3450; omega) (by clear * - hs3450; omega)
    have A3453 := loc2t (s 2 + q)
    have w3454 := Wc (s 2) (s 2 + q) (by ring)
    have w3455 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3456 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - m1 m2 hs3365 hs3450; omega
    clear A3453
    have l3457 := L7 (0) (s 2 + q) (by clear * - hs3456; omega) (by clear * - hs3456; omega)
    have l3458 := L7 (0) (s 2 + q - 1) (by clear * - hs3456; omega) (by clear * - hs3456; omega)
    have A3459 := loc2t (s 5 + q)
    have w3460 := Wc (s 5) (s 5 + q) (by ring)
    have w3461 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j6 j7 p1 p6 p7 g6 g7 w3364 hs3365 l3446 w3460 A3459; rcases A3459 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3541 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (hs3466 : s 0 + q = (s 2 + 0 * K))
    (hs3473 : s 2 - q = (s 0 + 0 * K))
    (hs3480 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w3464 := Wc (s 0) (s 0 + q) (by ring)
  have w3465 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3467 := L2 (0) (s 0 + q) (by clear * - hs3466; omega) (by clear * - m2 hs3466; omega)
  have l3468 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3466; omega) (by clear * - hs3466; omega)
  have w3471 := Wc (s 2 - q) (s 2) (by ring)
  have w3472 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3474 := L0 (0) (s 2 - q) (by clear * - hs3466; omega) (by clear * - m0 hs3466; omega)
  have l3475 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hlast hs3466; omega) (by clear * - hs3466; omega)
  have w3478 := Wc (s 7) (s 7 + q) (by ring)
  have w3479 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l3539 := L1 (1) (s 7 + q) (by clear * - hs3480; omega) (by clear * - hs3480; omega)
  have l3540 := L1 (1) (s 7 + q - 1) (by clear * - hs3480; omega) (by clear * - hs3480; omega)
  have A3542 := loc2u (s 0 - q)
  have w3543 := Wc (s 0 - q) (s 0) (by ring)
  have w3544 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs3545 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by clear * - hq1 hA m2 m3 m4 m5 j1 j6 j7 p1 p6 p7 p0 g1 g6 g7 w3464 hs3466 l3467 w3479 l3540 w3543 w3544 A3542; rcases A3542 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3542
  rcases hs3545 with hs3545 | hs3545
  ·
    have l3546 := L4 (-1) (s 0 - q) (by clear * - hs3545; omega) (by clear * - m4 hs3545; omega)
    have l3547 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3545; omega) (by clear * - hs3545; omega)
    have A3548 := loc2t (s 4 + q)
    have w3549 := Wc (s 4) (s 4 + q) (by ring)
    have w3550 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3551 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3545; omega
    clear A3548
    have l3552 := L0 (1) (s 4 + q) (by clear * - hs3545; omega) (by clear * - m0 hs3545; omega)
    have l3553 := L7 (0) (s 4 + q - 1) (by clear * - m7 hlast hs3545; omega) (by clear * - hs3545; omega)
    have A3554 := loc2t (s 6 + q)
    have w3555 := Wc (s 6) (s 6 + q) (by ring)
    have w3556 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3557 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - m2 m3 m4 m5 m6 m7 hlast j1 j6 p1 p7 g1 g6 w3479 hs3480 l3540 hs3545 w3556 A3554; rcases A3554 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3554
    have l3558 := L1 (1) (s 6 + q) (by clear * - hs3557; omega) (by clear * - hs3557; omega)
    have l3559 := L1 (1) (s 6 + q - 1) (by clear * - hs3557; omega) (by clear * - hs3557; omega)
    have A3560 := loc2u (s 4 - q)
    have w3561 := Wc (s 4 - q) (s 4) (by ring)
    have w3562 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs3563 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by clear * - hA m2 m3 m4 m5 j1 j7 p1 p4 p0 g1 g7 hs3466 w3479 hs3480 l3540 w3544 l3547 hs3551 hs3557 w3562 A3560; rcases A3560 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3560
    have l3564 := L1 (0) (s 4 - q) (by clear * - hs3563; omega) (by clear * - hs3563; omega)
    have l3565 := L1 (0) (s 4 - q - 1) (by clear * - hs3563; omega) (by clear * - hs3563; omega)
    have A3566 := loc2t (s 1 + q)
    have w3567 := Wc (s 1) (s 1 + q) (by ring)
    have w3568 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3569 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 3 + 0 * K) := by clear * - hq2 m0 m2 m4 m6 j1 j7 p0 g1 g7 w3479 l3540 w3544 hs3545 l3547 hs3557 hs3563 w3568 A3566; rcases A3566 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3566
    rcases hs3569 with hs3569 | hs3569
    ·
      have l3570 := L2 (0) (s 1 + q) (by clear * - hs3569; omega) (by clear * - hs3569; omega)
      have l3571 := L2 (0) (s 1 + q - 1) (by clear * - hs3569; omega) (by clear * - hs3569; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j7 p1 p0 g1 g7 w3465 l3468 w3479 l3540 w3543 l3546 w3561 l3564; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3543 l3546 w3561 l3564; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w3567 l3570; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3562 l3565 w3567 l3570; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w3561 w3562 l3564 l3565; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w3556 l3559 w3561 l3564; omega
      have e6 : v 6 = -1 := by clear * - j6 p7 g6 w3479 l3540 w3556 l3559; omega
      have e7 : v 7 = 1 := by clear * - j7 p0 g7 w3465 l3468 w3479 l3540; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T0
    ·
      have l3572 := L3 (0) (s 1 + q) (by clear * - hs3569; omega) (by clear * - hs3563; omega)
      have l3573 := L2 (0) (s 1 + q - 1) (by clear * - m0 hs3466; omega) (by clear * - hs3569; omega)
      have A3574 := loc2t (s 2 + q)
      have w3575 := Wc (s 2) (s 2 + q) (by ring)
      have w3576 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3577 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq2 m0 m3 m4 m5 j1 j6 j7 p1 p6 p7 g1 g6 g7 w3464 hs3466 l3467 w3479 hs3480 l3540 hs3545 hs3569 w3575 A3574; rcases A3574 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3574
      rcases hs3577 with hs3577 | hs3577 | hs3577
      ·
        have l3578 := L4 (0) (s 2 + q) (by clear * - hs3563; omega) (by clear * - hs3577; omega)
        have l3579 := L4 (0) (s 2 + q - 1) (by clear * - hs3563; omega) (by clear * - hs3577; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j7 p1 p0 g1 g7 w3464 w3465 l3467 l3468 w3479 l3540 w3561 l3564 w3575 l3578; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3543 l3546 w3561 l3564; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w3561 l3564 w3575 l3578; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3561 w3562 l3564 l3565 w3575 l3578; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3561 w3562 l3564 l3565; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w3556 l3559 w3561 l3564; omega
        have e6 : v 6 = -1 := by clear * - j6 p7 g6 w3479 l3540 w3556 l3559; omega
        have e7 : v 7 = 1 := by clear * - j7 p0 g7 w3465 l3468 w3479 l3540; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T0
      ·
        have l3580 := L6 (0) (s 2 + q) (by clear * - hs3577; omega) (by clear * - m6 hs3577; omega)
        have l3581 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs3577; omega) (by clear * - hs3577; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j7 p1 p0 g1 g7 w3465 l3468 w3479 l3540 w3543 l3546 w3561 l3564; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3543 l3546 w3561 l3564; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3479 l3540 w3575 l3580; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 p7 g3 w3479 l3540 w3562 l3565 w3575 l3580; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3561 w3562 l3564 l3565; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w3556 l3559 w3561 l3564; omega
        have e6 : v 6 = -1 := by clear * - j6 p7 g6 w3479 l3540 w3556 l3559; omega
        have e7 : v 7 = 1 := by clear * - j7 p0 g7 w3465 l3468 w3479 l3540; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T0
      ·
        have l3582 := L6 (0) (s 2 + q) (by clear * - hs3577; omega) (by clear * - hs3577; omega)
        have l3583 := L6 (0) (s 2 + q - 1) (by clear * - hs3577; omega) (by clear * - hs3577; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j7 p1 p0 g1 g7 w3465 l3468 w3479 l3540 w3543 l3546 w3561 l3564; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3543 l3546 w3561 l3564; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3479 l3540 w3575 l3582; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 p7 g3 w3479 l3540 w3562 l3565 w3575 l3582; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3561 w3562 l3564 l3565; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w3556 l3559 w3561 l3564; omega
        have e6 : v 6 = -1 := by clear * - j6 p7 g6 w3479 l3540 w3556 l3559; omega
        have e7 : v 7 = 1 := by clear * - j7 p0 g7 w3465 l3468 w3479 l3540; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T0
  ·
    have l3584 := L6 (-1) (s 0 - q) (by clear * - hs3545; omega) (by clear * - m0 hs3480; omega)
    have l3585 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3545; omega) (by clear * - hs3545; omega)
    have A3586 := loc2t (s 2 + q)
    have w3587 := Wc (s 2) (s 2 + q) (by ring)
    have w3588 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3589 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m0 m2 m3 m4 m5 j1 j7 p1 g1 g7 w3464 hs3466 l3467 w3479 hs3480 l3540 hs3545 w3587 A3586; rcases A3586 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3586
    have l3590 := L6 (0) (s 2 + q) (by clear * - hs3589; omega) (by clear * - hs3589; omega)
    have l3591 := L6 (0) (s 2 + q - 1) (by clear * - hs3589; omega) (by clear * - hs3589; omega)
    have A3592 := loc2t (s 6 + q)
    have w3593 := Wc (s 6) (s 6 + q) (by ring)
    have w3594 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3595 : s 6 + q = (s 0 + 1 * K) := by clear * - hs3545; omega
    clear A3592
    have l3596 := L0 (1) (s 6 + q) (by clear * - hs3595; omega) (by clear * - m0 hs3545; omega)
    have l3597 := L7 (0) (s 6 + q - 1) (by clear * - m7 hlast hs3545; omega) (by clear * - hs3545; omega)
    have A3598 := loc2u (s 1 - q)
    have w3599 := Wc (s 1 - q) (s 1) (by ring)
    have w3600 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3601 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 hs3480 hs3545; omega
    clear A3598
    have l3602 := L6 (-1) (s 1 - q) (by clear * - hs3601; omega) (by clear * - hs3480; omega)
    have l3603 := L6 (-1) (s 1 - q - 1) (by clear * - hs3601; omega) (by clear * - hs3480; omega)
    have A3604 := loc2u (s 4 - q)
    have w3605 := Wc (s 4 - q) (s 4) (by ring)
    have w3606 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs3607 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by clear * - m2 m3 m4 m5 j1 j3 p1 p3 p4 p7 g1 g3 hs3466 w3479 hs3480 l3540 w3587 hs3589 l3590 w3606 A3604; rcases A3604 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3604
    have l3608 := L1 (0) (s 4 - q) (by clear * - hs3607; omega) (by clear * - hs3607; omega)
    have l3609 := L1 (0) (s 4 - q - 1) (by clear * - hs3607; omega) (by clear * - hs3607; omega)
    have A3610 := loc2t (s 4 + q)
    have w3611 := Wc (s 4) (s 4 + q) (by ring)
    have w3612 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3613 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - hA m0 m2 m3 m4 m5 j4 j7 g4 g7 hs3466 w3479 hs3480 l3540 hs3545 w3606 l3609 w3611 A3610; rcases A3610 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3610
    have l3614 := L6 (0) (s 4 + q) (by clear * - hs3613; omega) (by clear * - hs3613; omega)
    have l3615 := L6 (0) (s 4 + q - 1) (by clear * - hs3613; omega) (by clear * - hs3613; omega)
    have A3616 := loc2t (s 3 + q)
    have w3617 := Wc (s 3) (s 3 + q) (by ring)
    have w3618 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3619 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hA m0 m2 m3 hs3480 hs3595 hs3607 hs3613; omega
    clear A3616
    have l3620 := L6 (0) (s 3 + q) (by clear * - hs3619; omega) (by clear * - hs3619; omega)
    have l3621 := L6 (0) (s 3 + q - 1) (by clear * - hs3619; omega) (by clear * - hs3619; omega)
    have A3622 := loc2t (s 5 + q)
    have w3623 := Wc (s 5) (s 5 + q) (by ring)
    have w3624 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3625 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 7 + 0 * K) := by clear * - m0 m2 m3 m4 m5 j4 j7 p5 g4 g7 w3479 hs3480 l3540 hs3545 w3606 l3609 hs3613 w3624 A3622; rcases A3622 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3622
    rcases hs3625 with hs3625 | hs3625
    ·
      have l3626 := L6 (0) (s 5 + q) (by clear * - hs3625; omega) (by clear * - hs3625; omega)
      have l3627 := L6 (0) (s 5 + q - 1) (by clear * - hs3625; omega) (by clear * - hs3625; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j7 p1 p7 p0 g1 g7 w3465 l3468 w3479 l3540 w3543 l3584; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w3479 l3540 w3543 l3584; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3479 l3540 w3587 l3590; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 p7 g3 w3479 l3540 w3587 l3590 w3606 l3609; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w3605 w3606 l3608 l3609; omega
      have e5 : v 5 = 1 := by clear * - j1 j5 p1 p5 g1 g5 w3543 l3584 w3605 l3608 w3623 l3626; omega
      have e6 : v 6 = -1 := by clear * - j6 p6 g6 w3623 l3626; omega
      have e7 : v 7 = 1 := by clear * - j7 p0 g7 w3465 l3468 w3479 l3540; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T0
    ·
      have l3628 := L7 (0) (s 5 + q) (by clear * - hs3625; omega) (by clear * - m5 hs3545; omega)
      have l3629 := L6 (0) (s 5 + q - 1) (by clear * - hA m0 m4 m5 hs3545 hs3607; omega) (by clear * - hs3625; omega)
      have A3630 := loc2u (s 5 - q)
      have w3631 := Wc (s 5 - q) (s 5) (by ring)
      have w3632 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs3633 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - hA m0 m4 m5 hs3480 hs3595 hs3607 hs3613; omega
      clear A3630
      have l3634 := L1 (0) (s 5 - q) (by clear * - hs3633; omega) (by clear * - hs3633; omega)
      have l3635 := L1 (0) (s 5 - q - 1) (by clear * - hs3633; omega) (by clear * - hs3633; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j7 p1 p7 p0 g1 g7 w3465 l3468 w3479 l3540 w3543 l3584; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w3479 l3540 w3543 l3584; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w3479 l3540 w3587 l3590; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 p7 g3 w3479 l3540 w3587 l3590 w3606 l3609; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w3605 w3606 l3608 l3609; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3605 l3608 w3631 l3634; omega
      have e6 : v 6 = -1 := by clear * - j6 p6 p7 g6 w3479 l3540 w3631 l3634; omega
      have e7 : v 7 = 1 := by clear * - j7 p0 g7 w3465 l3468 w3479 l3540; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T0

theorem sub3476 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (hs3466 : s 0 + q = (s 2 + 0 * K))
    (hs3473 : s 2 - q = (s 0 + 0 * K))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w3464 := Wc (s 0) (s 0 + q) (by ring)
  have w3465 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3467 := L2 (0) (s 0 + q) (by clear * - hs3466; omega) (by clear * - m2 hs3466; omega)
  have l3468 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3466; omega) (by clear * - hs3466; omega)
  have w3471 := Wc (s 2 - q) (s 2) (by ring)
  have w3472 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3474 := L0 (0) (s 2 - q) (by clear * - hs3466; omega) (by clear * - m0 hs3466; omega)
  have l3475 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hlast hs3466; omega) (by clear * - hs3466; omega)
  have A3477 := loc2t (s 7 + q)
  have w3478 := Wc (s 7) (s 7 + q) (by ring)
  have w3479 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3480 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - hq2 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g7 hs3466 w3478 w3479 A3477; rcases A3477 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3477
  rcases hs3480 with hs3480 | hs3480
  ·
    have l3481 := L1 (1) (s 7 + q) (by clear * - hs3480; omega) (by clear * - m7 hlast hs3466; omega)
    have l3482 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs3480; omega) (by clear * - hs3480; omega)
    have A3483 := loc2u (s 1 - q)
    have w3484 := Wc (s 1 - q) (s 1) (by ring)
    have w3485 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3486 : s 1 - q = (s 7 - 1 * K) := by clear * - hs3480; omega
    clear A3483
    have l3487 := L7 (-1) (s 1 - q) (by clear * - hs3486; omega) (by clear * - m7 hlast hs3480; omega)
    have l3488 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs3480; omega) (by clear * - hs3480; omega)
    have A3489 := loc2u (s 0 - q)
    have w3490 := Wc (s 0 - q) (s 0) (by ring)
    have w3491 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3492 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g7 hs3466 w3490 w3491 A3489; rcases A3489 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3489
    rcases hs3492 with hs3492 | hs3492
    ·
      have l3493 := L4 (-1) (s 0 - q) (by clear * - hs3492; omega) (by clear * - m4 hs3492; omega)
      have l3494 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3492; omega) (by clear * - hs3492; omega)
      have A3495 := loc2t (s 4 + q)
      have w3496 := Wc (s 4) (s 4 + q) (by ring)
      have w3497 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3498 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3492; omega
      clear A3495
      have l3499 := L0 (1) (s 4 + q) (by clear * - hs3492; omega) (by clear * - m4 m5 m6 hs3480; omega)
      have l3500 := L7 (0) (s 4 + q - 1) (by clear * - m7 hlast hs3492; omega) (by clear * - hs3492; omega)
      have A3501 := loc2t (s 5 + q)
      have w3502 := Wc (s 5) (s 5 + q) (by ring)
      have w3503 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3504 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 hs3480 hs3492; omega
      clear A3501
      have l3505 := L0 (1) (s 5 + q) (by clear * - hs3504; omega) (by clear * - hs3504; omega)
      have l3506 := L0 (1) (s 5 + q - 1) (by clear * - hs3504; omega) (by clear * - hs3504; omega)
      have A3507 := loc2t (s 6 + q)
      have w3508 := Wc (s 6) (s 6 + q) (by ring)
      have w3509 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3510 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 hs3480 hs3504; omega
      clear A3507
      have l3511 := L0 (1) (s 6 + q) (by clear * - hs3510; omega) (by clear * - hs3510; omega)
      have l3512 := L0 (1) (s 6 + q - 1) (by clear * - hs3510; omega) (by clear * - hs3510; omega)
      have A3513 := loc2u (s 4 - q)
      have w3514 := Wc (s 4 - q) (s 4) (by ring)
      have w3515 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (clear * - hA m2 m3 m6 m7 hlast j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 hs3466 hs3480 w3491 hs3492 l3494 w3502 hs3504 l3505 w3514 w3515 A3513; rcases A3513 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l3516 := L6 (-1) (s 0 - q) (by clear * - hs3492; omega) (by clear * - m0 hs3480; omega)
      have l3517 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3492; omega) (by clear * - hs3492; omega)
      have A3518 := loc2t (s 2 + q)
      have w3519 := Wc (s 2) (s 2 + q) (by ring)
      have w3520 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3521 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 p0 g3 g5 g7 w3464 hs3466 l3467 hs3480 hs3492 w3519 A3518; rcases A3518 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3518
      have l3522 := L6 (0) (s 2 + q) (by clear * - hs3521; omega) (by clear * - hs3521; omega)
      have l3523 := L6 (0) (s 2 + q - 1) (by clear * - hs3521; omega) (by clear * - hs3521; omega)
      have A3524 := loc2t (s 1 + q)
      have w3525 := Wc (s 1) (s 1 + q) (by ring)
      have w3526 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3527 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hA m2 m3 m4 m5 j1 j7 p2 p7 p0 g1 g7 hs3466 hs3480 w3491 hs3492 l3517 w3520 hs3521 l3523 w3526 A3524; rcases A3524 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3524
      have l3528 := L6 (0) (s 1 + q) (by clear * - hs3527; omega) (by clear * - hs3527; omega)
      have l3529 := L6 (0) (s 1 + q - 1) (by clear * - hs3527; omega) (by clear * - hs3527; omega)
      have A3530 := loc2t (s 6 + q)
      have w3531 := Wc (s 6) (s 6 + q) (by ring)
      have w3532 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3533 : s 6 + q = (s 0 + 1 * K) := by clear * - hs3492; omega
      clear A3530
      have l3534 := L0 (1) (s 6 + q) (by clear * - hs3492; omega) (by clear * - hs3480 hs3521; omega)
      have l3535 := L7 (0) (s 6 + q - 1) (by clear * - m7 hlast hs3492; omega) (by clear * - hs3533; omega)
      have A3536 := loc2u (s 3 - q)
      have w3537 := Wc (s 3 - q) (s 3) (by ring)
      have w3538 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (clear * - m1 m2 m3 m4 m5 j1 j3 p1 p2 p3 g1 g3 hs3466 hs3480 w3519 w3520 l3522 l3523 hs3527 w3537 A3536; rcases A3536 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3539 := L1 (1) (s 7 + q) (by clear * - hs3480; omega) (by clear * - hs3480; omega)
    have l3540 := L1 (1) (s 7 + q - 1) (by clear * - hs3480; omega) (by clear * - hs3480; omega)
    exact sub3541 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs3466 hs3473 hs3480

theorem sub3469 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (hs3466 : s 0 + q = (s 2 + 0 * K))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w3464 := Wc (s 0) (s 0 + q) (by ring)
  have w3465 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3467 := L2 (0) (s 0 + q) (by clear * - hs3466; omega) (by clear * - m2 hs3466; omega)
  have l3468 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3466; omega) (by clear * - hs3466; omega)
  have A3470 := loc2u (s 2 - q)
  have w3471 := Wc (s 2 - q) (s 2) (by ring)
  have w3472 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs3473 : s 2 - q = (s 0 + 0 * K) := by clear * - hs3466; omega
  clear A3470
  have l3474 := L0 (0) (s 2 - q) (by clear * - hs3466; omega) (by clear * - m0 hs3466; omega)
  have l3475 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hlast hs3466; omega) (by clear * - hs3466; omega)
  exact sub3476 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs3466 hs3473

theorem sub3462 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A3463 := loc2t (s 0 + q)
  have w3464 := Wc (s 0) (s 0 + q) (by ring)
  have w3465 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3466 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g7 w3464 w3465 A3463; rcases A3463 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3463
  rcases hs3466 with hs3466 | hs3466 | hs3466
  ·
    have l3467 := L2 (0) (s 0 + q) (by clear * - hs3466; omega) (by clear * - m2 hs3466; omega)
    have l3468 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3466; omega) (by clear * - hs3466; omega)
    exact sub3469 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs3466
  ·
    have l3636 := L4 (0) (s 0 + q) (by clear * - hs3466; omega) (by clear * - m4 hs3466; omega)
    have l3637 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3466; omega) (by clear * - hs3466; omega)
    have A3638 := loc2u (s 0 - q)
    have w3639 := Wc (s 0 - q) (s 0) (by ring)
    have w3640 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3641 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g7 hs3466 w3639 w3640 A3638; rcases A3638 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3638
    have l3642 := L6 (-1) (s 0 - q) (by clear * - hs3641; omega) (by clear * - m6 hs3641; omega)
    have l3643 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3641; omega) (by clear * - hs3641; omega)
    have A3644 := loc2t (s 4 + q)
    have w3645 := Wc (s 4) (s 4 + q) (by ring)
    have w3646 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3647 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j0 j5 j6 j7 k6 p5 p6 p7 p0 g5 g7 w3464 hs3466 l3636 hs3641 w3645 A3644; rcases A3644 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3644
    have l3648 := L6 (0) (s 4 + q) (by clear * - hs3647; omega) (by clear * - hs3647; omega)
    have l3649 := L6 (0) (s 4 + q - 1) (by clear * - hs3647; omega) (by clear * - hs3647; omega)
    have A3650 := loc2t (s 6 + q)
    have w3651 := Wc (s 6) (s 6 + q) (by ring)
    have w3652 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3653 : s 6 + q = (s 0 + 1 * K) := by clear * - hs3641; omega
    clear A3650
    have l3654 := L0 (1) (s 6 + q) (by clear * - hs3641; omega) (by clear * - m0 hs3641; omega)
    have l3655 := L7 (0) (s 6 + q - 1) (by clear * - m7 hlast hs3641; omega) (by clear * - hs3641; omega)
    have A3656 := loc2u (s 2 - q)
    have w3657 := Wc (s 2 - q) (s 2) (by ring)
    have w3658 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs3659 : ((s 6 - 1 * K) < s 2 - q ∧ s 2 - q < (s 7 - 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 j3 j7 p3 p4 p7 g3 g7 hs3466 hs3641 w3646 hs3647 l3649 w3657 A3656; rcases A3656 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3656
    have l3660 := L6 (-1) (s 2 - q) (by clear * - hs3659; omega) (by clear * - hs3659; omega)
    have l3661 := L6 (-1) (s 2 - q - 1) (by clear * - hs3659; omega) (by clear * - hs3659; omega)
    have A3662 := loc2t (s 5 + q)
    have w3663 := Wc (s 5) (s 5 + q) (by ring)
    have w3664 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3665 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 7 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m7 hlast j1 j6 j7 p1 p2 p5 p6 p7 g1 g6 g7 w3464 l3636 hs3641 w3658 hs3659 l3661 w3664 A3662; rcases A3662 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3662
    rcases hs3665 with hs3665 | hs3665
    ·
      have l3666 := L6 (0) (s 5 + q) (by clear * - hs3665; omega) (by clear * - hs3665; omega)
      have l3667 := L6 (0) (s 5 + q - 1) (by clear * - hs3665; omega) (by clear * - hs3665; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j7 p1 p2 p4 p7 p0 g1 g7 w3465 l3637 w3639 l3642 w3646 l3649 w3658 l3661; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3639 l3642 w3658 l3661; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w3657 w3658 l3660 l3661; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3646 l3649 w3657 l3660; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w3645 w3646 l3648 l3649; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w3645 l3648 w3663 l3666; omega
      have e6 : v 6 = -1 := by clear * - j6 p6 g6 w3663 l3666; omega
      have e7 : v 7 = 1 := by clear * - j7 p4 p7 p0 g7 w3465 l3637 w3646 l3649; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T0
    ·
      have l3668 := L7 (0) (s 5 + q) (by clear * - hs3665; omega) (by clear * - m5 hs3641; omega)
      have l3669 := L6 (0) (s 5 + q - 1) (by clear * - m4 hs3647; omega) (by clear * - hs3665; omega)
      have A3670 := loc2u (s 1 - q)
      have w3671 := Wc (s 1 - q) (s 1) (by ring)
      have w3672 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs3673 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 m1 hs3641 hs3659; omega
      clear A3670
      have l3674 := L6 (-1) (s 1 - q) (by clear * - hs3673; omega) (by clear * - hs3673; omega)
      have l3675 := L6 (-1) (s 1 - q - 1) (by clear * - hs3673; omega) (by clear * - hs3673; omega)
      have A3676 := loc2u (s 4 - q)
      have w3677 := Wc (s 4 - q) (s 4) (by ring)
      have w3678 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs3679 : s 4 - q = (s 0 + 0 * K) := by clear * - hs3466; omega
      clear A3676
      have l3680 := L0 (0) (s 4 - q) (by clear * - hs3466; omega) (by clear * - m0 hs3466; omega)
      have l3681 := L7 (-1) (s 4 - q - 1) (by clear * - m7 hlast hs3466; omega) (by clear * - hs3466; omega)
      have A3682 := loc2u (s 5 - q)
      have w3683 := Wc (s 5 - q) (s 5) (by ring)
      have w3684 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs3685 : s 5 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) ∨ s 5 - q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by clear * - hq1 m1 m3 m5 j1 j2 j6 j7 p1 p2 p5 p6 p7 g1 g2 g6 g7 w3464 hs3466 l3636 hs3641 w3658 hs3659 l3661 hs3665 w3683 w3684 A3682; rcases A3682 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3682
      rcases hs3685 with hs3685 | hs3685 | hs3685 | hs3685
      ·
        have l3686 := L1 (0) (s 5 - q) (by clear * - hs3685; omega) (by clear * - m1 hs3685; omega)
        have l3687 := L0 (0) (s 5 - q - 1) (by clear * - m4 hs3466; omega) (by clear * - hs3685; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j7 p1 p2 p4 p7 p0 g1 g7 w3465 l3637 w3639 l3642 w3646 l3649 w3658 l3661; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3639 l3642 w3658 l3661; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w3657 w3658 l3660 l3661; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3646 l3649 w3657 l3660; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3645 w3646 l3648 l3649; omega
        have e5 : v 5 = 1 := by clear * - j5 p2 p5 g5 w3645 l3648 w3658 l3661 w3683 l3686; omega
        have e6 : v 6 = -1 := by clear * - j6 p2 p6 g6 w3658 l3661 w3683 l3686; omega
        have e7 : v 7 = 1 := by clear * - j7 p4 p7 p0 g7 w3465 l3637 w3646 l3649; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T0
      ·
        have l3688 := L1 (0) (s 5 - q) (by clear * - hs3685; omega) (by clear * - hs3685; omega)
        have l3689 := L1 (0) (s 5 - q - 1) (by clear * - hs3685; omega) (by clear * - hs3685; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j7 p1 p2 p4 p7 p0 g1 g7 w3465 l3637 w3639 l3642 w3646 l3649 w3658 l3661; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3639 l3642 w3658 l3661; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w3657 w3658 l3660 l3661; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3646 l3649 w3657 l3660; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3645 w3646 l3648 l3649; omega
        have e5 : v 5 = 1 := by clear * - j5 p2 p5 g5 w3645 l3648 w3658 l3661 w3683 l3688; omega
        have e6 : v 6 = -1 := by clear * - j6 p2 p6 g6 w3658 l3661 w3683 l3688; omega
        have e7 : v 7 = 1 := by clear * - j7 p4 p7 p0 g7 w3465 l3637 w3646 l3649; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T0
      ·
        have l3690 := L3 (0) (s 5 - q) (by clear * - hs3685; omega) (by clear * - m5 hs3647; omega)
        have l3691 := L2 (0) (s 5 - q - 1) (by clear * - m2 hs3685; omega) (by clear * - hs3685; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j7 p1 p2 p4 p7 p0 g1 g7 w3465 l3637 w3639 l3642 w3646 l3649 w3658 l3661; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3639 l3642 w3658 l3661; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w3657 w3658 l3660 l3661; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3646 l3649 w3657 l3660; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3645 w3646 l3648 l3649; omega
        have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w3645 w3646 l3648 l3649 w3683 l3690; omega
        have e6 : v 6 = -1 := by clear * - j6 p4 p6 g6 w3646 l3649 w3683 l3690; omega
        have e7 : v 7 = 1 := by clear * - j7 p4 p7 p0 g7 w3465 l3637 w3646 l3649; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T0
      ·
        have l3692 := L3 (0) (s 5 - q) (by clear * - hs3685; omega) (by clear * - hs3685; omega)
        have l3693 := L3 (0) (s 5 - q - 1) (by clear * - hs3685; omega) (by clear * - hs3685; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j7 p1 p2 p4 p7 p0 g1 g7 w3465 l3637 w3639 l3642 w3646 l3649 w3658 l3661; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w3639 l3642 w3658 l3661; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w3657 w3658 l3660 l3661; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w3646 l3649 w3657 l3660; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w3645 w3646 l3648 l3649; omega
        have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w3645 w3646 l3648 l3649 w3683 l3692; omega
        have e6 : v 6 = -1 := by clear * - j6 p4 p6 g6 w3646 l3649 w3683 l3692; omega
        have e7 : v 7 = 1 := by clear * - j7 p4 p7 p0 g7 w3465 l3637 w3646 l3649; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T0
  ·
    have l3694 := L6 (0) (s 0 + q) (by clear * - hs3466; omega) (by clear * - m6 hs3466; omega)
    have l3695 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3466; omega) (by clear * - hs3466; omega)
    have A3696 := loc2t (s 6 + q)
    have w3697 := Wc (s 6) (s 6 + q) (by ring)
    have w3698 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3699 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j7 p7 g7 hs3466 w3697 A3696; rcases A3696 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3696
    have l3700 := L6 (0) (s 6 + q) (by clear * - hs3699; omega) (by clear * - hs3699; omega)
    have l3701 := L6 (0) (s 6 + q - 1) (by clear * - hs3699; omega) (by clear * - hs3699; omega)
    have A3702 := loc2t (s 1 + q)
    have w3703 := Wc (s 1) (s 1 + q) (by ring)
    have w3704 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3705 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs3466 hs3699; omega
    clear A3702
    have l3706 := L6 (0) (s 1 + q) (by clear * - hs3705; omega) (by clear * - hs3705; omega)
    have l3707 := L6 (0) (s 1 + q - 1) (by clear * - hs3705; omega) (by clear * - hs3705; omega)
    have A3708 := loc2t (s 2 + q)
    have w3709 := Wc (s 2) (s 2 + q) (by ring)
    have w3710 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3711 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs3699 hs3705; omega
    clear A3708
    have l3712 := L6 (0) (s 2 + q) (by clear * - hs3711; omega) (by clear * - hs3711; omega)
    have l3713 := L6 (0) (s 2 + q - 1) (by clear * - hs3711; omega) (by clear * - hs3711; omega)
    have A3714 := loc2t (s 3 + q)
    have w3715 := Wc (s 3) (s 3 + q) (by ring)
    have w3716 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3717 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs3699 hs3705; omega
    clear A3714
    have l3718 := L6 (0) (s 3 + q) (by clear * - hs3717; omega) (by clear * - hs3717; omega)
    have l3719 := L6 (0) (s 3 + q - 1) (by clear * - hs3717; omega) (by clear * - hs3717; omega)
    have A3720 := loc2t (s 4 + q)
    have w3721 := Wc (s 4) (s 4 + q) (by ring)
    have w3722 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3723 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs3699 hs3705; omega
    clear A3720
    have l3724 := L6 (0) (s 4 + q) (by clear * - hs3723; omega) (by clear * - hs3723; omega)
    have l3725 := L6 (0) (s 4 + q - 1) (by clear * - hs3723; omega) (by clear * - hs3723; omega)
    have e0 : v 0 = -2 := by clear * - j0 j1 j7 p1 p6 p7 p0 g1 g7 w3464 w3465 l3694 l3695 w3698 l3701 w3703 l3706; omega
    have e1 : v 1 = 1 := by clear * - j1 p1 g1 w3464 l3694 w3703 l3706; omega
    have e2 : v 2 = -1 := by clear * - j2 p2 g2 w3703 l3706 w3709 l3712; omega
    have e3 : v 3 = 1 := by clear * - j3 p3 g3 w3709 l3712 w3715 l3718; omega
    have e4 : v 4 = -1 := by clear * - j4 p4 g4 w3715 l3718 w3721 l3724; omega
    have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w3698 l3701 w3721 l3724; omega
    have e6 : v 6 = -1 := by clear * - j6 g6 w3698 l3701; omega
    have e7 : v 7 = 1 := by clear * - j7 p6 p7 p0 g7 w3465 l3695 w3698 l3701; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T0
theorem sub3726 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A3727 := loc2t (s 0 + q)
  have w3728 := Wc (s 0) (s 0 + q) (by ring)
  have w3729 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3730 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g6 w3728 w3729 A3727; rcases A3727 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3727
  rcases hs3730 with hs3730 | hs3730
  ·
    have l3731 := L2 (0) (s 0 + q) (by clear * - hs3730; omega) (by clear * - m2 hs3730; omega)
    have l3732 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3730; omega) (by clear * - hs3730; omega)
    have A3733 := loc2u (s 0 - q)
    have w3734 := Wc (s 0 - q) (s 0) (by ring)
    have w3735 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3736 : s 0 - q = (s 4 - 1 * K) := by clear * - hq1 hq2 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g6 hs3730 w3734 w3735 A3733; rcases A3733 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3733
    have l3737 := L4 (-1) (s 0 - q) (by clear * - hs3736; omega) (by clear * - m4 hs3736; omega)
    have l3738 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3736; omega) (by clear * - hs3736; omega)
    have A3739 := loc2t (s 4 + q)
    have w3740 := Wc (s 4) (s 4 + q) (by ring)
    have w3741 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3742 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3736; omega
    clear A3739
    have l3743 := L0 (1) (s 4 + q) (by clear * - hs3742; omega) (by clear * - m0 hs3742; omega)
    have l3744 := L7 (0) (s 4 + q - 1) (by clear * - m7 hlast hs3736; omega) (by clear * - hs3736; omega)
    have A3745 := loc2t (s 7 + q)
    have w3746 := Wc (s 7) (s 7 + q) (by ring)
    have w3747 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3748 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 hlast j0 j7 k7 p0 g7 hs3730 hs3742 w3747 A3745; rcases A3745 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3745
    have l3749 := L1 (1) (s 7 + q) (by clear * - hs3748; omega) (by clear * - hs3748; omega)
    have l3750 := L1 (1) (s 7 + q - 1) (by clear * - hs3748; omega) (by clear * - hs3748; omega)
    have A3751 := loc2t (s 2 + q)
    have w3752 := Wc (s 2) (s 2 + q) (by ring)
    have w3753 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq2 m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 k4 k7 p2 p3 p4 p5 p6 p7 p0 g3 g5 g6 g7 w3728 hs3730 l3731 hs3736 w3747 l3750 w3752 w3753 A3751; rcases A3751 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3754 := L4 (0) (s 0 + q) (by clear * - hs3730; omega) (by clear * - m4 hs3730; omega)
    have l3755 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3730; omega) (by clear * - hs3730; omega)
    have A3756 := loc2t (s 4 + q)
    have w3757 := Wc (s 4) (s 4 + q) (by ring)
    have w3758 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3759 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j5 j6 j7 k7 p5 p6 p7 p0 g5 g6 w3728 hs3730 l3754 w3757 A3756; rcases A3756 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3756
    have l3760 := L4 (0) (s 4 + q) (by clear * - hs3759; omega) (by clear * - hs3759; omega)
    have l3761 := L4 (0) (s 4 + q - 1) (by clear * - hs3759; omega) (by clear * - hs3759; omega)
    have A3762 := loc2t (s 1 + q)
    have w3763 := Wc (s 1) (s 1 + q) (by ring)
    have w3764 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3765 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs3730 hs3759; omega
    clear A3762
    have l3766 := L4 (0) (s 1 + q) (by clear * - hs3765; omega) (by clear * - hs3765; omega)
    have l3767 := L4 (0) (s 1 + q - 1) (by clear * - hs3765; omega) (by clear * - hs3765; omega)
    have A3768 := loc2t (s 2 + q)
    have w3769 := Wc (s 2) (s 2 + q) (by ring)
    have w3770 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3771 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs3730 hs3759; omega
    clear A3768
    have l3772 := L4 (0) (s 2 + q) (by clear * - hs3771; omega) (by clear * - hs3771; omega)
    have l3773 := L4 (0) (s 2 + q - 1) (by clear * - hs3771; omega) (by clear * - hs3771; omega)
    have A3774 := loc2t (s 3 + q)
    have w3775 := Wc (s 3) (s 3 + q) (by ring)
    have w3776 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3777 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs3730 hs3759; omega
    clear A3774
    have l3778 := L4 (0) (s 3 + q) (by clear * - hs3777; omega) (by clear * - hs3777; omega)
    have l3779 := L4 (0) (s 3 + q - 1) (by clear * - hs3777; omega) (by clear * - hs3777; omega)
    have A3780 := loc2t (s 6 + q)
    have w3781 := Wc (s 6) (s 6 + q) (by ring)
    have w3782 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m5 m6 m7 hlast j1 j5 j6 p1 p4 p5 p6 g1 g5 g6 hs3730 w3758 hs3759 l3761 w3763 l3766 w3769 l3772 w3781 A3780; rcases A3780 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3783 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A3784 := loc2t (s 0 + q)
  have w3785 := Wc (s 0) (s 0 + q) (by ring)
  have w3786 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3787 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g6 g7 w3785 w3786 A3784; rcases A3784 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3784
  rcases hs3787 with hs3787 | hs3787
  ·
    have l3788 := L2 (0) (s 0 + q) (by clear * - hs3787; omega) (by clear * - m2 hs3787; omega)
    have l3789 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3787; omega) (by clear * - hs3787; omega)
    have A3790 := loc2t (s 2 + q)
    have w3791 := Wc (s 2) (s 2 + q) (by ring)
    have w3792 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3793 : s 2 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 j0 j3 j4 j5 j6 j7 k4 p2 p3 p4 p5 p6 p7 p0 g3 g5 g6 g7 w3785 w3786 hs3787 l3788 l3789 w3791 w3792 A3790; rcases A3790 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3790
    have l3794 := L4 (0) (s 2 + q) (by clear * - hs3793; omega) (by clear * - m4 hs3793; omega)
    have l3795 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs3793; omega) (by clear * - hs3793; omega)
    have A3796 := loc2t (s 4 + q)
    have w3797 := Wc (s 4) (s 4 + q) (by ring)
    have w3798 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq2 m4 m5 m6 m7 hlast j5 j6 j7 p2 p4 p5 p6 p7 p0 g5 g6 g7 w3786 hs3787 l3789 w3792 hs3793 l3795 w3797 w3798 A3796; rcases A3796 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3799 := L4 (0) (s 0 + q) (by clear * - hs3787; omega) (by clear * - m4 hs3787; omega)
    have l3800 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3787; omega) (by clear * - hs3787; omega)
    have A3801 := loc2t (s 4 + q)
    have w3802 := Wc (s 4) (s 4 + q) (by ring)
    have w3803 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 j5 j6 j7 p4 p5 p6 p7 p0 g5 g6 g7 w3786 hs3787 l3800 w3802 w3803 A3801; rcases A3801 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3804 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A3805 := loc2t (s 4 + q)
  have w3806 := Wc (s 4) (s 4 + q) (by ring)
  have w3807 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs3808 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ ((s 1 + 1 * K) < s 4 + q ∧ s 4 + q < (s 2 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j2 j3 j4 j5 j6 j7 k2 p2 p3 p4 p5 p6 p7 p0 g0 g3 g4 g5 g6 g7 w3806 w3807 A3805; rcases A3805 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3805
  rcases hs3808 with hs3808 | hs3808
  ·
    have l3809 := L5 (0) (s 4 + q) (by clear * - hs3808; omega) (by clear * - hs3808; omega)
    have l3810 := L5 (0) (s 4 + q - 1) (by clear * - hs3808; omega) (by clear * - hs3808; omega)
    have A3811 := loc2t (s 1 + q)
    have w3812 := Wc (s 1) (s 1 + q) (by ring)
    have w3813 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3814 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m6 m7 hlast j0 j1 j2 j4 j6 j7 k2 p1 p2 p4 p6 p7 p0 g1 g2 g4 g6 g7 w3807 hs3808 l3810 w3812 w3813 A3811; rcases A3811 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3811
    have l3815 := L2 (0) (s 1 + q) (by clear * - hs3814; omega) (by clear * - hs3814; omega)
    have l3816 := L2 (0) (s 1 + q - 1) (by clear * - hs3814; omega) (by clear * - hs3814; omega)
    have A3817 := loc2t (s 2 + q)
    have w3818 := Wc (s 2) (s 2 + q) (by ring)
    have w3819 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3820 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by clear * - m0 m1 m3 m6 m7 hlast j0 j3 j6 j7 p1 p3 p6 p7 p0 g0 g3 g6 g7 w3806 hs3808 l3809 w3813 hs3814 l3816 w3818 A3817; rcases A3817 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3817
    have l3821 := L2 (0) (s 2 + q) (by clear * - hs3820; omega) (by clear * - hs3820; omega)
    have l3822 := L2 (0) (s 2 + q - 1) (by clear * - hs3820; omega) (by clear * - hs3820; omega)
    have A3823 := loc2t (s 0 + q)
    have w3824 := Wc (s 0) (s 0 + q) (by ring)
    have w3825 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3826 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m6 m7 hlast hs3808 hs3820; omega
    clear A3823
    have l3827 := L2 (0) (s 0 + q) (by clear * - hs3826; omega) (by clear * - hs3826; omega)
    have l3828 := L2 (0) (s 0 + q - 1) (by clear * - hs3826; omega) (by clear * - hs3826; omega)
    have A3829 := loc2t (s 3 + q)
    have w3830 := Wc (s 3) (s 3 + q) (by ring)
    have w3831 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m4 m6 m7 hlast j0 j5 j6 j7 k5 p1 p3 p5 p6 p7 p0 g6 g7 w3806 hs3808 l3809 w3813 l3816 hs3820 w3831 A3829; rcases A3829 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3832 := L1 (1) (s 4 + q) (by clear * - hs3808; omega) (by clear * - hs3808; omega)
    have l3833 := L1 (1) (s 4 + q - 1) (by clear * - hs3808; omega) (by clear * - hs3808; omega)
    have A3834 := loc2t (s 0 + q)
    have w3835 := Wc (s 0) (s 0 + q) (by ring)
    have w3836 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m4 m5 m6 m7 hlast j0 j2 j3 j4 j5 j6 j7 k2 p2 p3 p4 p5 p6 p7 p0 g3 g4 g5 g6 g7 w3806 hs3808 l3832 w3835 A3834; rcases A3834 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3851 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (hs3841 : s 0 + q = (s 2 + 0 * K))
    (hs3848 : s 2 - q = (s 0 + 0 * K))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w3839 := Wc (s 0) (s 0 + q) (by ring)
  have w3840 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3842 := L2 (0) (s 0 + q) (by clear * - hs3841; omega) (by clear * - m2 hs3841; omega)
  have l3843 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3841; omega) (by clear * - hs3841; omega)
  have w3846 := Wc (s 2 - q) (s 2) (by ring)
  have w3847 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3849 := L0 (0) (s 2 - q) (by clear * - hs3841; omega) (by clear * - m0 hs3841; omega)
  have l3850 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hlast hs3841; omega) (by clear * - hs3841; omega)
  have A3852 := loc2t (s 7 + q)
  have w3853 := Wc (s 7) (s 7 + q) (by ring)
  have w3854 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3855 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g7 hs3841 w3853 w3854 A3852; rcases A3852 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3852
  rcases hs3855 with hs3855 | hs3855
  ·
    have l3856 := L1 (1) (s 7 + q) (by clear * - hs3855; omega) (by clear * - m7 hlast hs3841; omega)
    have l3857 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs3855; omega) (by clear * - hs3855; omega)
    have A3858 := loc2u (s 1 - q)
    have w3859 := Wc (s 1 - q) (s 1) (by ring)
    have w3860 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3861 : s 1 - q = (s 7 - 1 * K) := by clear * - hs3855; omega
    clear A3858
    have l3862 := L7 (-1) (s 1 - q) (by clear * - hs3855; omega) (by clear * - m7 hlast hs3855; omega)
    have l3863 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs3861; omega) (by clear * - hs3855; omega)
    have A3864 := loc2u (s 0 - q)
    have w3865 := Wc (s 0 - q) (s 0) (by ring)
    have w3866 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3867 : s 0 - q = (s 5 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by clear * - hq1 hA m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g7 hs3841 w3865 w3866 A3864; rcases A3864 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3864
    rcases hs3867 with hs3867 | hs3867
    ·
      have l3868 := L5 (-1) (s 0 - q) (by clear * - hs3867; omega) (by clear * - m5 hs3867; omega)
      have l3869 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs3867; omega) (by clear * - hs3867; omega)
      have A3870 := loc2t (s 5 + q)
      have w3871 := Wc (s 5) (s 5 + q) (by ring)
      have w3872 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3873 : s 5 + q = (s 0 + 1 * K) := by clear * - hs3867; omega
      clear A3870
      have l3874 := L0 (1) (s 5 + q) (by clear * - hs3873; omega) (by clear * - m5 m6 hs3855; omega)
      have l3875 := L7 (0) (s 5 + q - 1) (by clear * - m7 hlast hs3867; omega) (by clear * - hs3867; omega)
      have A3876 := loc2t (s 6 + q)
      have w3877 := Wc (s 6) (s 6 + q) (by ring)
      have w3878 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3879 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 hs3855 hs3867; omega
      clear A3876
      have l3880 := L0 (1) (s 6 + q) (by clear * - hs3879; omega) (by clear * - hs3879; omega)
      have l3881 := L0 (1) (s 6 + q - 1) (by clear * - hs3879; omega) (by clear * - hs3879; omega)
      have A3882 := loc2u (s 5 - q)
      have w3883 := Wc (s 5 - q) (s 5) (by ring)
      have w3884 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs3885 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p5 g1 g3 g4 hs3841 hs3855 w3866 hs3867 l3869 w3884 A3882; rcases A3882 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3882
      have l3886 := L1 (0) (s 5 - q) (by clear * - hs3885; omega) (by clear * - hs3885; omega)
      have l3887 := L1 (0) (s 5 - q - 1) (by clear * - hs3885; omega) (by clear * - hs3885; omega)
      have A3888 := loc2t (s 2 + q)
      have w3889 := Wc (s 2) (s 2 + q) (by ring)
      have w3890 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (clear * - hA m2 m3 m4 m5 m6 j0 j2 j3 j4 k2 p2 p3 p4 p5 p0 g3 g4 hs3841 hs3861 w3865 hs3867 l3868 w3883 w3884 hs3885 l3886 l3887 w3889 A3888; rcases A3888 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l3891 := L6 (-1) (s 0 - q) (by clear * - hs3867; omega) (by clear * - m0 hs3861; omega)
      have l3892 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3867; omega) (by clear * - hs3867; omega)
      have A3893 := loc2t (s 2 + q)
      have w3894 := Wc (s 2) (s 2 + q) (by ring)
      have w3895 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3896 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 k5 k6 p3 p4 p5 p6 p7 p0 g3 g4 g7 w3839 hs3841 l3842 hs3855 hs3867 w3894 A3893; rcases A3893 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3893
      have l3897 := L6 (0) (s 2 + q) (by clear * - hs3896; omega) (by clear * - hs3896; omega)
      have l3898 := L6 (0) (s 2 + q - 1) (by clear * - hs3896; omega) (by clear * - hs3896; omega)
      have A3899 := loc2t (s 1 + q)
      have w3900 := Wc (s 1) (s 1 + q) (by ring)
      have w3901 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3902 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hA m2 m3 m4 m5 j1 j7 p2 p7 p0 g1 g7 hs3841 hs3855 w3866 hs3867 l3892 w3895 hs3896 l3898 w3901 A3899; rcases A3899 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3899
      have l3903 := L6 (0) (s 1 + q) (by clear * - hs3902; omega) (by clear * - hs3902; omega)
      have l3904 := L6 (0) (s 1 + q - 1) (by clear * - hs3902; omega) (by clear * - hs3902; omega)
      have A3905 := loc2t (s 5 + q)
      have w3906 := Wc (s 5) (s 5 + q) (by ring)
      have w3907 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3908 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 j3 j4 p3 p4 p5 g3 g4 hs3861 hs3867 w3894 hs3896 l3897 w3907 A3905; rcases A3905 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3905
      have l3909 := L7 (0) (s 5 + q) (by clear * - hs3908; omega) (by clear * - hs3908; omega)
      have l3910 := L7 (0) (s 5 + q - 1) (by clear * - hs3908; omega) (by clear * - hs3908; omega)
      have A3911 := loc2t (s 6 + q)
      have w3912 := Wc (s 6) (s 6 + q) (by ring)
      have w3913 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3914 : s 6 + q = (s 0 + 1 * K) := by clear * - hs3867; omega
      clear A3911
      have l3915 := L0 (1) (s 6 + q) (by clear * - hs3867; omega) (by clear * - hs3861 hs3902; omega)
      have l3916 := L7 (0) (s 6 + q - 1) (by clear * - m7 hlast hs3867; omega) (by clear * - hs3867; omega)
      have A3917 := loc2u (s 3 - q)
      have w3918 := Wc (s 3 - q) (s 3) (by ring)
      have w3919 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (clear * - m1 m2 m3 m4 m5 j1 j3 p1 p2 p3 g1 g3 hs3841 hs3855 w3894 w3895 l3897 l3898 hs3902 w3918 A3917; rcases A3917 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3920 := L1 (1) (s 7 + q) (by clear * - hs3855; omega) (by clear * - hs3855; omega)
    have l3921 := L1 (1) (s 7 + q - 1) (by clear * - hs3855; omega) (by clear * - hs3855; omega)
    have A3922 := loc2u (s 0 - q)
    have w3923 := Wc (s 0 - q) (s 0) (by ring)
    have w3924 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3925 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 hA m2 m3 m4 m5 j1 j5 j6 j7 p1 p5 p6 p7 p0 g1 g5 g6 g7 w3839 hs3841 l3842 w3854 l3921 w3923 w3924 A3922; rcases A3922 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3922
    have l3926 := L6 (-1) (s 0 - q) (by clear * - hs3925; omega) (by clear * - m0 hs3855; omega)
    have l3927 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs3925; omega) (by clear * - hs3925; omega)
    have A3928 := loc2t (s 2 + q)
    have w3929 := Wc (s 2) (s 2 + q) (by ring)
    have w3930 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3931 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m0 m2 m3 m4 m5 j1 j7 p1 g1 g7 w3839 hs3841 l3842 w3854 hs3855 l3921 hs3925 w3929 A3928; rcases A3928 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3928
    have l3932 := L6 (0) (s 2 + q) (by clear * - hs3931; omega) (by clear * - hs3931; omega)
    have l3933 := L6 (0) (s 2 + q - 1) (by clear * - hs3931; omega) (by clear * - hs3931; omega)
    have A3934 := loc2t (s 5 + q)
    have w3935 := Wc (s 5) (s 5 + q) (by ring)
    have w3936 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3937 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m0 m2 m3 m4 m5 j5 j6 p6 g5 g6 hs3855 hs3925 hs3931 w3936 A3934; rcases A3934 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3934
    have l3938 := L7 (0) (s 5 + q) (by clear * - hs3937; omega) (by clear * - hs3937; omega)
    have l3939 := L7 (0) (s 5 + q - 1) (by clear * - hs3937; omega) (by clear * - hs3937; omega)
    have A3940 := loc2t (s 6 + q)
    have w3941 := Wc (s 6) (s 6 + q) (by ring)
    have w3942 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3943 : s 6 + q = (s 0 + 1 * K) := by clear * - hs3925; omega
    clear A3940
    have l3944 := L0 (1) (s 6 + q) (by clear * - hs3925; omega) (by clear * - m0 hs3925; omega)
    have l3945 := L7 (0) (s 6 + q - 1) (by clear * - m5 hs3937; omega) (by clear * - hs3943; omega)
    have A3946 := loc2u (s 1 - q)
    have w3947 := Wc (s 1 - q) (s 1) (by ring)
    have w3948 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3949 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 hs3855 hs3925; omega
    clear A3946
    have l3950 := L6 (-1) (s 1 - q) (by clear * - hs3949; omega) (by clear * - hs3855; omega)
    have l3951 := L6 (-1) (s 1 - q - 1) (by clear * - hs3949; omega) (by clear * - hs3855; omega)
    have A3952 := loc2u (s 4 - q)
    have w3953 := Wc (s 4 - q) (s 4) (by ring)
    have w3954 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (clear * - m2 m3 m4 m5 j5 j6 p5 p6 p7 g5 g6 hs3841 w3854 hs3855 l3921 w3923 l3926 hs3931 w3953 A3952; rcases A3952 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub3844 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (hs3841 : s 0 + q = (s 2 + 0 * K))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w3839 := Wc (s 0) (s 0 + q) (by ring)
  have w3840 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3842 := L2 (0) (s 0 + q) (by clear * - hs3841; omega) (by clear * - m2 hs3841; omega)
  have l3843 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3841; omega) (by clear * - hs3841; omega)
  have A3845 := loc2u (s 2 - q)
  have w3846 := Wc (s 2 - q) (s 2) (by ring)
  have w3847 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs3848 : s 2 - q = (s 0 + 0 * K) := by clear * - hs3841; omega
  clear A3845
  have l3849 := L0 (0) (s 2 - q) (by clear * - hs3841; omega) (by clear * - m0 hs3841; omega)
  have l3850 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hlast hs3841; omega) (by clear * - hs3841; omega)
  exact sub3851 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs3841 hs3848

theorem sub3837 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A3838 := loc2t (s 0 + q)
  have w3839 := Wc (s 0) (s 0 + q) (by ring)
  have w3840 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3841 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g7 w3839 w3840 A3838; rcases A3838 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3838
  rcases hs3841 with hs3841 | hs3841 | hs3841
  ·
    have l3842 := L2 (0) (s 0 + q) (by clear * - hs3841; omega) (by clear * - m2 hs3841; omega)
    have l3843 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3841; omega) (by clear * - hs3841; omega)
    exact sub3844 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs3841
  ·
    have l3955 := L5 (0) (s 0 + q) (by clear * - hs3841; omega) (by clear * - m5 hs3841; omega)
    have l3956 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3841; omega) (by clear * - hs3841; omega)
    have A3957 := loc2u (s 0 - q)
    have w3958 := Wc (s 0 - q) (s 0) (by ring)
    have w3959 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p0 g1 g3 g4 w3839 w3840 hs3841 l3955 l3956 w3958 w3959 A3957; rcases A3957 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3960 := L6 (0) (s 0 + q) (by clear * - hs3841; omega) (by clear * - m6 hs3841; omega)
    have l3961 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3841; omega) (by clear * - hs3841; omega)
    have A3962 := loc2t (s 5 + q)
    have w3963 := Wc (s 5) (s 5 + q) (by ring)
    have w3964 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3965 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j5 j6 p6 g5 g6 hs3841 w3964 A3962; rcases A3962 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3962
    have l3966 := L7 (0) (s 5 + q) (by clear * - hs3965; omega) (by clear * - hs3965; omega)
    have l3967 := L7 (0) (s 5 + q - 1) (by clear * - hs3965; omega) (by clear * - hs3965; omega)
    have A3968 := loc2t (s 2 + q)
    have w3969 := Wc (s 2) (s 2 + q) (by ring)
    have w3970 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3971 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j3 j4 p3 p4 p5 g3 g4 hs3841 w3964 hs3965 l3967 w3969 A3968; rcases A3968 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3968
    have l3972 := L6 (0) (s 2 + q) (by clear * - hs3971; omega) (by clear * - hs3971; omega)
    have l3973 := L6 (0) (s 2 + q - 1) (by clear * - hs3971; omega) (by clear * - hs3971; omega)
    have A3974 := loc2t (s 1 + q)
    have w3975 := Wc (s 1) (s 1 + q) (by ring)
    have w3976 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3977 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 hs3841 hs3971; omega
    clear A3974
    have l3978 := L6 (0) (s 1 + q) (by clear * - hs3977; omega) (by clear * - hs3977; omega)
    have l3979 := L6 (0) (s 1 + q - 1) (by clear * - hs3977; omega) (by clear * - hs3977; omega)
    have A3980 := loc2t (s 6 + q)
    have w3981 := Wc (s 6) (s 6 + q) (by ring)
    have w3982 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j7 p7 g7 hs3841 hs3965 hs3977 w3981 A3980; rcases A3980 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3983 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A3984 := loc2t (s 0 + q)
  have w3985 := Wc (s 0) (s 0 + q) (by ring)
  have w3986 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3987 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g6 w3985 w3986 A3984; rcases A3984 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3984
  rcases hs3987 with hs3987 | hs3987
  ·
    have l3988 := L2 (0) (s 0 + q) (by clear * - hs3987; omega) (by clear * - m2 hs3987; omega)
    have l3989 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3987; omega) (by clear * - hs3987; omega)
    have A3990 := loc2u (s 0 - q)
    have w3991 := Wc (s 0 - q) (s 0) (by ring)
    have w3992 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3993 : s 0 - q = (s 5 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g6 hs3987 w3991 w3992 A3990; rcases A3990 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3990
    have l3994 := L5 (-1) (s 0 - q) (by clear * - hs3993; omega) (by clear * - m5 hs3993; omega)
    have l3995 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs3993; omega) (by clear * - hs3993; omega)
    have A3996 := loc2t (s 2 + q)
    have w3997 := Wc (s 2) (s 2 + q) (by ring)
    have w3998 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3999 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j3 j4 j7 p3 p4 p7 p0 g3 g4 g7 hs3987 w3992 hs3993 l3995 w3997 A3996; rcases A3996 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3996
    have l4000 := L5 (0) (s 2 + q) (by clear * - hs3999; omega) (by clear * - hs3999; omega)
    have l4001 := L5 (0) (s 2 + q - 1) (by clear * - hs3999; omega) (by clear * - hs3999; omega)
    have A4002 := loc2t (s 3 + q)
    have w4003 := Wc (s 3) (s 3 + q) (by ring)
    have w4004 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4005 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m6 j3 j4 j7 p4 p7 p0 g3 g4 g7 w3992 hs3993 l3995 hs3999 w4003 w4004 A4002; rcases A4002 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4002
    have l4006 := L5 (0) (s 3 + q) (by clear * - hs4005; omega) (by clear * - hs4005; omega)
    have l4007 := L5 (0) (s 3 + q - 1) (by clear * - hs4005; omega) (by clear * - hs4005; omega)
    have A4008 := loc2t (s 5 + q)
    have w4009 := Wc (s 5) (s 5 + q) (by ring)
    have w4010 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4011 : s 5 + q = (s 0 + 1 * K) := by clear * - hs3993; omega
    clear A4008
    have l4012 := L0 (1) (s 5 + q) (by clear * - hs3993; omega) (by clear * - m0 hs4011; omega)
    have l4013 := L7 (0) (s 5 + q - 1) (by clear * - m7 hlast hs3993; omega) (by clear * - hs3993; omega)
    have A4014 := loc2t (s 6 + q)
    have w4015 := Wc (s 6) (s 6 + q) (by ring)
    have w4016 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m6 m7 hlast j3 j4 j7 p2 p3 p4 p6 p7 p0 g3 g4 g7 hs3987 w3992 l3995 w3997 w3998 hs3999 l4000 l4001 w4015 w4016 A4014; rcases A4014 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4017 := L5 (0) (s 0 + q) (by clear * - hs3987; omega) (by clear * - m5 hs3987; omega)
    have l4018 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3987; omega) (by clear * - hs3987; omega)
    have A4019 := loc2t (s 2 + q)
    have w4020 := Wc (s 2) (s 2 + q) (by ring)
    have w4021 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4022 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j3 j4 j7 p3 p4 p7 p0 g3 g4 g7 w3986 hs3987 l4018 w4020 A4019; rcases A4019 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4019
    have l4023 := L5 (0) (s 2 + q) (by clear * - hs4022; omega) (by clear * - hs4022; omega)
    have l4024 := L5 (0) (s 2 + q - 1) (by clear * - hs4022; omega) (by clear * - hs4022; omega)
    have A4025 := loc2t (s 1 + q)
    have w4026 := Wc (s 1) (s 1 + q) (by ring)
    have w4027 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4028 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs3987 hs4022; omega
    clear A4025
    have l4029 := L5 (0) (s 1 + q) (by clear * - hs4028; omega) (by clear * - hs4028; omega)
    have l4030 := L5 (0) (s 1 + q - 1) (by clear * - hs4028; omega) (by clear * - hs4028; omega)
    have A4031 := loc2t (s 3 + q)
    have w4032 := Wc (s 3) (s 3 + q) (by ring)
    have w4033 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4034 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m6 j3 j4 j7 p4 p7 p0 g3 g4 g7 w3986 hs3987 l4018 hs4028 w4032 w4033 A4031; rcases A4031 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4031
    have l4035 := L5 (0) (s 3 + q) (by clear * - hs4034; omega) (by clear * - hs4034; omega)
    have l4036 := L5 (0) (s 3 + q - 1) (by clear * - hs4034; omega) (by clear * - hs4034; omega)
    have A4037 := loc2t (s 5 + q)
    have w4038 := Wc (s 5) (s 5 + q) (by ring)
    have w4039 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m6 j0 j3 j4 j5 k5 p3 p4 p5 p0 g3 g4 w3985 hs3987 l4017 w4020 l4023 hs4028 w4038 w4039 A4037; rcases A4037 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4040 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4041 := loc2t (s 0 + q)
  have w4042 := Wc (s 0) (s 0 + q) (by ring)
  have w4043 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4044 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 k2 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g6 g7 w4042 w4043 A4041; rcases A4041 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4041
  rcases hs4044 with hs4044 | hs4044
  ·
    have l4045 := L2 (0) (s 0 + q) (by clear * - hs4044; omega) (by clear * - m2 hs4044; omega)
    have l4046 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs4044; omega) (by clear * - hs4044; omega)
    have A4047 := loc2t (s 2 + q)
    have w4048 := Wc (s 2) (s 2 + q) (by ring)
    have w4049 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4050 : s 2 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 j0 j3 j4 j5 j6 j7 k5 p2 p3 p4 p5 p6 p7 p0 g3 g4 g6 g7 w4042 w4043 hs4044 l4045 l4046 w4048 w4049 A4047; rcases A4047 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4047
    have l4051 := L5 (0) (s 2 + q) (by clear * - hs4050; omega) (by clear * - m5 hs4050; omega)
    have l4052 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs4050; omega) (by clear * - hs4050; omega)
    have A4053 := loc2t (s 5 + q)
    have w4054 := Wc (s 5) (s 5 + q) (by ring)
    have w4055 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m5 m6 m7 hlast j3 j4 p3 p4 p5 g3 g4 w4042 hs4044 l4045 w4048 hs4050 l4051 w4054 w4055 A4053; rcases A4053 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4056 := L5 (0) (s 0 + q) (by clear * - hs4044; omega) (by clear * - m5 hs4044; omega)
    have l4057 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4044; omega) (by clear * - hs4044; omega)
    have A4058 := loc2t (s 5 + q)
    have w4059 := Wc (s 5) (s 5 + q) (by ring)
    have w4060 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 j6 j7 p5 p6 p7 p0 g6 g7 w4043 hs4044 l4057 w4059 w4060 A4058; rcases A4058 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4061 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4062 := loc2t (s 0 + q)
  have w4063 := Wc (s 0) (s 0 + q) (by ring)
  have w4064 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4065 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k2 k6 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g7 w4063 w4064 A4062; rcases A4062 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4062
  have l4066 := L2 (0) (s 0 + q) (by clear * - hs4065; omega) (by clear * - m2 hs4065; omega)
  have l4067 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs4065; omega) (by clear * - hs4065; omega)
  have A4068 := loc2t (s 2 + q)
  have w4069 := Wc (s 2) (s 2 + q) (by ring)
  have w4070 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4071 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 k6 k7 p3 p4 p5 p6 p7 p0 g3 g4 g5 g7 w4063 hs4065 l4066 w4069 A4068; rcases A4068 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4068
  have l4072 := L2 (0) (s 2 + q) (by clear * - hs4071; omega) (by clear * - hs4071; omega)
  have l4073 := L2 (0) (s 2 + q - 1) (by clear * - hs4071; omega) (by clear * - hs4071; omega)
  have A4074 := loc2t (s 1 + q)
  have w4075 := Wc (s 1) (s 1 + q) (by ring)
  have w4076 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4077 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - m0 m1 hs4065 hs4071; omega
  clear A4074
  have l4078 := L2 (0) (s 1 + q) (by clear * - hs4077; omega) (by clear * - hs4077; omega)
  have l4079 := L2 (0) (s 1 + q - 1) (by clear * - hs4077; omega) (by clear * - hs4077; omega)
  have A4080 := loc2t (s 4 + q)
  have w4081 := Wc (s 4) (s 4 + q) (by ring)
  have w4082 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  exfalso; (clear * - hA m1 m3 m4 m5 m6 m7 hlast j1 j3 j4 p1 p2 p3 p4 g1 g3 g4 hs4065 w4070 hs4071 l4073 w4081 A4080; rcases A4080 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J8CycleWords
