import Collatz.Community.Ledger.J8CycleWordsP1
import Collatz.Community.Ledger.J8CycleWordsP2
import Collatz.Community.Ledger.J8CycleWordsP3
import Collatz.Community.Ledger.J8CycleWordsP4
import Collatz.Community.Ledger.J8CycleWordsP5
import Collatz.Community.Ledger.J8CycleWordsP6
import Collatz.Community.Ledger.J8CycleWordsP7
import Collatz.Community.Ledger.J8CycleWordsP8

/-!
# `J = 8` `{1, 2}`-cycle words: complete classification

Formalizes the classification theorem of the `J = 8` cycle-word note (extending
`n-700efe1666`, `J ≤ 7`): in the level-function model (`J8Model`), under
`2q < K < 3q` and `5q ≥ 2K - 1`, the cyclic label word `(v 0, …, v 7)` is a rotation of

* class C: `(-2, +1, -1, +1, -1, +1, -1, +1)`, or
* class B: `(+2, -1, -1, +1, -1, +1, -1, -1)`.

In particular class A `(3,2,1,2)`, every other multiset, and every label of size `≥ 3` are
excluded. Coprimality `gcd(K, q) = 1` is **not** needed. The normalized defect sums are
`C = 10` (class C) and `C = 11` (class B), minimized over basepoints (`defectSum_C_min`,
`defectSum_B_min` in the base file).

The proof: `shift` rotates indices so that `v 0` is minimal; `signsplit` splits on the signs of
`v 1, …, v 7`; each sign pattern is settled by the machine-generated case analysis of the
`J8CycleWordsP*` files.
-/

namespace J8CycleWords

set_option maxHeartbeats 1000000

theorem signsplit (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have g0 : v 0 ≤ -1 := by omega
  rcases (show v 1 ≤ -1 ∨ 1 ≤ v 1 by omega) with g1 | g1
  ·
    rcases (show v 2 ≤ -1 ∨ 1 ≤ v 2 by omega) with g2 | g2
    ·
      rcases (show v 3 ≤ -1 ∨ 1 ≤ v 3 by omega) with g3 | g3
      ·
        rcases (show v 4 ≤ -1 ∨ 1 ≤ v 4 by omega) with g4 | g4
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub2 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub6 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub10 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub20 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub24 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub39 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub49 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub59 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub63 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub107 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub122 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub155 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub165 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub180 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub190 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
      ·
        rcases (show v 4 ≤ -1 ∨ 1 ≤ v 4 by omega) with g4 | g4
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub194 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub198 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub224 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub262 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub329 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub344 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub403 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub430 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub446 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub456 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub511 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub526 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub542 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub552 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub568 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub572 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
    ·
      rcases (show v 3 ≤ -1 ∨ 1 ≤ v 3 by omega) with g3 | g3
      ·
        rcases (show v 4 ≤ -1 ∨ 1 ≤ v 4 by omega) with g4 | g4
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub576 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub580 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub606 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub632 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub669 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub707 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub879 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub934 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub955 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub970 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1139 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1192 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1255 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1282 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1339 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1361 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
      ·
        rcases (show v 4 ≤ -1 ∨ 1 ≤ v 4 by omega) with g4 | g4
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1377 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1387 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1448 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1515 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1542 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1569 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1602 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1618 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1634 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1644 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1689 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1711 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1727 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1731 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1753 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1757 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
  ·
    rcases (show v 2 ≤ -1 ∨ 1 ≤ v 2 by omega) with g2 | g2
    ·
      rcases (show v 3 ≤ -1 ∨ 1 ≤ v 3 by omega) with g3 | g3
      ·
        rcases (show v 4 ≤ -1 ∨ 1 ≤ v 4 by omega) with g4 | g4
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1761 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1765 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1791 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1817 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub1843 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub1869 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub2024 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub2055 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub2099 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub2131 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub2378 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub2546 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub2620 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub2675 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub2743 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub2764 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
      ·
        rcases (show v 4 ≤ -1 ∨ 1 ≤ v 4 by omega) with g4 | g4
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub2779 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub2794 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub2949 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub3099 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub3361 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub3462 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub3726 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub3783 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub3804 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub3837 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub3983 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4040 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4061 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4083 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4140 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4150 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
    ·
      rcases (show v 3 ≤ -1 ∨ 1 ≤ v 3 by omega) with g3 | g3
      ·
        rcases (show v 4 ≤ -1 ∨ 1 ≤ v 4 by omega) with g4 | g4
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4160 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4170 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4220 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4311 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4337 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4398 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4484 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4511 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4532 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4559 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4668 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4719 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4746 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4756 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4777 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4787 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
      ·
        rcases (show v 4 ≤ -1 ∨ 1 ≤ v 4 by omega) with g4 | g4
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4797 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4807 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4839 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4872 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4893 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4909 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub4984 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub4994 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
        ·
          rcases (show v 5 ≤ -1 ∨ 1 ≤ v 5 by omega) with g5 | g5
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub5004 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub5008 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub5047 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub5063 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
          ·
            rcases (show v 6 ≤ -1 ∨ 1 ≤ v 6 by omega) with g6 | g6
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub5073 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub5077 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
            ·
              rcases (show v 7 ≤ -1 ∨ 1 ≤ v 7 by omega) with g7 | g7
              ·
                exact sub5093 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7
              ·
                exact sub5097 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7

/-- The classification with `v 0` minimal (raw hypotheses). -/
theorem j8_classification_min (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ)
    (hq1 : 2 * q < K) (hq2 : K < 3 * q) (hA : 2 * K - 1 ≤ 5 * q)
    (hmono : ∀ j < 8, s j < s (j + 1)) (hlast : s 8 = s 0 + K)
    (hper : ∀ x, H (x + K) = H x - 1)
    (hjump : ∀ j < 8, H (s j) - H (s j - 1) = v j)
    (hflat : ∀ j < 8, ∀ x, s j < x → x < s (j + 1) → H x = H (x - 1))
    (hv : ∀ j < 8, v j ≠ 0) (hmin : ∀ j < 8, v 0 ≤ v j)
    (hW : ∀ d, H (d + q) - H d = -1 ∨ H (d + q) - H d = 0) :
    [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨
      [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  have m0 : s 0 < s 1 := hmono 0 (by norm_num)
  have j0 : H (s 0) - H (s 0 - 1) = v 0 := hjump 0 (by norm_num)
  have n0 : v 0 ≠ 0 := hv 0 (by norm_num)
  have m1 : s 1 < s 2 := hmono 1 (by norm_num)
  have j1 : H (s 1) - H (s 1 - 1) = v 1 := hjump 1 (by norm_num)
  have n1 : v 1 ≠ 0 := hv 1 (by norm_num)
  have m2 : s 2 < s 3 := hmono 2 (by norm_num)
  have j2 : H (s 2) - H (s 2 - 1) = v 2 := hjump 2 (by norm_num)
  have n2 : v 2 ≠ 0 := hv 2 (by norm_num)
  have m3 : s 3 < s 4 := hmono 3 (by norm_num)
  have j3 : H (s 3) - H (s 3 - 1) = v 3 := hjump 3 (by norm_num)
  have n3 : v 3 ≠ 0 := hv 3 (by norm_num)
  have m4 : s 4 < s 5 := hmono 4 (by norm_num)
  have j4 : H (s 4) - H (s 4 - 1) = v 4 := hjump 4 (by norm_num)
  have n4 : v 4 ≠ 0 := hv 4 (by norm_num)
  have m5 : s 5 < s 6 := hmono 5 (by norm_num)
  have j5 : H (s 5) - H (s 5 - 1) = v 5 := hjump 5 (by norm_num)
  have n5 : v 5 ≠ 0 := hv 5 (by norm_num)
  have m6 : s 6 < s 7 := hmono 6 (by norm_num)
  have j6 : H (s 6) - H (s 6 - 1) = v 6 := hjump 6 (by norm_num)
  have n6 : v 6 ≠ 0 := hv 6 (by norm_num)
  have m7 : s 7 < s 8 := hmono 7 (by norm_num)
  have j7 : H (s 7) - H (s 7 - 1) = v 7 := hjump 7 (by norm_num)
  have n7 : v 7 ≠ 0 := hv 7 (by norm_num)
  have L0 : ∀ n x : ℤ, s 0 + n * K ≤ x → x < s 1 + n * K → H x = H (s 0) - n :=
    fun n x h1 h2 => loc hper hflat 0 (by norm_num) n x h1 h2
  have L1 : ∀ n x : ℤ, s 1 + n * K ≤ x → x < s 2 + n * K → H x = H (s 1) - n :=
    fun n x h1 h2 => loc hper hflat 1 (by norm_num) n x h1 h2
  have L2 : ∀ n x : ℤ, s 2 + n * K ≤ x → x < s 3 + n * K → H x = H (s 2) - n :=
    fun n x h1 h2 => loc hper hflat 2 (by norm_num) n x h1 h2
  have L3 : ∀ n x : ℤ, s 3 + n * K ≤ x → x < s 4 + n * K → H x = H (s 3) - n :=
    fun n x h1 h2 => loc hper hflat 3 (by norm_num) n x h1 h2
  have L4 : ∀ n x : ℤ, s 4 + n * K ≤ x → x < s 5 + n * K → H x = H (s 4) - n :=
    fun n x h1 h2 => loc hper hflat 4 (by norm_num) n x h1 h2
  have L5 : ∀ n x : ℤ, s 5 + n * K ≤ x → x < s 6 + n * K → H x = H (s 5) - n :=
    fun n x h1 h2 => loc hper hflat 5 (by norm_num) n x h1 h2
  have L6 : ∀ n x : ℤ, s 6 + n * K ≤ x → x < s 7 + n * K → H x = H (s 6) - n :=
    fun n x h1 h2 => loc hper hflat 6 (by norm_num) n x h1 h2
  have L7 : ∀ n x : ℤ, s 7 + n * K ≤ x → x < (s 0 + K) + n * K → H x = H (s 7) - n :=
    fun n x h1 h2 => loc hper hflat 7 (by norm_num) n x h1 (by rw [hlast]; exact h2)

  have Wc : ∀ d e : ℤ, d + q = e → -1 ≤ H e - H d ∧ H e - H d ≤ 0 := by
    intro d e he; subst he; rcases hW d with h | h <;> omega
  have p0 : H (s 0 - 1) = H (s 7) - (-1) := L7 (-1) _ (by omega) (by omega)
  have p1 : H (s 1 - 1) = H (s 0) - 0 := L0 0 _ (by omega) (by omega)
  have p2 : H (s 2 - 1) = H (s 1) - 0 := L1 0 _ (by omega) (by omega)
  have p3 : H (s 3 - 1) = H (s 2) - 0 := L2 0 _ (by omega) (by omega)
  have p4 : H (s 4 - 1) = H (s 3) - 0 := L3 0 _ (by omega) (by omega)
  have p5 : H (s 5 - 1) = H (s 4) - 0 := L4 0 _ (by omega) (by omega)
  have p6 : H (s 6 - 1) = H (s 5) - 0 := L5 0 _ (by omega) (by omega)
  have p7 : H (s 7 - 1) = H (s 6) - 0 := L6 0 _ (by omega) (by omega)
  have k1 : v 0 ≤ v 1 := hmin 1 (by norm_num)
  have k2 : v 0 ≤ v 2 := hmin 2 (by norm_num)
  have k3 : v 0 ≤ v 3 := hmin 3 (by norm_num)
  have k4 : v 0 ≤ v 4 := hmin 4 (by norm_num)
  have k5 : v 0 ≤ v 5 := hmin 5 (by norm_num)
  have k6 : v 0 ≤ v 6 := hmin 6 (by norm_num)
  have k7 : v 0 ≤ v 7 := hmin 7 (by norm_num)
  have loc2t : ∀ x : ℤ, x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨
      (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 7) - (-1)) ∨
      (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨
      (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨
      (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨
      (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨
      (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨
      (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨
      (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨
      (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨
      (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨
      (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨
      (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨
      (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨
      (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨
      (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨
      (s 7 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨
      (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 7) - (0)) ∨
      (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨
      (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨
      (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨
      (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨
      (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨
      (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨
      (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨
      (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨
      (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨
      (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨
      (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨
      (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨
      (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨
      (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨
      (s 7 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) := by
    intro x
    rcases lt_or_ge x (s 0 + (0) * K) with h | h
    · exact Or.inl h
    rcases eq_or_lt_of_le h with h | h
    · have := L0 (0) x (by omega) (by omega); have := L7 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
    rcases lt_or_ge x (s 1 + (0) * K) with h' | h'
    · have := L0 (0) x (by omega) (by omega); have := L0 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L1 (0) x (by omega) (by omega); have := L0 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
    rcases lt_or_ge x (s 2 + (0) * K) with h' | h'
    · have := L1 (0) x (by omega) (by omega); have := L1 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L2 (0) x (by omega) (by omega); have := L1 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))
    rcases lt_or_ge x (s 3 + (0) * K) with h' | h'
    · have := L2 (0) x (by omega) (by omega); have := L2 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L3 (0) x (by omega) (by omega); have := L2 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))
    rcases lt_or_ge x (s 4 + (0) * K) with h' | h'
    · have := L3 (0) x (by omega) (by omega); have := L3 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L4 (0) x (by omega) (by omega); have := L3 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))
    rcases lt_or_ge x (s 5 + (0) * K) with h' | h'
    · have := L4 (0) x (by omega) (by omega); have := L4 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L5 (0) x (by omega) (by omega); have := L4 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))
    rcases lt_or_ge x (s 6 + (0) * K) with h' | h'
    · have := L5 (0) x (by omega) (by omega); have := L5 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L6 (0) x (by omega) (by omega); have := L5 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))
    rcases lt_or_ge x (s 7 + (0) * K) with h' | h'
    · have := L6 (0) x (by omega) (by omega); have := L6 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L7 (0) x (by omega) (by omega); have := L6 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))
    rcases lt_or_ge x (s 0 + (1) * K) with h' | h'
    · have := L7 (0) x (by omega) (by omega); have := L7 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L0 (1) x (by omega) (by omega); have := L7 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))
    rcases lt_or_ge x (s 1 + (1) * K) with h' | h'
    · have := L0 (1) x (by omega) (by omega); have := L0 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L1 (1) x (by omega) (by omega); have := L0 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))
    rcases lt_or_ge x (s 2 + (1) * K) with h' | h'
    · have := L1 (1) x (by omega) (by omega); have := L1 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L2 (1) x (by omega) (by omega); have := L1 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))))
    rcases lt_or_ge x (s 3 + (1) * K) with h' | h'
    · have := L2 (1) x (by omega) (by omega); have := L2 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L3 (1) x (by omega) (by omega); have := L2 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))))))
    rcases lt_or_ge x (s 4 + (1) * K) with h' | h'
    · have := L3 (1) x (by omega) (by omega); have := L3 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L4 (1) x (by omega) (by omega); have := L3 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))))))))
    rcases lt_or_ge x (s 5 + (1) * K) with h' | h'
    · have := L4 (1) x (by omega) (by omega); have := L4 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L5 (1) x (by omega) (by omega); have := L4 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))))))))))
    rcases lt_or_ge x (s 6 + (1) * K) with h' | h'
    · have := L5 (1) x (by omega) (by omega); have := L5 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L6 (1) x (by omega) (by omega); have := L5 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))))))))))))
    rcases lt_or_ge x (s 7 + (1) * K) with h' | h'
    · have := L6 (1) x (by omega) (by omega); have := L6 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L7 (1) x (by omega) (by omega); have := L6 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))))))))))))))
    rcases lt_or_ge x (s 0 + (2) * K) with h' | h'
    · have := L7 (1) x (by omega) (by omega); have := L7 (1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))))))))))))))
    exact Or.inr (Or.inl h')
  have loc2u : ∀ x : ℤ, x < s 0 + (-1) * K ∨ s 0 + (1) * K ≤ x ∨
      (x = s 0 + (-1) * K ∧ H x = H (s 0) - (-1) ∧ H (x - 1) = H (s 7) - (-2)) ∨
      (s 0 + (-1) * K < x ∧ x < s 1 + (-1) * K ∧ H x = H (s 0) - (-1) ∧ H (x - 1) = H (s 0) - (-1)) ∨
      (x = s 1 + (-1) * K ∧ H x = H (s 1) - (-1) ∧ H (x - 1) = H (s 0) - (-1)) ∨
      (s 1 + (-1) * K < x ∧ x < s 2 + (-1) * K ∧ H x = H (s 1) - (-1) ∧ H (x - 1) = H (s 1) - (-1)) ∨
      (x = s 2 + (-1) * K ∧ H x = H (s 2) - (-1) ∧ H (x - 1) = H (s 1) - (-1)) ∨
      (s 2 + (-1) * K < x ∧ x < s 3 + (-1) * K ∧ H x = H (s 2) - (-1) ∧ H (x - 1) = H (s 2) - (-1)) ∨
      (x = s 3 + (-1) * K ∧ H x = H (s 3) - (-1) ∧ H (x - 1) = H (s 2) - (-1)) ∨
      (s 3 + (-1) * K < x ∧ x < s 4 + (-1) * K ∧ H x = H (s 3) - (-1) ∧ H (x - 1) = H (s 3) - (-1)) ∨
      (x = s 4 + (-1) * K ∧ H x = H (s 4) - (-1) ∧ H (x - 1) = H (s 3) - (-1)) ∨
      (s 4 + (-1) * K < x ∧ x < s 5 + (-1) * K ∧ H x = H (s 4) - (-1) ∧ H (x - 1) = H (s 4) - (-1)) ∨
      (x = s 5 + (-1) * K ∧ H x = H (s 5) - (-1) ∧ H (x - 1) = H (s 4) - (-1)) ∨
      (s 5 + (-1) * K < x ∧ x < s 6 + (-1) * K ∧ H x = H (s 5) - (-1) ∧ H (x - 1) = H (s 5) - (-1)) ∨
      (x = s 6 + (-1) * K ∧ H x = H (s 6) - (-1) ∧ H (x - 1) = H (s 5) - (-1)) ∨
      (s 6 + (-1) * K < x ∧ x < s 7 + (-1) * K ∧ H x = H (s 6) - (-1) ∧ H (x - 1) = H (s 6) - (-1)) ∨
      (x = s 7 + (-1) * K ∧ H x = H (s 7) - (-1) ∧ H (x - 1) = H (s 6) - (-1)) ∨
      (s 7 + (-1) * K < x ∧ x < s 0 + (0) * K ∧ H x = H (s 7) - (-1) ∧ H (x - 1) = H (s 7) - (-1)) ∨
      (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 7) - (-1)) ∨
      (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨
      (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨
      (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨
      (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨
      (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨
      (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨
      (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨
      (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨
      (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨
      (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨
      (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨
      (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨
      (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨
      (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨
      (s 7 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) := by
    intro x
    rcases lt_or_ge x (s 0 + (-1) * K) with h | h
    · exact Or.inl h
    rcases eq_or_lt_of_le h with h | h
    · have := L0 (-1) x (by omega) (by omega); have := L7 (-2) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
    rcases lt_or_ge x (s 1 + (-1) * K) with h' | h'
    · have := L0 (-1) x (by omega) (by omega); have := L0 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L1 (-1) x (by omega) (by omega); have := L0 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
    rcases lt_or_ge x (s 2 + (-1) * K) with h' | h'
    · have := L1 (-1) x (by omega) (by omega); have := L1 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L2 (-1) x (by omega) (by omega); have := L1 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))
    rcases lt_or_ge x (s 3 + (-1) * K) with h' | h'
    · have := L2 (-1) x (by omega) (by omega); have := L2 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L3 (-1) x (by omega) (by omega); have := L2 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))
    rcases lt_or_ge x (s 4 + (-1) * K) with h' | h'
    · have := L3 (-1) x (by omega) (by omega); have := L3 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L4 (-1) x (by omega) (by omega); have := L3 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))
    rcases lt_or_ge x (s 5 + (-1) * K) with h' | h'
    · have := L4 (-1) x (by omega) (by omega); have := L4 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L5 (-1) x (by omega) (by omega); have := L4 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))
    rcases lt_or_ge x (s 6 + (-1) * K) with h' | h'
    · have := L5 (-1) x (by omega) (by omega); have := L5 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L6 (-1) x (by omega) (by omega); have := L5 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))
    rcases lt_or_ge x (s 7 + (-1) * K) with h' | h'
    · have := L6 (-1) x (by omega) (by omega); have := L6 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L7 (-1) x (by omega) (by omega); have := L6 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))
    rcases lt_or_ge x (s 0 + (0) * K) with h' | h'
    · have := L7 (-1) x (by omega) (by omega); have := L7 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L0 (0) x (by omega) (by omega); have := L7 (-1) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))
    rcases lt_or_ge x (s 1 + (0) * K) with h' | h'
    · have := L0 (0) x (by omega) (by omega); have := L0 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L1 (0) x (by omega) (by omega); have := L0 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))
    rcases lt_or_ge x (s 2 + (0) * K) with h' | h'
    · have := L1 (0) x (by omega) (by omega); have := L1 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L2 (0) x (by omega) (by omega); have := L1 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))))
    rcases lt_or_ge x (s 3 + (0) * K) with h' | h'
    · have := L2 (0) x (by omega) (by omega); have := L2 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L3 (0) x (by omega) (by omega); have := L2 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))))))
    rcases lt_or_ge x (s 4 + (0) * K) with h' | h'
    · have := L3 (0) x (by omega) (by omega); have := L3 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L4 (0) x (by omega) (by omega); have := L3 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))))))))
    rcases lt_or_ge x (s 5 + (0) * K) with h' | h'
    · have := L4 (0) x (by omega) (by omega); have := L4 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L5 (0) x (by omega) (by omega); have := L4 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))))))))))
    rcases lt_or_ge x (s 6 + (0) * K) with h' | h'
    · have := L5 (0) x (by omega) (by omega); have := L5 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L6 (0) x (by omega) (by omega); have := L5 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))))))))))))
    rcases lt_or_ge x (s 7 + (0) * K) with h' | h'
    · have := L6 (0) x (by omega) (by omega); have := L6 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))))))))))))
    replace h := h'
    rcases eq_or_lt_of_le h with h | h
    · have := L7 (0) x (by omega) (by omega); have := L6 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))))))))))))))))))))))
    rcases lt_or_ge x (s 0 + (1) * K) with h' | h'
    · have := L7 (0) x (by omega) (by omega); have := L7 (0) (x - 1) (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))))))))))))))))
    exact Or.inr (Or.inl h')
  exact signsplit K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩

/-- The level-function model of a `J = 8` cycle word: jumps at `s 0 < ⋯ < s 7 < s 8 = s 0 + K`
with nonzero labels `v j`, a level function `H` that drops by `1` per period and is flat between
jumps, and the window condition `(W)`: every `q`-window `H (d + q) - H d` is `-1` or `0`. -/
structure J8Model (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) : Prop where
  mono : ∀ j < 8, s j < s (j + 1)
  last : s 8 = s 0 + K
  per : ∀ x, H (x + K) = H x - 1
  jump : ∀ j < 8, H (s j) - H (s j - 1) = v j
  flat : ∀ j < 8, ∀ x, s j < x → x < s (j + 1) → H x = H (x - 1)
  nz : ∀ j < 8, v j ≠ 0
  win : ∀ d, H (d + q) - H d = -1 ∨ H (d + q) - H d = 0

/-- Periodic extension of the jump positions. -/
def ext (K : ℤ) (s : ℕ → ℤ) (m : ℕ) : ℤ := s (m % 8) + ((m / 8 : ℕ) : ℤ) * K

theorem ext_succ {K q : ℤ} {s v : ℕ → ℤ} {H : ℤ → ℤ} (h : J8Model K q s v H) (a : ℕ) :
    ext K s (a + 1) = s (a % 8 + 1) + ((a / 8 : ℕ) : ℤ) * K := by
  unfold ext
  rcases (show ((a + 1) % 8 = a % 8 + 1 ∧ (a + 1) / 8 = a / 8) ∨
      ((a + 1) % 8 = 0 ∧ (a + 1) / 8 = a / 8 + 1 ∧ a % 8 = 7) by omega) with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h1, h2]
  · rw [h1, h2, h3, show (7 : ℕ) + 1 = 8 from rfl, h.last]; push_cast; ring

theorem shift {K q : ℤ} {s v : ℕ → ℤ} {H : ℤ → ℤ} (h : J8Model K q s v H) (j0 : ℕ) :
    J8Model K q (fun m => ext K s (m + j0)) (fun m => v ((m + j0) % 8)) H where
  mono := by
    intro j hj
    show ext K s (j + j0) < ext K s (j + 1 + j0)
    rw [show j + 1 + j0 = (j + j0) + 1 by ring, ext_succ h]
    unfold ext
    have := h.mono ((j + j0) % 8) (Nat.mod_lt _ (by norm_num))
    linarith
  last := by
    show ext K s (8 + j0) = ext K s (0 + j0) + K
    unfold ext
    rw [show (8 + j0) % 8 = (0 + j0) % 8 by omega, show (8 + j0) / 8 = (0 + j0) / 8 + 1 by omega]
    push_cast; ring
  per := h.per
  jump := by
    intro j _
    show H (ext K s (j + j0)) - H (ext K s (j + j0) - 1) = v ((j + j0) % 8)
    unfold ext
    have e1 := per_int h.per ((((j + j0) / 8 : ℕ) : ℤ)) (s ((j + j0) % 8))
    have e2 := per_int h.per ((((j + j0) / 8 : ℕ) : ℤ)) (s ((j + j0) % 8) - 1)
    rw [show s ((j + j0) % 8) + (((j + j0) / 8 : ℕ) : ℤ) * K - 1 =
      s ((j + j0) % 8) - 1 + (((j + j0) / 8 : ℕ) : ℤ) * K by ring, e1, e2]
    have := h.jump ((j + j0) % 8) (Nat.mod_lt _ (by norm_num))
    linarith
  flat := by
    intro j _ x h1 h2
    change ext K s (j + j0) < x at h1
    change x < ext K s (j + 1 + j0) at h2
    rw [show j + 1 + j0 = (j + j0) + 1 by ring, ext_succ h] at h2
    unfold ext at h1
    set n : ℤ := (((j + j0) / 8 : ℕ) : ℤ)
    have e1 := per_int h.per n (x - n * K)
    have e2 := per_int h.per n (x - n * K - 1)
    rw [sub_add_cancel] at e1
    rw [show x - n * K - 1 + n * K = x - 1 by ring] at e2
    rw [e1, e2, h.flat ((j + j0) % 8) (Nat.mod_lt _ (by norm_num)) (x - n * K) (by linarith)
      (by linarith), show x - n * K - 1 = x - n * K - 1 from rfl]
  nz := fun j _ => h.nz _ (Nat.mod_lt _ (by norm_num))
  win := h.win


/-- **`J = 8` classification.** Under `2q < K < 3q` and `5q ≥ 2K - 1`, every `J = 8` word in the
level-function model is a rotation of class C `(-2,1,-1,1,-1,1,-1,1)` or class B
`(2,-1,-1,1,-1,1,-1,-1)`. -/
theorem j8_classification (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ)
    (hq1 : 2 * q < K) (hq2 : K < 3 * q) (hA : 2 * K - 1 ≤ 5 * q) (h : J8Model K q s v H) :
    [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨
      [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image (Finset.range 8) v ⟨0, by simp⟩
  rw [Finset.mem_range] at hj0
  have h' := shift h j0
  have r := j8_classification_min K q _ _ H hq1 hq2 hA h'.mono h'.last h'.per h'.jump h'.flat
    h'.nz (fun j hj => by
      show v ((0 + j0) % 8) ≤ v ((j + j0) % 8)
      rw [zero_add, Nat.mod_eq_of_lt hj0]
      exact hmin _ (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))) h'.win
  have e : [v ((0 + j0) % 8), v ((1 + j0) % 8), v ((2 + j0) % 8), v ((3 + j0) % 8),
      v ((4 + j0) % 8), v ((5 + j0) % 8), v ((6 + j0) % 8), v ((7 + j0) % 8)] =
      [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7].rotate j0 := by
    interval_cases j0 <;> rfl
  have hr : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r
      [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7].rotate j0 := ⟨j0, rfl⟩
  rw [← e] at hr
  exact r.imp hr.trans hr.trans


/-- The classification together with the defect sums: class C words have minimal normalized
defect sum `10`, class B words `11`. -/
theorem j8_classification_defect (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ)
    (hq1 : 2 * q < K) (hq2 : K < 3 * q) (hA : 2 * K - 1 ≤ 5 * q) (h : J8Model K q s v H) :
    ([v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∧ defectSum wordC = 10 ∧
        ∀ k < 8, 10 ≤ defectSum (wordC.rotate k)) ∨
      ([v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB ∧ defectSum (wordB.rotate 7) = 11 ∧
        ∀ k < 8, 11 ≤ defectSum (wordB.rotate k)) :=
  (j8_classification K q s v H hq1 hq2 hA h).imp
    (fun hc => ⟨hc, defectSum_C, defectSum_C_min⟩) (fun hb => ⟨hb, defectSum_B, defectSum_B_min⟩)

end J8CycleWords
