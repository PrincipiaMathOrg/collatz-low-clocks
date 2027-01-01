import Collatz.Community.Ledger.J10CycleWordsLoc3

/-!
# `J = 10` cycle words: generated case analysis, part 4

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
--+---+-++, --+---++--, --+---++-+, --+---+++-, --+---++++, --+--+----, --+--+---+, --+--+--+-, --+--+--++, --+--+-+--, --+--+-+-+ of the labels `(v 0, …, v 9)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J10CycleWords

set_option maxHeartbeats 4000000

theorem sub3001601 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3001602 := loc2t (s 2 + q)
  have w3001603 := Wc (s 2) (s 2 + q) (by ring)
  have w3001604 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs3001605 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) ∨ s 2 + q = (s 9 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by have hR := rT_6_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001602 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w3001604 hR; omega); (next => clear * - j2 g2 w3001604 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 p4 g2 g4 w3001603 w3001604 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3001603 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w3001603 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w3001603 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p7 g2 g7 w3001603 w3001604 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3001604 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3001604 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 p2 g2 w3001603 hR; omega); (next => clear * - j2 p2 g2 w3001603 hR; omega)
  clear A3001602
  rcases hs3001605 with hs3001605 | hs3001605 | hs3001605 | hs3001605 | hs3001605 | hs3001605 | hs3001605 | hs3001605
  ·
    have l3001606 := L3 (0) (s 2 + q) (by clear * - hs3001605; omega) (by clear * - hs3001605; omega)
    have l3001607 := L3 (0) (s 2 + q - 1) (by clear * - hs3001605; omega) (by clear * - hs3001605; omega)
    have A3001608 := loc2u (s 6 - q)
    have w3001609 := Wc (s 6 - q) (s 6) (by ring)
    have w3001610 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs3001611 : ((s 4 + 0 * K) < s 6 - q ∧ s 6 - q < (s 5 + 0 * K)) := by have hR := rU_26_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001608 (by clear * - m4 m5 hs3001605; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j4 j5 p4 p5 p6 g2 g4 g5 w3001604 l3001607 w3001610 hR; omega); (next => clear * - j2 j4 j5 p4 p5 p6 g2 g4 g5 w3001604 l3001607 w3001610 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3001610 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3001610 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 p6 g6 w3001609 hR; omega); (next => clear * - j6 p6 g6 w3001609 hR; omega)
    clear A3001608
    have l3001612 := L4 (0) (s 6 - q) (by clear * - hs3001611; omega) (by clear * - hs3001611; omega)
    have l3001613 := L4 (0) (s 6 - q - 1) (by clear * - hs3001611; omega) (by clear * - hs3001611; omega)
    have A3001614 := loc2t (s 6 + q)
    have w3001615 := Wc (s 6) (s 6 + q) (by ring)
    have w3001616 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001614 (by clear * - hA m0 m1 m6 m7 m8 m9 hlast hs3001605 hs3001611; omega) (by clear * - m0 m1 m6 m7 m8 m9 hlast hs3001605; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j4 p4 g2 g4 w3001604 l3001607 w3001609 l3001612 w3001615 hR; omega); (next => clear * - j2 j4 p4 g2 g4 w3001604 l3001607 w3001610 l3001613 w3001616 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3001616 hR; omega))
  ·
    have l3001617 := L6 (0) (s 2 + q) (by clear * - hs3001605; omega) (by clear * - m6 hs3001605; omega)
    have l3001618 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs3001605; omega) (by clear * - hs3001605; omega)
    have A3001619 := loc2t (s 6 + q)
    have w3001620 := Wc (s 6) (s 6 + q) (by ring)
    have w3001621 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3001622 : s 6 + q = (s 8 + 0 * K) := by have hR := rT_14_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001619 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3001605; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001603 l3001617 w3001621 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001603 l3001617 w3001621 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001603 l3001617 w3001620 w3001621 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001603 l3001617 w3001620 w3001621 hR; omega); (next => clear * - j0 j1 j7 j8 k7 p1 p2 p6 p7 p8 p0 g1 g8 w3001604 l3001618 w3001620 w3001621 hR; omega); (next => clear * - j0 j1 p1 p2 p6 p0 g0 g1 w3001604 l3001618 w3001621 hR; omega); (next => clear * - j0 j1 p1 p2 p6 p0 g0 g1 w3001604 l3001618 w3001621 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001603 l3001617 w3001620 w3001621 hR; omega); (next => clear * - j1 j3 j4 j5 p1 p3 p4 p5 p6 g1 g3 g4 g5 w3001603 l3001617 w3001620 w3001621 hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w3001603 w3001604 l3001617 l3001618 w3001620 hR; omega)
    clear A3001619
    have l3001623 := L8 (0) (s 6 + q) (by clear * - hs3001622; omega) (by clear * - m8 hs3001622; omega)
    have l3001624 := L7 (0) (s 6 + q - 1) (by clear * - m7 hs3001622; omega) (by clear * - hs3001622; omega)
    have A3001625 := loc2t (s 3 + q)
    have w3001626 := Wc (s 3) (s 3 + q) (by ring)
    have w3001627 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3001628 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001625 (by clear * - m2 hs3001605; omega) (by clear * - m3 m4 m5 hs3001622; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3001621 l3001624 w3001626 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3001621 l3001624 w3001626 hR; omega)
    clear A3001625
    have l3001629 := L6 (0) (s 3 + q) (by clear * - hs3001628; omega) (by clear * - hs3001628; omega)
    have l3001630 := L6 (0) (s 3 + q - 1) (by clear * - hs3001628; omega) (by clear * - hs3001628; omega)
    have A3001631 := loc2t (s 4 + q)
    have w3001632 := Wc (s 4) (s 4 + q) (by ring)
    have w3001633 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3001634 : s 4 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001631 (by clear * - m3 hs3001628; omega) (by clear * - m4 m5 hs3001622; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w3001603 l3001617 w3001632 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j5 p5 p6 g4 g5 w3001621 l3001624 w3001633 hR; omega)
    clear A3001631
    have l3001635 := L7 (0) (s 4 + q) (by clear * - hs3001634; omega) (by clear * - m4 m5 hs3001622; omega)
    have l3001636 := L6 (0) (s 4 + q - 1) (by clear * - m3 hs3001628; omega) (by clear * - hs3001634; omega)
    have A3001637 := loc2t (s 5 + q)
    have w3001638 := Wc (s 5) (s 5 + q) (by ring)
    have w3001639 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3001640 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - m4 m5 hs3001622 hs3001634; omega
    clear A3001637
    have l3001641 := L7 (0) (s 5 + q) (by clear * - hs3001640; omega) (by clear * - hs3001640; omega)
    have l3001642 := L7 (0) (s 5 + q - 1) (by clear * - hs3001640; omega) (by clear * - hs3001640; omega)
    have A3001643 := loc2t (s 8 + q)
    have w3001644 := Wc (s 8) (s 8 + q) (by ring)
    have w3001645 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs3001646 : ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) := by have hR := rT_26_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001643 (by clear * - hA m2 m3 m4 hs3001605 hs3001622 hs3001640; omega) (by clear * - m0 m1 m8 m9 hlast hs3001605; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p8 g3 g4 w3001632 l3001635 w3001645 hR; omega); (next => clear * - j3 j4 p3 p4 p8 g3 g4 w3001632 l3001635 w3001645 hR; omega); (next => clear * - j4 j5 p4 p5 p6 p8 g4 g5 w3001621 l3001624 w3001645 hR; omega); (next => clear * - j4 j5 p4 p5 p6 p8 g4 g5 w3001621 l3001624 w3001645 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w3001603 l3001617 w3001620 l3001623 w3001644 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w3001603 l3001617 w3001620 l3001623 w3001644 hR; omega)
    clear A3001643
    have l3001647 := L4 (1) (s 8 + q) (by clear * - hs3001646; omega) (by clear * - hs3001646; omega)
    have l3001648 := L4 (1) (s 8 + q - 1) (by clear * - hs3001646; omega) (by clear * - hs3001646; omega)
    have A3001649 := loc2t (s 0 + q)
    have w3001650 := Wc (s 0) (s 0 + q) (by ring)
    have w3001651 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001649 (by clear * - m8 m9 hlast hs3001646; omega) (by clear * - m0 m1 hs3001605; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j3 j4 j7 k7 p1 p2 p3 p4 p6 p7 g1 g3 g4 w3001603 w3001604 l3001617 l3001618 w3001621 l3001624 w3001651 hR; omega); (next => clear * - j0 j1 j3 j4 j7 k7 p1 p2 p3 p4 p6 p7 g1 g3 g4 w3001603 w3001604 l3001617 l3001618 w3001621 l3001624 w3001651 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w3001604 l3001618 w3001651 hR; omega))
  ·
    have l3001652 := L6 (0) (s 2 + q) (by clear * - hs3001605; omega) (by clear * - hs3001605; omega)
    have l3001653 := L6 (0) (s 2 + q - 1) (by clear * - hs3001605; omega) (by clear * - hs3001605; omega)
    have A3001654 := loc2t (s 6 + q)
    have w3001655 := Wc (s 6) (s 6 + q) (by ring)
    have w3001656 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3001657 : s 6 + q = (s 8 + 0 * K) := by have hR := rT_14_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001654 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3001605; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001603 l3001652 w3001656 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001603 l3001652 w3001656 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001603 l3001652 w3001655 w3001656 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001603 l3001652 w3001655 w3001656 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3001604 l3001653 w3001655 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3001604 l3001653 w3001655 hR; omega); (next => clear * - j0 j3 j4 j5 p3 p4 p5 p6 p0 g0 g3 g4 g5 w3001603 l3001652 w3001655 w3001656 hR; omega); (next => clear * - j1 j3 j4 j5 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 w3001603 w3001604 l3001652 l3001653 w3001656 hR; omega); (next => clear * - j1 j3 j4 j5 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 w3001603 w3001604 l3001652 l3001653 w3001656 hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 p6 g3 g4 g5 w3001603 w3001604 l3001652 l3001653 w3001656 hR; omega)
    clear A3001654
    have l3001658 := L8 (0) (s 6 + q) (by clear * - hs3001657; omega) (by clear * - m8 hs3001657; omega)
    have l3001659 := L7 (0) (s 6 + q - 1) (by clear * - m7 hs3001657; omega) (by clear * - hs3001657; omega)
    have A3001660 := loc2t (s 0 + q)
    have w3001661 := Wc (s 0) (s 0 + q) (by ring)
    have w3001662 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_2_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001660 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 hs3001605; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j7 k7 p3 p4 p5 p6 p7 g3 g4 g5 w3001603 l3001652 w3001656 l3001659 w3001662 hR; omega); (next => clear * - j0 j3 j4 j5 j7 k7 p3 p4 p5 p6 p7 g3 g4 g5 w3001603 l3001652 w3001656 l3001659 w3001662 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3001662 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3001662 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j7 k7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g5 w3001603 w3001604 l3001652 l3001653 w3001656 l3001659 w3001662 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j7 k7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g5 w3001603 w3001604 l3001652 l3001653 w3001656 l3001659 w3001662 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w3001603 w3001604 l3001652 l3001653 w3001662 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w3001603 w3001604 l3001652 l3001653 w3001662 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 g1 g3 g4 w3001603 w3001604 l3001652 l3001653 w3001661 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 g0 g1 g3 g4 w3001603 w3001604 l3001652 l3001653 w3001662 hR; omega); (next => clear * - j1 j3 j4 j5 p1 p2 p3 p4 p5 g1 g3 g4 g5 w3001603 w3001604 l3001652 l3001653 w3001661 hR; omega); (next => clear * - j0 j1 j3 j4 j5 p1 p2 p3 p4 p5 g0 g1 g3 g4 g5 w3001603 w3001604 l3001652 l3001653 w3001662 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w3001604 l3001653 w3001662 hR; omega))
  ·
    have l3001663 := L7 (0) (s 2 + q) (by clear * - hs3001605; omega) (by clear * - hs3001605; omega)
    have l3001664 := L7 (0) (s 2 + q - 1) (by clear * - hs3001605; omega) (by clear * - hs3001605; omega)
    have A3001665 := loc2t (s 0 + q)
    have w3001666 := Wc (s 0) (s 0 + q) (by ring)
    have w3001667 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3001668 : s 0 + q = (s 7 + 0 * K) := by have hR := rT_2_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001665 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 hs3001605; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j8 j9 k1 p1 p2 p8 p9 p0 g2 g8 g9 w3001603 l3001663 w3001667 hR; omega); (next => clear * - j2 j8 j9 p2 p8 p9 p0 g2 g8 g9 w3001603 l3001663 w3001666 w3001667 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3001667 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3001667 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3001603 l3001663 w3001667 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3001603 l3001663 w3001667 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w3001603 w3001604 l3001663 l3001664 w3001667 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w3001603 w3001604 l3001663 l3001664 w3001667 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 g1 g3 g4 w3001603 w3001604 l3001663 l3001664 w3001666 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 g0 g1 g3 g4 w3001603 w3001604 l3001663 l3001664 w3001667 hR; omega); (next => clear * - j1 j3 j4 j5 p1 p2 p3 p4 p5 g1 g3 g4 g5 w3001603 w3001604 l3001663 l3001664 w3001666 hR; omega); (next => clear * - j0 j1 j3 j4 j5 p1 p2 p3 p4 p5 g0 g1 g3 g4 g5 w3001603 w3001604 l3001663 l3001664 w3001667 hR; omega); (next => clear * - j0 j1 j2 j8 j9 k1 p1 p2 p8 p9 p0 g2 g8 g9 w3001603 l3001663 w3001666 w3001667 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w3001604 l3001664 w3001667 hR; omega)
    clear A3001665
    have l3001669 := L7 (0) (s 0 + q) (by clear * - hs3001668; omega) (by clear * - m0 m1 hs3001605; omega)
    have l3001670 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3001668; omega) (by clear * - hs3001668; omega)
    have A3001671 := loc2t (s 1 + q)
    have w3001672 := Wc (s 1) (s 1 + q) (by ring)
    have w3001673 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3001674 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 hs3001605 hs3001668; omega
    clear A3001671
    have l3001675 := L7 (0) (s 1 + q) (by clear * - hs3001674; omega) (by clear * - hs3001674; omega)
    have l3001676 := L7 (0) (s 1 + q - 1) (by clear * - hs3001674; omega) (by clear * - hs3001674; omega)
    have A3001677 := loc2t (s 3 + q)
    have w3001678 := Wc (s 3) (s 3 + q) (by ring)
    have w3001679 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3001680 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001677 (by clear * - m1 m2 hs3001674; omega) (by clear * - hq1 m3 m4 m5 m6 hs3001668; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j8 p3 p8 g3 g8 w3001603 l3001663 w3001678 hR; omega); (next => clear * - j3 j8 p3 p8 g3 g8 w3001603 l3001663 w3001678 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w3001603 w3001604 l3001663 l3001664 w3001678 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w3001603 w3001604 l3001663 l3001664 w3001678 hR; omega)
    clear A3001677
    have l3001681 := L7 (0) (s 3 + q) (by clear * - hs3001680; omega) (by clear * - hs3001680; omega)
    have l3001682 := L7 (0) (s 3 + q - 1) (by clear * - hs3001680; omega) (by clear * - hs3001680; omega)
    have A3001683 := loc2t (s 4 + q)
    have w3001684 := Wc (s 4) (s 4 + q) (by ring)
    have w3001685 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001683 (by clear * - m1 m2 m3 hs3001674; omega) (by clear * - hq1 m4 m5 m6 hs3001668; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w3001603 l3001663 w3001684 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w3001678 l3001681 w3001684 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w3001678 l3001681 w3001684 hR; omega); (next => clear * - j0 j1 j4 p1 p2 p4 p0 g0 g1 g4 w3001604 l3001664 w3001678 l3001681 w3001684 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p4 p0 g0 g1 g3 w3001603 w3001604 l3001663 l3001664 w3001685 hR; omega))
  ·
    have l3001686 := L8 (0) (s 2 + q) (by clear * - hs3001605; omega) (by clear * - m8 hs3001605; omega)
    have l3001687 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs3001605; omega) (by clear * - hs3001605; omega)
    have A3001688 := loc2u (s 8 - q)
    have w3001689 := Wc (s 8 - q) (s 8) (by ring)
    have w3001690 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs3001691 : s 8 - q = (s 2 + 0 * K) := by clear * - hs3001605; omega
    clear A3001688
    have l3001692 := L2 (0) (s 8 - q) (by clear * - hs3001605; omega) (by clear * - m2 hs3001605; omega)
    have l3001693 := L1 (0) (s 8 - q - 1) (by clear * - m1 hs3001605; omega) (by clear * - hs3001605; omega)
    have A3001694 := loc2t (s 6 + q)
    have w3001695 := Wc (s 6) (s 6 + q) (by ring)
    have w3001696 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3001697 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001694 (by clear * - m2 m3 m4 m5 hs3001605; omega) (by clear * - hq1 m6 m7 hs3001605; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001603 l3001686 w3001696 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001603 l3001686 w3001696 hR; omega); (next => clear * - j0 j1 j6 j7 k7 p1 p2 p7 p0 g1 g6 w3001604 l3001687 w3001696 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w3001695 w3001696 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 g1 g6 w3001695 w3001696 hR; omega); (next => clear * - hR; omega)
    clear A3001694
    rcases hs3001697 with hs3001697 | hs3001697
    ·
      have l3001698 := L0 (1) (s 6 + q) (by clear * - hs3001697; omega) (by clear * - hs3001697; omega)
      have l3001699 := L0 (1) (s 6 + q - 1) (by clear * - hs3001697; omega) (by clear * - hs3001697; omega)
      have A3001700 := loc2t (s 0 + q)
      have w3001701 := Wc (s 0) (s 0 + q) (by ring)
      have w3001702 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      exfalso; (have hR := rT_2_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001700 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3001697; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 j5 j9 p3 p4 p5 p6 p9 p0 g3 g4 g5 g9 w3001603 l3001686 w3001696 l3001699 w3001702 hR; omega); (next => clear * - j3 j4 j5 j9 p3 p4 p5 p6 p9 p0 g3 g4 g5 g9 w3001603 l3001686 w3001696 l3001699 w3001702 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3001702 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3001702 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001696 l3001699 w3001701 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3001696 l3001699 w3001701 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3001696 l3001699 w3001701 hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3001603 l3001686 w3001702 hR; omega); (next => clear * - j3 j4 j9 p3 p4 p9 p0 g3 g4 g9 w3001603 l3001686 w3001702 hR; omega); (next => clear * - j3 j4 j9 p3 p4 p9 p0 g3 g4 g9 w3001603 l3001686 w3001702 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3001695 l3001698 w3001702 hR; omega))
    ·
      have l3001703 := L1 (1) (s 6 + q) (by clear * - hs3001697; omega) (by clear * - hs3001697; omega)
      have l3001704 := L1 (1) (s 6 + q - 1) (by clear * - hs3001697; omega) (by clear * - hs3001697; omega)
      have A3001705 := loc2t (s 0 + q)
      have w3001706 := Wc (s 0) (s 0 + q) (by ring)
      have w3001707 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs3001708 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_4_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001705 (by clear * - m6 m7 m8 m9 hlast hs3001697; omega) (by clear * - hq1 m0 hs3001697; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 g0 g1 w3001707 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3001707 hR; omega); (next => clear * - j0 j1 j3 j4 j5 k1 p1 p3 p4 p5 p6 g3 g4 g5 w3001696 l3001704 w3001706 w3001707 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3001603 l3001686 w3001707 hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3001603 l3001686 w3001707 hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p5 p6 g1 g6 w3001695 l3001703 w3001707 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w3001695 l3001703 w3001706 hR; omega); (next => clear * - j0 j1 p1 p6 g0 g1 w3001696 l3001704 w3001707 hR; omega)
      clear A3001705
      have l3001709 := L3 (0) (s 0 + q) (by clear * - hs3001708; omega) (by clear * - m3 hs3001708; omega)
      have l3001710 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3001708; omega) (by clear * - hs3001708; omega)
      have A3001711 := loc2t (s 3 + q)
      have w3001712 := Wc (s 3) (s 3 + q) (by ring)
      have w3001713 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3001714 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001711 (by clear * - m2 hs3001605; omega) (by clear * - hq1 hs3001708; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j9 p3 p9 g3 g9 w3001603 l3001686 w3001712 hR; omega); (next => clear * - j3 j9 p3 p9 g3 g9 w3001603 l3001686 w3001712 hR; omega)
      clear A3001711
      have l3001715 := L8 (0) (s 3 + q) (by clear * - hs3001714; omega) (by clear * - hs3001714; omega)
      have l3001716 := L8 (0) (s 3 + q - 1) (by clear * - hs3001714; omega) (by clear * - hs3001714; omega)
      have A3001717 := loc2t (s 7 + q)
      have w3001718 := Wc (s 7) (s 7 + q) (by ring)
      have w3001719 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs3001720 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m6 m7 m9 hlast hs3001605 hs3001697 hs3001708 hs3001714; omega
      clear A3001717
      have l3001721 := L1 (1) (s 7 + q) (by clear * - hs3001720; omega) (by clear * - hs3001720; omega)
      have l3001722 := L1 (1) (s 7 + q - 1) (by clear * - hs3001720; omega) (by clear * - hs3001720; omega)
      have A3001723 := loc2t (s 8 + q)
      have w3001724 := Wc (s 8) (s 8 + q) (by ring)
      have w3001725 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001723 (by clear * - m6 m7 hs3001697; omega) (by clear * - hq1 hs3001605; omega); clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001603 l3001686 w3001696 l3001704 w3001724 hR; omega)
  ·
    have l3001726 := L8 (0) (s 2 + q) (by clear * - hs3001605; omega) (by clear * - hs3001605; omega)
    have l3001727 := L8 (0) (s 2 + q - 1) (by clear * - hs3001605; omega) (by clear * - hs3001605; omega)
    have A3001728 := loc2t (s 5 + q)
    have w3001729 := Wc (s 5) (s 5 + q) (by ring)
    have w3001730 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001728 (by clear * - m2 m3 m4 hs3001605; omega) (by clear * - hq1 m5 m6 m7 hs3001605; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001603 l3001726 w3001730 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001603 l3001726 w3001730 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w3001603 w3001604 l3001726 l3001727 w3001730 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w3001603 w3001604 l3001726 l3001727 w3001730 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w3001603 w3001604 l3001726 l3001727 w3001730 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w3001603 w3001604 l3001726 l3001727 w3001730 hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w3001603 w3001604 l3001726 l3001727 w3001729 hR; omega))
  ·
    have l3001731 := L9 (0) (s 2 + q) (by clear * - hs3001605; omega) (by clear * - m9 hlast hs3001605; omega)
    have l3001732 := L8 (0) (s 2 + q - 1) (by clear * - m8 hs3001605; omega) (by clear * - hs3001605; omega)
    have A3001733 := loc2t (s 8 + q)
    have w3001734 := Wc (s 8) (s 8 + q) (by ring)
    have w3001735 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs3001736 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001733 (by clear * - m2 m3 m4 m5 m6 m7 hs3001605; omega) (by clear * - hq1 m8 hs3001605; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3001604 l3001732 w3001734 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p0 g0 g1 g8 w3001604 l3001732 w3001735 hR; omega); (next => clear * - j1 j8 p1 p2 g1 g8 w3001604 l3001732 w3001735 hR; omega); (next => clear * - j1 j8 p1 p2 g1 g8 w3001604 l3001732 w3001735 hR; omega); (next => clear * - hR; omega)
    clear A3001733
    have l3001737 := L1 (1) (s 8 + q) (by clear * - hs3001736; omega) (by clear * - hs3001736; omega)
    have l3001738 := L1 (1) (s 8 + q - 1) (by clear * - hs3001736; omega) (by clear * - hs3001736; omega)
    have A3001739 := loc2t (s 9 + q)
    have w3001740 := Wc (s 9) (s 9 + q) (by ring)
    have w3001741 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001739 (by clear * - m8 hs3001736; omega) (by clear * - hq1 hs3001605; omega); clear * - j0 j1 p1 p0 g0 g1 w3001740 hR; omega)
  ·
    have l3001742 := L0 (1) (s 2 + q) (by clear * - hs3001605; omega) (by clear * - hs3001605; omega)
    have l3001743 := L0 (1) (s 2 + q - 1) (by clear * - hs3001605; omega) (by clear * - hs3001605; omega)
    have A3001744 := loc2t (s 5 + q)
    have w3001745 := Wc (s 5) (s 5 + q) (by ring)
    have w3001746 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001744 (by clear * - m2 m3 m4 hs3001605; omega) (by clear * - hq1 m5 m6 m7 m8 m9 hlast hs3001605; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001603 l3001742 w3001746 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001603 l3001742 w3001746 hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w3001603 w3001604 l3001742 l3001743 w3001745 hR; omega))
theorem sub543 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A544 := loc2t (s 2 + q)
  have w545 := Wc (s 2) (s 2 + q) (by ring)
  have w546 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs547 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by have hR := rT_6_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A544 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w546 hR; omega); (next => clear * - j2 g2 w546 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 p4 g2 g4 w545 w546 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w545 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w545 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w545 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 g9 w546 hR; omega); (next => clear * - j2 j8 p8 g2 g8 w545 w546 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w546 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w546 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w546 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w546 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 p2 g2 w545 hR; omega); (next => clear * - j2 p2 g2 w545 hR; omega)
  clear A544
  rcases hs547 with hs547 | hs547 | hs547 | hs547 | hs547
  ·
    have l548 := L3 (0) (s 2 + q) (by clear * - hs547; omega) (by clear * - hs547; omega)
    have l549 := L3 (0) (s 2 + q - 1) (by clear * - hs547; omega) (by clear * - hs547; omega)
    have A550 := loc2t (s 5 + q)
    have w551 := Wc (s 5) (s 5 + q) (by ring)
    have w552 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs553 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by have hR := rT_12_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A550 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m5 m6 m7 m8 m9 hlast hs547; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 p6 g6 w551 hR; omega); (next => clear * - j6 p6 g6 w551 hR; omega); (next => clear * - j5 j7 p7 g5 g7 w551 w552 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w551 hR; omega); (next => clear * - j0 j1 j4 j5 j6 j7 j9 k5 p1 p2 p4 p5 p6 p7 p9 p0 g1 g4 g6 g7 g9 w546 l549 w551 w552 hR; omega); (next => clear * - j0 j1 j4 j5 j6 j7 j8 j9 k8 p1 p2 p4 p5 p6 p7 p8 p9 p0 g1 g4 g5 g6 g7 g9 w546 l549 w551 hR; omega); (next => clear * - j0 j1 j4 j5 p1 p2 p4 p5 p0 g0 g1 g4 g5 w546 l549 w551 hR; omega); (next => clear * - j0 j1 j4 p1 p2 p4 p5 p0 g0 g1 g4 w546 l549 w552 hR; omega); (next => clear * - j0 j1 j4 p1 p2 p4 p5 p0 g0 g1 g4 w546 l549 w552 hR; omega); (next => clear * - j1 j4 p1 p2 p4 p5 g1 g4 w546 l549 w552 hR; omega); (next => clear * - j1 j4 p1 p2 p4 p5 g1 g4 w546 l549 w552 hR; omega); (next => clear * - j4 j5 p2 p4 p5 g4 g5 w546 l549 w551 hR; omega); (next => clear * - j2 j5 p2 g2 g5 w551 w552 hR; omega); (next => clear * - j2 j4 p4 p5 g2 g4 w546 l549 w552 hR; omega); (next => clear * - j2 j4 p4 p5 g2 g4 w546 l549 w552 hR; omega); (next => clear * - j4 j5 p4 p5 g4 g5 w551 hR; omega)
    clear A550
    have l554 := L5 (0) (s 5 + q) (by clear * - hs553; omega) (by clear * - hs553; omega)
    have l555 := L5 (0) (s 5 + q - 1) (by clear * - hs553; omega) (by clear * - hs553; omega)
    have A556 := loc2t (s 4 + q)
    have w557 := Wc (s 4) (s 4 + q) (by ring)
    have w558 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A556 (by clear * - hA m0 m1 m6 m7 m8 m9 hlast hs547 hs553; omega) (by clear * - m4 hs553; omega); clear * - j4 j5 p5 g4 g5 w558 hR; omega)
  ·
    have l559 := L6 (0) (s 2 + q) (by clear * - hs547; omega) (by clear * - m6 hs547; omega)
    have l560 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs547; omega) (by clear * - hs547; omega)
    have A561 := loc2t (s 6 + q)
    have w562 := Wc (s 6) (s 6 + q) (by ring)
    have w563 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_14_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A561 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs547; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w545 l559 w563 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w545 l559 w563 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w545 l559 w562 w563 hR; omega); (next => clear * - j6 j7 p7 g6 g7 w563 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w545 l559 w562 w563 hR; omega); (next => clear * - j0 j1 j7 j8 k8 p1 p2 p6 p7 p8 p0 g1 g7 w546 l560 w562 w563 hR; omega); (next => clear * - j0 j1 p1 p2 p6 p0 g0 g1 w546 l560 w563 hR; omega); (next => clear * - j0 j1 p1 p2 p6 p0 g0 g1 w546 l560 w563 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w545 l559 w562 w563 hR; omega); (next => clear * - j1 j3 j4 j5 p1 p3 p4 p5 p6 g1 g3 g4 g5 w545 l559 w562 w563 hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w545 w546 l559 l560 w562 hR; omega))
  ·
    have l564 := L6 (0) (s 2 + q) (by clear * - hs547; omega) (by clear * - hs547; omega)
    have l565 := L6 (0) (s 2 + q - 1) (by clear * - hs547; omega) (by clear * - hs547; omega)
    have A566 := loc2t (s 5 + q)
    have w567 := Wc (s 5) (s 5 + q) (by ring)
    have w568 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_14_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A566 (by clear * - m2 m3 m4 hs547; omega) (by clear * - hq1 m5 hs547; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w545 l564 w568 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w545 l564 w568 hR; omega); (next => clear * - j3 j4 j5 j7 p3 p4 p5 p7 g3 g4 g5 g7 w545 l564 w567 hR; omega); (next => clear * - j3 j4 j7 p3 p4 p5 p7 g3 g4 g7 w545 l564 w568 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j7 j8 j9 k8 p1 p2 p3 p4 p5 p7 p8 p9 p0 g1 g3 g4 g5 g7 g9 w545 w546 l564 l565 w567 hR; omega); (next => clear * - j0 j1 j3 j4 j5 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 g5 w545 w546 l564 l565 w567 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w545 w546 l564 l565 w568 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w545 w546 l564 l565 w568 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w545 w546 l564 l565 w568 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w545 w546 l564 l565 w568 hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w545 w546 l564 l565 w567 hR; omega))
  ·
    have l569 := L7 (0) (s 2 + q) (by clear * - hs547; omega) (by clear * - m7 hs547; omega)
    have l570 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs547; omega) (by clear * - hs547; omega)
    have A571 := loc2t (s 0 + q)
    have w572 := Wc (s 0) (s 0 + q) (by ring)
    have w573 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs574 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_2_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A571 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 hs547; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j4 j5 j6 j8 j9 k3 k4 k5 p1 p2 p3 p4 p5 p6 p8 p9 p0 g1 g6 g8 g9 w545 w546 l569 l570 w573 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j6 j8 j9 k3 k4 k5 p1 p2 p3 p4 p5 p6 p8 p9 p0 g1 g6 g8 g9 w545 w546 l569 l570 w573 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w573 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w573 hR; omega); (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w545 l569 w572 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w545 l569 w573 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p3 p8 p9 p0 g8 g9 w545 l569 w572 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p2 p5 p6 g1 g6 w546 l570 w573 hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p2 p5 p6 g1 g6 w546 l570 w573 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 g0 g1 g6 w546 l570 w573 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 g0 g1 g6 w546 l570 w573 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w546 l570 w573 hR; omega)
    clear A571
    have l575 := L4 (0) (s 0 + q) (by clear * - hs574; omega) (by clear * - m4 hs574; omega)
    have l576 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs574; omega) (by clear * - hs574; omega)
    have A577 := loc2t (s 4 + q)
    have w578 := Wc (s 4) (s 4 + q) (by ring)
    have w579 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A577 (by clear * - m2 m3 hs547; omega) (by clear * - hq1 hs574; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w545 l569 w578 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w572 l575 w578 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w572 l575 w578 hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p2 p5 p6 p0 g1 g6 w546 l570 w578 hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p2 p5 p6 p0 g1 g6 w546 l570 w578 hR; omega))
  ·
    have l580 := L0 (1) (s 2 + q) (by clear * - hs547; omega) (by clear * - hs547; omega)
    have l581 := L0 (1) (s 2 + q - 1) (by clear * - hs547; omega) (by clear * - hs547; omega)
    have A582 := loc2t (s 5 + q)
    have w583 := Wc (s 5) (s 5 + q) (by ring)
    have w584 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A582 (by clear * - m2 m3 m4 hs547; omega) (by clear * - hq1 m5 m6 m7 m8 m9 hlast hs547; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w545 l580 w584 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w545 l580 w584 hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w545 w546 l580 l581 w583 hR; omega))
theorem sub1002396 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1002397 := loc2t (s 6 + q)
  have w1002398 := Wc (s 6) (s 6 + q) (by ring)
  have w1002399 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1002400 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) ∨ s 6 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) ∨ s 6 + q = (s 2 + 1 * K) ∨ ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by have hR := rT_14_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002397 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w1002399 hR; omega); (next => clear * - j6 g6 w1002399 hR; omega); (next => clear * - j7 p7 g7 w1002398 hR; omega); (next => clear * - j6 j7 p7 g6 g7 w1002399 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 p0 g0 g6 w1002398 w1002399 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 g1 g6 w1002398 w1002399 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w1002399 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w1002399 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1002399 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1002399 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 p6 g6 w1002398 hR; omega); (next => clear * - j6 p6 g6 w1002398 hR; omega)
  clear A1002397
  rcases hs1002400 with hs1002400 | hs1002400 | hs1002400 | hs1002400 | hs1002400 | hs1002400 | hs1002400
  ·
    have l1002401 := L8 (0) (s 6 + q) (by clear * - hs1002400; omega) (by clear * - hs1002400; omega)
    have l1002402 := L8 (0) (s 6 + q - 1) (by clear * - hs1002400; omega) (by clear * - hs1002400; omega)
    have A1002403 := loc2u (s 0 - q)
    have w1002404 := Wc (s 0 - q) (s 0) (by ring)
    have w1002405 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1002406 : s 0 - q = (s 8 - 1 * K) := by have hR := rU_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002403 (by clear * - m9 hlast hs1002400; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j6 j7 j8 k8 p7 p8 g6 g7 w1002399 l1002402 w1002404 w1002405 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1002404 w1002405 hR; omega); (next => clear * - j0 j6 j7 j8 k8 p7 p8 g6 g7 w1002399 l1002402 w1002404 w1002405 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 k8 p7 p8 g6 g7 w1002399 l1002402 w1002404 w1002405 hR; omega); (next => clear * - j0 j6 j7 j8 k8 p7 p8 p0 g6 g7 w1002399 l1002402 w1002404 hR; omega); (next => clear * - j0 j6 j7 j8 k8 p7 p8 p0 g6 g7 w1002399 l1002402 w1002404 hR; omega)
    clear A1002403
    have l1002407 := L8 (-1) (s 0 - q) (by clear * - hs1002406; omega) (by clear * - m8 hs1002406; omega)
    have l1002408 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1002406; omega) (by clear * - hs1002406; omega)
    have A1002409 := loc2t (s 2 + q)
    have w1002410 := Wc (s 2) (s 2 + q) (by ring)
    have w1002411 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_6_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002409 (by clear * - hq1 hq2; omega) (by clear * - m2 m3 m4 m5 hs1002400; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w1002411 hR; omega); (next => clear * - j2 g2 w1002411 hR; omega); (next => clear * - j1 j4 j5 p1 p2 p4 p5 p6 g1 g4 g5 w1002399 l1002402 w1002404 l1002407 w1002411 hR; omega); (next => clear * - j2 j4 p4 g2 g4 w1002410 w1002411 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1002410 hR; omega); (next => clear * - j1 j5 p1 p2 p5 p6 g1 g5 w1002399 l1002402 w1002404 l1002407 w1002411 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w1002410 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w1002398 w1002399 l1002401 l1002402 w1002410 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w1002398 w1002399 l1002401 l1002402 w1002410 hR; omega); (next => clear * - j1 j6 p1 p2 g1 g6 w1002399 l1002402 w1002404 l1002407 w1002411 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002405 l1002408 w1002411 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002405 l1002408 w1002411 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w1002399 l1002402 w1002410 hR; omega))
  ·
    have l1002412 := L9 (0) (s 6 + q) (by clear * - hs1002400; omega) (by clear * - m9 hlast hs1002400; omega)
    have l1002413 := L8 (0) (s 6 + q - 1) (by clear * - m8 hs1002400; omega) (by clear * - hs1002400; omega)
    have A1002414 := loc2t (s 1 + q)
    have w1002415 := Wc (s 1) (s 1 + q) (by ring)
    have w1002416 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1002417 : ((s 1 + 0 * K) < s 1 + q ∧ s 1 + q < (s 2 + 0 * K)) := by have hR := rT_4_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002414 (by clear * - hq1 hq2; omega) (by clear * - m1 m2 m3 m4 m5 hs1002400; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 p2 g2 w1002415 hR; omega); (next => clear * - j2 p2 g2 w1002415 hR; omega); (next => clear * - j0 j1 j4 j5 j7 j8 k8 p1 p4 p5 p6 p7 p8 p0 g1 g4 g5 g7 w1002398 w1002399 l1002412 l1002413 w1002415 hR; omega); (next => clear * - j0 j4 j5 j7 j8 k8 p1 p4 p5 p6 p7 p8 p0 g4 g5 g7 w1002398 w1002399 l1002412 l1002413 w1002416 hR; omega); (next => clear * - j0 j4 j5 j7 j8 k8 p1 p4 p5 p6 p7 p8 p0 g4 g5 g7 w1002398 w1002399 l1002412 l1002413 w1002416 hR; omega); (next => clear * - j0 j1 j5 j7 j8 k8 p1 p5 p6 p7 p8 p0 g1 g5 g7 w1002398 w1002399 l1002412 l1002413 w1002415 hR; omega); (next => clear * - j0 j1 j7 j8 k8 p1 p6 p7 p8 p0 g1 g7 w1002398 w1002399 l1002412 l1002413 w1002415 hR; omega); (next => clear * - j0 j1 j7 j8 k8 p1 p6 p7 p8 p0 g1 g7 w1002398 w1002399 l1002412 l1002413 w1002415 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1002398 l1002412 w1002415 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1002398 l1002412 w1002415 hR; omega); (next => clear * - j0 j1 j7 p1 p7 p0 g0 g1 g7 w1002398 l1002412 w1002415 hR; omega); (next => clear * - j0 j7 p1 p7 p0 g0 g7 w1002398 l1002412 w1002416 hR; omega); (next => clear * - j0 j7 p1 p7 p0 g0 g7 w1002398 l1002412 w1002416 hR; omega); (next => clear * - j0 j1 j7 j8 k8 p1 p7 p8 p0 g1 g7 w1002398 l1002412 w1002415 hR; omega)
    clear A1002414
    have l1002418 := L1 (0) (s 1 + q) (by clear * - hs1002417; omega) (by clear * - hs1002417; omega)
    have l1002419 := L1 (0) (s 1 + q - 1) (by clear * - hs1002417; omega) (by clear * - hs1002417; omega)
    have A1002420 := loc2t (s 0 + q)
    have w1002421 := Wc (s 0) (s 0 + q) (by ring)
    have w1002422 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_4_4 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002420 (by clear * - hA m2 m3 m4 m5 m9 hlast hs1002400 hs1002417; omega) (by clear * - m0 hs1002417; omega); clear * - j0 j1 p1 g0 g1 w1002422 hR; omega)
  ·
    have l1002423 := L9 (0) (s 6 + q) (by clear * - hs1002400; omega) (by clear * - hs1002400; omega)
    have l1002424 := L9 (0) (s 6 + q - 1) (by clear * - hs1002400; omega) (by clear * - hs1002400; omega)
    have A1002425 := loc2t (s 0 + q)
    have w1002426 := Wc (s 0) (s 0 + q) (by ring)
    have w1002427 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002425 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m2 m3 m4 m5 hs1002400; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 g7 g9 w1002398 l1002423 w1002427 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 g7 g9 w1002398 l1002423 w1002427 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1002427 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1002427 hR; omega); (next => clear * - j0 j3 j4 j5 p3 p4 p5 p6 p0 g0 g3 g4 g5 w1002399 l1002424 w1002426 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p6 p0 g0 g4 g5 w1002399 l1002424 w1002426 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p6 p0 g0 g4 g5 w1002399 l1002424 w1002426 hR; omega); (next => clear * - j0 j5 p5 p6 p0 g0 g5 w1002399 l1002424 w1002426 hR; omega); (next => clear * - j0 j5 p5 p6 p0 g0 g5 w1002399 l1002424 w1002426 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p6 p7 p8 p9 p0 g7 g9 w1002398 w1002399 l1002423 l1002424 w1002426 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p6 p7 p8 p9 p0 g7 g9 w1002398 w1002399 l1002423 l1002424 w1002426 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w1002399 l1002424 w1002426 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w1002399 l1002424 w1002426 hR; omega); (next => clear * - j0 j7 p7 p0 g0 g7 w1002398 l1002423 w1002426 hR; omega); (next => clear * - j0 j7 p7 p0 g0 g7 w1002398 l1002423 w1002426 hR; omega); (next => clear * - j6 j7 p7 p0 g6 g7 w1002399 l1002424 w1002427 hR; omega); (next => clear * - j0 j6 j7 j8 k8 p7 p8 p0 g6 g7 w1002399 l1002424 w1002426 hR; omega); (next => clear * - j9 p9 p0 g9 w1002427 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1002398 l1002423 w1002426 hR; omega))
  ·
    have l1002428 := L0 (1) (s 6 + q) (by clear * - hs1002400; omega) (by clear * - hs1002400; omega)
    have l1002429 := L0 (1) (s 6 + q - 1) (by clear * - hs1002400; omega) (by clear * - hs1002400; omega)
    have A1002430 := loc2t (s 2 + q)
    have w1002431 := Wc (s 2) (s 2 + q) (by ring)
    have w1002432 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1002433 : s 2 + q = (s 9 + 0 * K) := by have hR := rT_6_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002430 (by clear * - hq1 hq2; omega) (by clear * - m2 m3 m4 m5 hs1002400; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w1002432 hR; omega); (next => clear * - j2 g2 w1002432 hR; omega); (next => clear * - j1 j4 j5 p1 p2 p4 p5 p6 g1 g4 g5 w1002399 l1002429 w1002432 hR; omega); (next => clear * - j2 j4 p4 g2 g4 w1002431 w1002432 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1002431 hR; omega); (next => clear * - j1 j5 p1 p2 p5 p6 g1 g5 w1002399 l1002429 w1002432 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w1002431 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w1002398 w1002399 l1002428 l1002429 w1002431 hR; omega); (next => clear * - j1 j3 j4 j5 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 w1002399 l1002429 w1002431 w1002432 hR; omega); (next => clear * - j1 j6 p1 p2 g1 g6 w1002399 l1002429 w1002432 hR; omega); (next => clear * - j1 j3 j4 j5 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 w1002399 l1002429 w1002431 w1002432 hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w1002398 l1002428 w1002432 hR; omega); (next => clear * - j1 j3 j4 j5 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 w1002399 l1002429 w1002431 w1002432 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002432 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002432 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w1002399 l1002429 w1002431 hR; omega)
    clear A1002430
    have l1002434 := L9 (0) (s 2 + q) (by clear * - hs1002433; omega) (by clear * - m9 hlast hs1002433; omega)
    have l1002435 := L8 (0) (s 2 + q - 1) (by clear * - m8 hs1002433; omega) (by clear * - hs1002433; omega)
    have A1002436 := loc2t (s 0 + q)
    have w1002437 := Wc (s 0) (s 0 + q) (by ring)
    have w1002438 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1002439 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_2_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002436 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1002400; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 j5 p3 p4 p5 p6 p0 g3 g4 g5 w1002399 l1002429 w1002431 l1002434 w1002438 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 p0 g3 g4 g5 w1002399 l1002429 w1002431 l1002434 w1002438 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1002438 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1002438 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w1002399 l1002429 w1002437 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1002399 l1002429 w1002437 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w1002399 l1002429 w1002437 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w1002431 l1002434 w1002438 hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w1002431 l1002434 w1002438 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p0 g3 g4 g5 w1002431 l1002434 w1002438 hR; omega)
    clear A1002436
    have l1002440 := L4 (0) (s 0 + q) (by clear * - hs1002439; omega) (by clear * - m4 hs1002439; omega)
    have l1002441 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1002439; omega) (by clear * - hs1002439; omega)
    have A1002442 := loc2t (s 3 + q)
    have w1002443 := Wc (s 3) (s 3 + q) (by ring)
    have w1002444 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1002445 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 hs1002433 hs1002439; omega
    clear A1002442
    have l1002446 := L9 (0) (s 3 + q) (by clear * - hs1002445; omega) (by clear * - hs1002445; omega)
    have l1002447 := L9 (0) (s 3 + q - 1) (by clear * - hs1002445; omega) (by clear * - hs1002445; omega)
    have A1002448 := loc2t (s 4 + q)
    have w1002449 := Wc (s 4) (s 4 + q) (by ring)
    have w1002450 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002448 (by clear * - m3 hs1002445; omega) (by clear * - hq1 hs1002439; omega); clear * - j3 j4 p3 p4 g3 g4 w1002431 l1002434 w1002449 hR; omega)
  ·
    have l1002451 := L1 (1) (s 6 + q) (by clear * - hs1002400; omega) (by clear * - hs1002400; omega)
    have l1002452 := L1 (1) (s 6 + q - 1) (by clear * - hs1002400; omega) (by clear * - hs1002400; omega)
    have A1002453 := loc2t (s 2 + q)
    have w1002454 := Wc (s 2) (s 2 + q) (by ring)
    have w1002455 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1002456 : s 2 + q = (s 7 + 0 * K) ∨ s 2 + q = (s 9 + 0 * K) := by have hR := rT_6_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002453 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m6 m7 m8 m9 hlast hs1002400; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w1002455 hR; omega); (next => clear * - j2 g2 w1002455 hR; omega); (next => clear * - j4 j5 p2 p4 p5 p6 g4 g5 w1002399 l1002452 w1002455 hR; omega); (next => clear * - j2 j4 p4 g2 g4 w1002454 w1002455 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1002454 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w1002454 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w1002454 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w1002398 w1002399 l1002451 l1002452 w1002454 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w1002398 w1002399 l1002451 l1002452 w1002454 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 p6 g3 g4 g5 w1002399 l1002452 w1002454 w1002455 hR; omega); (next => clear * - j6 j7 p2 p7 g6 g7 w1002399 l1002452 w1002455 hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 p6 g3 g4 g5 w1002399 l1002452 w1002454 w1002455 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002455 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002455 hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 p6 g3 g4 g5 w1002399 l1002452 w1002454 w1002455 hR; omega); (next => clear * - j2 p2 g2 w1002454 hR; omega); (next => clear * - j2 p2 g2 w1002454 hR; omega)
    clear A1002453
    rcases hs1002456 with hs1002456 | hs1002456
    ·
      have l1002457 := L7 (0) (s 2 + q) (by clear * - hs1002456; omega) (by clear * - m7 hs1002456; omega)
      have l1002458 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1002456; omega) (by clear * - hs1002456; omega)
      have A1002459 := loc2t (s 7 + q)
      have w1002460 := Wc (s 7) (s 7 + q) (by ring)
      have w1002461 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002459 (by clear * - m6 hs1002400; omega) (by clear * - hq1 hs1002456; omega); clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w1002399 l1002452 w1002454 l1002457 w1002460 hR; omega)
    ·
      have l1002462 := L9 (0) (s 2 + q) (by clear * - hs1002456; omega) (by clear * - m9 hlast hs1002456; omega)
      have l1002463 := L8 (0) (s 2 + q - 1) (by clear * - m8 hs1002456; omega) (by clear * - hs1002456; omega)
      have A1002464 := loc2t (s 7 + q)
      have w1002465 := Wc (s 7) (s 7 + q) (by ring)
      have w1002466 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002464 (by clear * - m6 hs1002400; omega) (by clear * - hq1 m7 m8 hs1002456; omega); clear * - j6 j7 p7 g6 g7 w1002399 l1002452 w1002465 hR; omega)
  ·
    have l1002467 := L2 (1) (s 6 + q) (by clear * - hs1002400; omega) (by clear * - m2 hs1002400; omega)
    have l1002468 := L1 (1) (s 6 + q - 1) (by clear * - m1 hs1002400; omega) (by clear * - hs1002400; omega)
    have A1002469 := loc2t (s 2 + q)
    have w1002470 := Wc (s 2) (s 2 + q) (by ring)
    have w1002471 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002469 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1002400; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w1002471 hR; omega); (next => clear * - j2 g2 w1002471 hR; omega); (next => clear * - j4 j5 p2 p4 p5 p6 g4 g5 w1002399 l1002468 w1002471 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1002470 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1002470 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w1002470 w1002471 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w1002470 hR; omega))
  ·
    have l1002472 := L4 (1) (s 6 + q) (by clear * - hs1002400; omega) (by clear * - hs1002400; omega)
    have l1002473 := L4 (1) (s 6 + q - 1) (by clear * - hs1002400; omega) (by clear * - hs1002400; omega)
    have A1002474 := loc2t (s 0 + q)
    have w1002475 := Wc (s 0) (s 0 + q) (by ring)
    have w1002476 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1002477 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002474 (by clear * - m6 m7 m8 m9 hlast hs1002400; omega) (by clear * - hq1 m0 m1 m2 m3 hs1002400; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j6 j7 j8 j9 k8 p7 p8 p9 p0 g6 g7 g9 w1002399 l1002473 w1002475 w1002476 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j7 j8 j9 k8 p5 p7 p8 p9 p0 g5 g7 g9 w1002398 l1002472 w1002475 w1002476 hR; omega)
    clear A1002474
    have l1002478 := L5 (0) (s 0 + q) (by clear * - hs1002477; omega) (by clear * - hq1 m0 m1 m2 m3 hs1002400; omega)
    have l1002479 := L4 (0) (s 0 + q - 1) (by clear * - m6 m7 m8 m9 hlast hs1002400; omega) (by clear * - hs1002477; omega)
    have A1002480 := loc2t (s 1 + q)
    have w1002481 := Wc (s 1) (s 1 + q) (by ring)
    have w1002482 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002480 (by clear * - m0 hs1002477; omega) (by clear * - hq1 m1 m2 m3 hs1002400; omega); clear * - j0 j1 j6 j7 j8 j9 k8 p1 p6 p7 p8 p9 p0 g1 g6 g7 g9 w1002399 l1002473 w1002476 l1002479 w1002481 hR; omega)
theorem sub2001262 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2001263 := loc2t (s 6 + q)
  have w2001264 := Wc (s 6) (s 6 + q) (by ring)
  have w2001265 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs2001266 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) ∨ s 6 + q = (s 2 + 1 * K) ∨ ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by have hR := rT_14_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001263 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w2001265 hR; omega); (next => clear * - j6 g6 w2001265 hR; omega); (next => clear * - j7 p7 g7 w2001264 hR; omega); (next => clear * - j6 j7 p7 g6 g7 w2001265 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2001264 hR; omega); (next => clear * - j6 j7 j8 p7 p8 g6 g7 g8 w2001265 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 p0 g0 g6 w2001264 w2001265 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 g1 g6 w2001264 w2001265 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w2001265 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w2001265 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2001265 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w2001265 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 p6 g6 w2001264 hR; omega); (next => clear * - j6 p6 g6 w2001264 hR; omega)
  clear A2001263
  rcases hs2001266 with hs2001266 | hs2001266 | hs2001266 | hs2001266 | hs2001266
  ·
    have l2001267 := L9 (0) (s 6 + q) (by clear * - hs2001266; omega) (by clear * - hs2001266; omega)
    have l2001268 := L9 (0) (s 6 + q - 1) (by clear * - hs2001266; omega) (by clear * - hs2001266; omega)
    have A2001269 := loc2t (s 0 + q)
    have w2001270 := Wc (s 0) (s 0 + q) (by ring)
    have w2001271 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001269 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m2 m3 m4 m5 hs2001266; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 g7 g8 w2001264 l2001267 w2001271 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 g7 g8 w2001264 l2001267 w2001271 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w2001271 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w2001271 hR; omega); (next => clear * - j0 j3 j4 j5 p3 p4 p5 p6 p0 g0 g3 g4 g5 w2001265 l2001268 w2001270 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p6 p0 g0 g4 g5 w2001265 l2001268 w2001270 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p6 p0 g0 g4 g5 w2001265 l2001268 w2001270 hR; omega); (next => clear * - j0 j5 p5 p6 p0 g0 g5 w2001265 l2001268 w2001270 hR; omega); (next => clear * - j0 j5 p5 p6 p0 g0 g5 w2001265 l2001268 w2001270 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p6 p7 p8 p9 p0 g7 g8 w2001264 w2001265 l2001267 l2001268 w2001270 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p6 p7 p8 p9 p0 g7 g8 w2001264 w2001265 l2001267 l2001268 w2001270 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w2001265 l2001268 w2001270 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w2001265 l2001268 w2001270 hR; omega); (next => clear * - j0 j7 p7 p0 g0 g7 w2001264 l2001267 w2001270 hR; omega); (next => clear * - j0 j7 p7 p0 g0 g7 w2001264 l2001267 w2001270 hR; omega); (next => clear * - j6 j7 p7 p0 g6 g7 w2001265 l2001268 w2001271 hR; omega); (next => clear * - j0 j7 j8 p7 p8 p0 g0 g7 g8 w2001264 l2001267 w2001270 hR; omega); (next => clear * - j7 j8 p7 p8 p0 g7 g8 w2001264 l2001267 w2001271 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2001264 l2001267 w2001270 hR; omega))
  ·
    have l2001272 := L0 (1) (s 6 + q) (by clear * - hs2001266; omega) (by clear * - hs2001266; omega)
    have l2001273 := L0 (1) (s 6 + q - 1) (by clear * - hs2001266; omega) (by clear * - hs2001266; omega)
    have A2001274 := loc2t (s 2 + q)
    have w2001275 := Wc (s 2) (s 2 + q) (by ring)
    have w2001276 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_6_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001274 (by clear * - hq1 hq2; omega) (by clear * - m2 m3 m4 m5 hs2001266; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w2001276 hR; omega); (next => clear * - j2 g2 w2001276 hR; omega); (next => clear * - j1 j4 j5 p1 p2 p4 p5 p6 g1 g4 g5 w2001265 l2001273 w2001276 hR; omega); (next => clear * - j2 j4 p4 g2 g4 w2001275 w2001276 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2001275 hR; omega); (next => clear * - j1 j5 p1 p2 p5 p6 g1 g5 w2001265 l2001273 w2001276 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w2001275 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w2001264 w2001265 l2001272 l2001273 w2001275 hR; omega); (next => clear * - j1 j3 j4 j5 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 w2001265 l2001273 w2001275 w2001276 hR; omega); (next => clear * - j1 j6 p1 p2 g1 g6 w2001265 l2001273 w2001276 hR; omega); (next => clear * - j1 j3 j4 j5 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 w2001265 l2001273 w2001275 w2001276 hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w2001264 l2001272 w2001276 hR; omega); (next => clear * - j1 j3 j4 j5 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 w2001265 l2001273 w2001275 w2001276 hR; omega); (next => clear * - j1 j7 j8 p1 p2 p7 p8 g1 g7 g8 w2001264 l2001272 w2001276 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2001276 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2001276 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w2001265 l2001273 w2001275 hR; omega))
  ·
    have l2001277 := L1 (1) (s 6 + q) (by clear * - hs2001266; omega) (by clear * - hs2001266; omega)
    have l2001278 := L1 (1) (s 6 + q - 1) (by clear * - hs2001266; omega) (by clear * - hs2001266; omega)
    have A2001279 := loc2t (s 2 + q)
    have w2001280 := Wc (s 2) (s 2 + q) (by ring)
    have w2001281 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2001282 : s 2 + q = (s 7 + 0 * K) := by have hR := rT_6_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001279 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m6 m7 m8 m9 hlast hs2001266; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w2001281 hR; omega); (next => clear * - j2 g2 w2001281 hR; omega); (next => clear * - j4 j5 p2 p4 p5 p6 g4 g5 w2001265 l2001278 w2001281 hR; omega); (next => clear * - j2 j4 p4 g2 g4 w2001280 w2001281 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2001280 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w2001280 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w2001280 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w2001264 w2001265 l2001277 l2001278 w2001280 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w2001264 w2001265 l2001277 l2001278 w2001280 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 p6 g3 g4 g5 w2001265 l2001278 w2001280 w2001281 hR; omega); (next => clear * - j6 j7 p2 p7 g6 g7 w2001265 l2001278 w2001281 hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 p6 g3 g4 g5 w2001265 l2001278 w2001280 w2001281 hR; omega); (next => clear * - j7 j8 p2 p7 p8 g7 g8 w2001264 l2001277 w2001281 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2001281 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2001281 hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 p6 g3 g4 g5 w2001265 l2001278 w2001280 w2001281 hR; omega); (next => clear * - j2 p2 g2 w2001280 hR; omega); (next => clear * - j2 p2 g2 w2001280 hR; omega)
    clear A2001279
    have l2001283 := L7 (0) (s 2 + q) (by clear * - hs2001282; omega) (by clear * - m7 hs2001282; omega)
    have l2001284 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs2001282; omega) (by clear * - hs2001282; omega)
    have A2001285 := loc2t (s 7 + q)
    have w2001286 := Wc (s 7) (s 7 + q) (by ring)
    have w2001287 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001285 (by clear * - m6 hs2001266; omega) (by clear * - hq1 hs2001282; omega); clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w2001265 l2001278 w2001280 l2001283 w2001286 hR; omega)
  ·
    have l2001288 := L2 (1) (s 6 + q) (by clear * - hs2001266; omega) (by clear * - m2 hs2001266; omega)
    have l2001289 := L1 (1) (s 6 + q - 1) (by clear * - m1 hs2001266; omega) (by clear * - hs2001266; omega)
    have A2001290 := loc2t (s 2 + q)
    have w2001291 := Wc (s 2) (s 2 + q) (by ring)
    have w2001292 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_6_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001290 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2001266; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w2001292 hR; omega); (next => clear * - j2 g2 w2001292 hR; omega); (next => clear * - j4 j5 p2 p4 p5 p6 g4 g5 w2001265 l2001289 w2001292 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2001291 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2001291 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w2001291 w2001292 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w2001291 hR; omega))
  ·
    have l2001293 := L4 (1) (s 6 + q) (by clear * - hs2001266; omega) (by clear * - hs2001266; omega)
    have l2001294 := L4 (1) (s 6 + q - 1) (by clear * - hs2001266; omega) (by clear * - hs2001266; omega)
    have A2001295 := loc2t (s 0 + q)
    have w2001296 := Wc (s 0) (s 0 + q) (by ring)
    have w2001297 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2001298 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001295 (by clear * - m6 m7 m8 m9 hlast hs2001266; omega) (by clear * - hq1 m0 m1 m2 m3 hs2001266; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j6 j7 j8 j9 k9 p7 p8 p9 p0 g6 g7 g8 w2001265 l2001294 w2001296 w2001297 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j7 j8 j9 k9 p5 p7 p8 p9 p0 g5 g7 g8 w2001264 l2001293 w2001296 w2001297 hR; omega)
    clear A2001295
    have l2001299 := L5 (0) (s 0 + q) (by clear * - hs2001298; omega) (by clear * - hq1 m0 m1 m2 m3 hs2001266; omega)
    have l2001300 := L4 (0) (s 0 + q - 1) (by clear * - m6 m7 m8 m9 hlast hs2001266; omega) (by clear * - hs2001298; omega)
    have A2001301 := loc2t (s 1 + q)
    have w2001302 := Wc (s 1) (s 1 + q) (by ring)
    have w2001303 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001301 (by clear * - m0 hs2001298; omega) (by clear * - hq1 m1 m2 m3 hs2001266; omega); clear * - j0 j1 j6 j7 j8 j9 k9 p1 p6 p7 p8 p9 p0 g1 g6 g7 g8 w2001265 l2001294 w2001297 l2001300 w2001302 hR; omega)
theorem sub3001747 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3001748 := loc2t (s 0 + q)
  have w3001749 := Wc (s 0) (s 0 + q) (by ring)
  have w3001750 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3001751 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001748 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g6 g7 g8 g9 w3001750 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k5 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g6 g7 g8 g9 w3001749 w3001750 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3001750 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w3001750 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k4 k5 p3 p4 p5 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3001749 w3001750 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k4 k5 p4 p5 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3001749 w3001750 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k5 p5 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3001749 w3001750 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 j8 j9 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3001750 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3001749 w3001750 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3001750 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3001749 w3001750 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3001750 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3001749 w3001750 hR; omega); (next => clear * - j9 p9 p0 g9 w3001750 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g6 g7 g8 g9 w3001749 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k1 k3 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g6 g7 g8 g9 w3001749 hR; omega)
  clear A3001748
  rcases hs3001751 with hs3001751 | hs3001751 | hs3001751
  ·
    have l3001752 := L3 (0) (s 0 + q) (by clear * - hs3001751; omega) (by clear * - m3 hs3001751; omega)
    have l3001753 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3001751; omega) (by clear * - hs3001751; omega)
    have A3001754 := loc2t (s 6 + q)
    have w3001755 := Wc (s 6) (s 6 + q) (by ring)
    have w3001756 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3001757 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by have hR := rT_14_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001754 (by clear * - hq1 hq2; omega) (by clear * - m6 m7 m8 m9 hlast hs3001751; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w3001756 hR; omega); (next => clear * - j6 g6 w3001756 hR; omega); (next => clear * - j7 p7 g7 w3001755 hR; omega); (next => clear * - j6 j7 p7 g6 g7 w3001756 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w3001755 hR; omega); (next => clear * - j6 j7 j8 p7 p8 g6 g7 g8 w3001756 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p6 p0 g0 g4 g5 w3001749 l3001752 w3001756 hR; omega); (next => clear * - j0 j4 j5 p4 p5 p6 p0 g0 g4 g5 w3001749 l3001752 w3001756 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3001749 l3001752 w3001756 hR; omega); (next => clear * - j4 j5 p4 p5 p6 g4 g5 w3001749 l3001752 w3001756 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3001750 l3001753 w3001755 hR; omega); (next => clear * - j0 j1 j2 j4 j5 k1 p1 p2 p4 p5 p6 g2 g4 g5 w3001749 w3001750 l3001752 l3001753 w3001756 hR; omega)
    clear A3001754
    have l3001758 := L1 (1) (s 6 + q) (by clear * - hs3001757; omega) (by clear * - hs3001757; omega)
    have l3001759 := L1 (1) (s 6 + q - 1) (by clear * - hs3001757; omega) (by clear * - hs3001757; omega)
    have A3001760 := loc2t (s 2 + q)
    have w3001761 := Wc (s 2) (s 2 + q) (by ring)
    have w3001762 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001760 (by clear * - m0 hs3001751 hs3001757; omega) (by clear * - hq1 m2 hs3001751; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j5 p2 p4 p5 p6 g4 g5 w3001756 l3001759 w3001762 hR; omega); (next => clear * - j2 j4 p4 g2 g4 w3001761 w3001762 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3001761 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w3001761 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 g3 g4 g5 w3001761 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001755 w3001756 l3001758 l3001759 w3001761 hR; omega); (next => clear * - j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w3001755 w3001756 l3001758 l3001759 w3001761 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3001750 l3001753 w3001761 hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 p6 g3 g4 g5 w3001756 l3001759 w3001761 w3001762 hR; omega); (next => clear * - j6 j7 p2 p7 g6 g7 w3001756 l3001759 w3001762 hR; omega); (next => clear * - j3 j4 j5 p2 p3 p4 p5 p6 g3 g4 g5 w3001756 l3001759 w3001761 w3001762 hR; omega); (next => clear * - j7 j8 p2 p7 p8 g7 g8 w3001755 l3001758 w3001762 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3001762 hR; omega))
  ·
    have l3001763 := L4 (0) (s 0 + q) (by clear * - hs3001751; omega) (by clear * - m4 hs3001751; omega)
    have l3001764 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3001751; omega) (by clear * - hs3001751; omega)
    have A3001765 := loc2t (s 2 + q)
    have w3001766 := Wc (s 2) (s 2 + q) (by ring)
    have w3001767 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3001768 : s 2 + q = (s 9 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001765 (by clear * - m0 m1 hs3001751; omega) (by clear * - hq1 m2 m3 hs3001751; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w3001750 l3001764 w3001766 w3001767 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w3001766 w3001767 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w3001750 l3001764 w3001766 w3001767 hR; omega); (next => clear * - j3 j7 j8 j9 p3 p7 p8 p9 p0 g3 g7 g8 g9 w3001750 l3001764 w3001766 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w3001750 l3001764 w3001766 w3001767 hR; omega); (next => clear * - j3 j8 j9 p3 p8 p9 p0 g3 g8 g9 w3001750 l3001764 w3001766 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w3001750 l3001764 w3001766 w3001767 hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3001750 l3001764 w3001766 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w3001750 l3001764 w3001766 w3001767 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3001767 hR; omega)
    clear A3001765
    have l3001769 := L9 (0) (s 2 + q) (by clear * - hs3001768; omega) (by clear * - hq1 m2 m3 hs3001751; omega)
    have l3001770 := L8 (0) (s 2 + q - 1) (by clear * - m8 hs3001768; omega) (by clear * - hs3001768; omega)
    have A3001771 := loc2t (s 3 + q)
    have w3001772 := Wc (s 3) (s 3 + q) (by ring)
    have w3001773 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3001774 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 hs3001751 hs3001768; omega
    clear A3001771
    have l3001775 := L9 (0) (s 3 + q) (by clear * - hs3001774; omega) (by clear * - hs3001774; omega)
    have l3001776 := L9 (0) (s 3 + q - 1) (by clear * - hs3001774; omega) (by clear * - hs3001774; omega)
    have A3001777 := loc2t (s 4 + q)
    have w3001778 := Wc (s 4) (s 4 + q) (by ring)
    have w3001779 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001777 (by clear * - m3 hs3001774; omega) (by clear * - hq1 hs3001751; omega); clear * - j3 j4 p3 p4 g3 g4 w3001766 l3001769 w3001778 hR; omega)
  ·
    have l3001780 := L5 (0) (s 0 + q) (by clear * - hs3001751; omega) (by clear * - m5 hs3001751; omega)
    have l3001781 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3001751; omega) (by clear * - hs3001751; omega)
    have A3001782 := loc2t (s 1 + q)
    have w3001783 := Wc (s 1) (s 1 + q) (by ring)
    have w3001784 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3001785 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001782 (by clear * - m0 hs3001751; omega) (by clear * - hq1 m1 m2 m3 m4 hs3001751; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p5 p6 g1 g6 w3001750 l3001781 w3001783 hR; omega); (next => clear * - j0 j1 j5 j6 k5 p1 p5 p6 g1 g6 w3001750 l3001781 w3001783 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w3001783 w3001784 hR; omega); (next => clear * - j0 j1 j5 j6 j7 k5 p1 p5 p6 p7 g1 g6 g7 w3001750 l3001781 w3001783 hR; omega); (next => clear * - j0 j5 j6 j7 k5 p1 p5 p6 p7 g6 g7 w3001750 l3001781 w3001784 hR; omega); (next => clear * - j0 j1 j5 j6 j7 j8 k5 p1 p5 p6 p7 p8 g1 g6 g7 g8 w3001750 l3001781 w3001783 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3001783 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3001783 hR; omega)
    clear A3001782
    have l3001786 := L5 (0) (s 1 + q) (by clear * - hs3001785; omega) (by clear * - hs3001785; omega)
    have l3001787 := L5 (0) (s 1 + q - 1) (by clear * - hs3001785; omega) (by clear * - hs3001785; omega)
    have A3001788 := loc2t (s 2 + q)
    have w3001789 := Wc (s 2) (s 2 + q) (by ring)
    have w3001790 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001788 (by clear * - m1 hs3001785; omega) (by clear * - hq1 m2 m3 m4 hs3001751; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j4 p1 p3 p4 g0 g1 g3 g4 w3001750 l3001781 w3001783 l3001786 w3001789 hR; omega); (next => clear * - j3 j4 j7 j8 j9 p3 p4 p7 p8 p9 p0 g3 g4 g7 g8 g9 w3001750 l3001781 w3001789 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 g0 g1 g3 g4 w3001750 l3001781 w3001789 w3001790 hR; omega); (next => clear * - j1 j6 p1 p2 p6 g1 g6 w3001749 l3001780 w3001790 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 g0 g1 g3 g4 w3001750 l3001781 w3001789 w3001790 hR; omega); (next => clear * - j1 j6 j7 p1 p2 p6 p7 g1 g6 g7 w3001749 l3001780 w3001790 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 g0 g1 g3 g4 w3001750 l3001781 w3001789 w3001790 hR; omega); (next => clear * - j3 j4 p3 p4 p0 g3 g4 w3001750 l3001781 w3001789 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3001790 hR; omega))
theorem sub585 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A586 := loc2t (s 2 + q)
  have w587 := Wc (s 2) (s 2 + q) (by ring)
  have w588 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs589 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by have hR := rT_6_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A586 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w588 hR; omega); (next => clear * - j2 g2 w588 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 p4 g2 g4 w587 w588 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w587 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j6 j7 j8 j9 p1 p2 p6 p7 p8 p9 p0 g0 g1 g6 g7 g8 g9 w588 hR; omega); (next => clear * - j2 j6 p6 g2 g6 w587 w588 hR; omega); (next => clear * - j0 j1 j7 j8 j9 p1 p2 p7 p8 p9 p0 g0 g1 g7 g8 g9 w588 hR; omega); (next => clear * - j2 j7 p7 g2 g7 w587 w588 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 g9 w588 hR; omega); (next => clear * - j2 j8 p8 g2 g8 w587 w588 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w588 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w588 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w588 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w588 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 p2 g2 w587 hR; omega); (next => clear * - j2 p2 g2 w587 hR; omega)
  clear A586
  rcases hs589 with hs589 | hs589 | hs589
  ·
    have l590 := L3 (0) (s 2 + q) (by clear * - hs589; omega) (by clear * - hs589; omega)
    have l591 := L3 (0) (s 2 + q - 1) (by clear * - hs589; omega) (by clear * - hs589; omega)
    have A592 := loc2t (s 5 + q)
    have w593 := Wc (s 5) (s 5 + q) (by ring)
    have w594 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_12_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A592 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m5 m6 m7 m8 m9 hlast hs589; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w594 hR; omega); (next => clear * - j5 g5 w594 hR; omega); (next => clear * - j0 j1 j4 j7 j8 j9 p1 p2 p4 p5 p7 p8 p9 p0 g0 g1 g4 g7 g8 g9 w588 l591 w594 hR; omega); (next => clear * - j5 j7 p7 g5 g7 w593 w594 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w593 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w593 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w593 hR; omega); (next => clear * - j0 j1 j4 j9 p1 p2 p4 p5 p9 p0 g0 g1 g4 g9 w588 l591 w594 hR; omega); (next => clear * - j0 j1 j4 p1 p2 p4 p5 p0 g0 g1 g4 w588 l591 w594 hR; omega); (next => clear * - j0 j1 j4 p1 p2 p4 p5 p0 g0 g1 g4 w588 l591 w594 hR; omega); (next => clear * - j1 j4 p1 p2 p4 p5 g1 g4 w588 l591 w594 hR; omega); (next => clear * - j1 j4 p1 p2 p4 p5 g1 g4 w588 l591 w594 hR; omega); (next => clear * - j0 j1 j6 j7 j8 j9 p1 p6 p7 p8 p9 p0 g0 g1 g6 g7 g8 g9 w593 hR; omega); (next => clear * - j0 j1 j6 j7 j8 j9 p1 p2 p6 p7 p8 p9 p0 g0 g1 g6 g7 g8 g9 w587 w588 l590 l591 w593 hR; omega); (next => clear * - j2 j4 p4 p5 g2 g4 w588 l591 w594 hR; omega); (next => clear * - j2 j4 p4 p5 g2 g4 w588 l591 w594 hR; omega); (next => clear * - j0 j1 j6 j7 j8 j9 p1 p2 p6 p7 p8 p9 p0 g0 g1 g6 g7 g8 g9 w588 l591 w593 hR; omega))
  ·
    have l595 := L5 (0) (s 2 + q) (by clear * - hs589; omega) (by clear * - m5 hs589; omega)
    have l596 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs589; omega) (by clear * - hs589; omega)
    have A597 := loc2t (s 0 + q)
    have w598 := Wc (s 0) (s 0 + q) (by ring)
    have w599 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs600 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_2_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A597 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 hs589; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j4 j6 j7 j8 j9 k3 k4 p1 p2 p3 p4 p6 p7 p8 p9 p0 g1 g6 g7 g8 g9 w587 w588 l595 l596 w599 hR; omega); (next => clear * - j0 j1 j3 j4 j6 j7 j8 j9 k3 k4 p1 p2 p3 p4 p6 p7 p8 p9 p0 g1 g6 g7 g8 g9 w587 w588 l595 l596 w599 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w599 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w599 hR; omega); (next => clear * - j0 j6 j7 j8 j9 p6 p7 p8 p9 p0 g0 g6 g7 g8 g9 w587 l595 w598 hR; omega); (next => clear * - j6 j7 j8 j9 p6 p7 p8 p9 p0 g6 g7 g8 g9 w587 l595 w599 hR; omega); (next => clear * - j0 j3 j6 j7 j8 j9 k3 p3 p6 p7 p8 p9 p0 g6 g7 g8 g9 w587 l595 w598 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w588 l596 w599 hR; omega)
    clear A597
    have l601 := L4 (0) (s 0 + q) (by clear * - hs600; omega) (by clear * - m0 m1 hs589; omega)
    have l602 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs600; omega) (by clear * - hs600; omega)
    have A603 := loc2t (s 1 + q)
    have w604 := Wc (s 1) (s 1 + q) (by ring)
    have w605 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs606 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs589 hs600; omega
    clear A603
    have l607 := L4 (0) (s 1 + q) (by clear * - hs606; omega) (by clear * - hs606; omega)
    have l608 := L4 (0) (s 1 + q - 1) (by clear * - hs606; omega) (by clear * - hs606; omega)
    have A609 := loc2t (s 3 + q)
    have w610 := Wc (s 3) (s 3 + q) (by ring)
    have w611 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A609 (by clear * - m2 hs589; omega) (by clear * - hq1 m3 hs600; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 j8 j9 p6 p7 p8 p9 p0 g6 g7 g8 g9 w599 l602 w610 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w599 l602 w610 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w599 l602 w610 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w599 l602 w610 hR; omega); (next => clear * - j6 j7 p3 p6 p7 g6 g7 w587 l595 w611 hR; omega); (next => clear * - j6 j7 p3 p6 p7 g6 g7 w587 l595 w611 hR; omega); (next => clear * - j6 j7 j8 p3 p6 p7 p8 g6 g7 g8 w587 l595 w611 hR; omega); (next => clear * - j6 j7 j8 p3 p6 p7 p8 g6 g7 g8 w587 l595 w611 hR; omega); (next => clear * - j6 j7 j8 j9 p3 p6 p7 p8 p9 g6 g7 g8 g9 w587 l595 w611 hR; omega))
  ·
    have l612 := L0 (1) (s 2 + q) (by clear * - hs589; omega) (by clear * - hs589; omega)
    have l613 := L0 (1) (s 2 + q - 1) (by clear * - hs589; omega) (by clear * - hs589; omega)
    have A614 := loc2t (s 5 + q)
    have w615 := Wc (s 5) (s 5 + q) (by ring)
    have w616 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A614 (by clear * - m2 m3 m4 hs589; omega) (by clear * - hq1 m5 m6 m7 m8 m9 hlast hs589; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w587 l612 w616 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w587 l612 w616 hR; omega); (next => clear * - j0 j1 j6 j7 j8 j9 p1 p6 p7 p8 p9 p0 g0 g1 g6 g7 g8 g9 w615 hR; omega))
theorem sub1002483 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1002484 := loc2t (s 5 + q)
  have w1002485 := Wc (s 5) (s 5 + q) (by ring)
  have w1002486 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs1002487 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) ∨ s 5 + q = (s 2 + 1 * K) ∨ ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by have hR := rT_12_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002484 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w1002486 hR; omega); (next => clear * - j5 g5 w1002486 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j7 p7 g5 g7 w1002485 w1002486 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w1002485 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w1002485 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w1002485 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 p0 g0 g5 w1002485 w1002486 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p1 g1 g5 w1002485 w1002486 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002486 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002486 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 p5 g5 w1002485 hR; omega); (next => clear * - j5 p5 g5 w1002485 hR; omega)
  clear A1002484
  rcases hs1002487 with hs1002487 | hs1002487 | hs1002487 | hs1002487 | hs1002487 | hs1002487 | hs1002487
  ·
    have l1002488 := L6 (0) (s 5 + q) (by clear * - hs1002487; omega) (by clear * - hs1002487; omega)
    have l1002489 := L6 (0) (s 5 + q - 1) (by clear * - hs1002487; omega) (by clear * - hs1002487; omega)
    have A1002490 := loc2u (s 9 - q)
    have w1002491 := Wc (s 9 - q) (s 9) (by ring)
    have w1002492 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs1002493 : ((s 7 + 0 * K) < s 9 - q ∧ s 9 - q < (s 8 + 0 * K)) := by have hR := rU_32_38 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002490 (by clear * - m7 m8 hs1002487; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1002485 l1002488 w1002492 hR; omega); (next => clear * - j5 j7 j8 p7 p8 p9 g5 g7 g8 w1002486 l1002489 w1002492 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1002492 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1002492 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1002491 hR; omega); (next => clear * - j9 p9 g9 w1002491 hR; omega)
    clear A1002490
    have l1002494 := L7 (0) (s 9 - q) (by clear * - hs1002493; omega) (by clear * - hs1002493; omega)
    have l1002495 := L7 (0) (s 9 - q - 1) (by clear * - hs1002493; omega) (by clear * - hs1002493; omega)
    have A1002496 := loc2t (s 0 + q)
    have w1002497 := Wc (s 0) (s 0 + q) (by ring)
    have w1002498 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002496 (by clear * - hA m0 m1 m2 m3 m4 m9 hlast hs1002487 hs1002493; omega) (by clear * - m0 m1 m2 m3 m4 hs1002487; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j7 p7 p0 g5 g7 w1002486 l1002489 w1002491 l1002494 w1002498 hR; omega); (next => clear * - j5 j7 p7 p0 g5 g7 w1002486 l1002489 w1002491 l1002494 w1002498 hR; omega); (next => clear * - j0 j7 p7 p0 g0 g7 w1002491 l1002494 w1002497 hR; omega))
  ·
    have l1002499 := L9 (0) (s 5 + q) (by clear * - hs1002487; omega) (by clear * - m9 hlast hs1002487; omega)
    have l1002500 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs1002487; omega) (by clear * - hs1002487; omega)
    have A1002501 := loc2t (s 9 + q)
    have w1002502 := Wc (s 9) (s 9 + q) (by ring)
    have w1002503 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1002504 : s 9 + q = (s 2 + 1 * K) := by have hR := rT_20_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002501 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1002487; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1002485 l1002499 w1002503 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1002485 l1002499 w1002503 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1002485 l1002499 w1002502 w1002503 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1002502 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1002502 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 p9 g3 g4 w1002486 l1002500 w1002503 hR; omega); (next => clear * - j3 j4 p3 p4 p5 p9 g3 g4 w1002486 l1002500 w1002503 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1002485 l1002499 w1002502 w1002503 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 g6 g7 g8 w1002485 w1002486 l1002499 l1002500 w1002502 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 g6 g7 g8 w1002485 w1002486 l1002499 l1002500 w1002502 hR; omega)
    clear A1002501
    have l1002505 := L2 (1) (s 9 + q) (by clear * - hs1002504; omega) (by clear * - m2 hs1002504; omega)
    have l1002506 := L1 (1) (s 9 + q - 1) (by clear * - m1 hs1002504; omega) (by clear * - hs1002504; omega)
    have A1002507 := loc2t (s 2 + q)
    have w1002508 := Wc (s 2) (s 2 + q) (by ring)
    have w1002509 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1002510 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002507 (by clear * - hA m5 m6 m7 m8 hs1002487 hs1002504; omega) (by clear * - hq1 hs1002504; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002485 l1002499 w1002509 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002485 l1002499 w1002509 hR; omega); (next => clear * - j7 j8 p2 p7 p8 p9 g7 g8 w1002503 l1002506 w1002509 hR; omega); (next => clear * - j0 j1 j7 p1 p2 p7 p0 g0 g1 g7 w1002502 l1002505 w1002508 w1002509 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002486 l1002500 w1002508 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002486 l1002500 w1002508 hR; omega)
    clear A1002507
    have l1002511 := L7 (0) (s 2 + q) (by clear * - hs1002510; omega) (by clear * - hs1002510; omega)
    have l1002512 := L7 (0) (s 2 + q - 1) (by clear * - hs1002510; omega) (by clear * - hs1002510; omega)
    have A1002513 := loc2u (s 2 - q)
    have w1002514 := Wc (s 2 - q) (s 2) (by ring)
    have w1002515 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1002516 : s 2 - q = (s 9 - 1 * K) := by clear * - hs1002504; omega
    clear A1002513
    have l1002517 := L9 (-1) (s 2 - q) (by clear * - hs1002504; omega) (by clear * - m9 hlast hs1002504; omega)
    have l1002518 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hs1002504; omega) (by clear * - hs1002516; omega)
    have A1002519 := loc2u (s 5 - q)
    have w1002520 := Wc (s 5 - q) (s 5) (by ring)
    have w1002521 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002519 (by clear * - m2 m3 m4 hs1002504; omega) (by clear * - m5 m6 hs1002510; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002502 l1002505 w1002521 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002502 l1002505 w1002521 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w1002508 w1002509 l1002511 l1002512 w1002521 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1002485 l1002499 w1002520 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1002485 l1002499 w1002520 hR; omega))
  ·
    have l1002522 := L9 (0) (s 5 + q) (by clear * - hs1002487; omega) (by clear * - hs1002487; omega)
    have l1002523 := L9 (0) (s 5 + q - 1) (by clear * - hs1002487; omega) (by clear * - hs1002487; omega)
    have A1002524 := loc2t (s 2 + q)
    have w1002525 := Wc (s 2) (s 2 + q) (by ring)
    have w1002526 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_6_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002524 (by clear * - hq1 hq2; omega) (by clear * - m2 m3 m4 hs1002487; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w1002526 hR; omega); (next => clear * - j2 g2 w1002526 hR; omega); (next => clear * - j0 j1 j4 p1 p2 p4 p5 p0 g0 g1 g4 w1002486 l1002523 w1002526 hR; omega); (next => clear * - j0 j1 j4 p1 p2 p4 p5 p0 g0 g1 g4 w1002486 l1002523 w1002526 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002486 l1002523 w1002526 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002486 l1002523 w1002526 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002485 l1002522 w1002526 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002485 l1002522 w1002526 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w1002486 l1002523 w1002525 w1002526 hR; omega); (next => clear * - j0 j1 j5 j6 k6 p1 p2 p6 p0 g1 g5 w1002486 l1002523 w1002526 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w1002486 l1002523 w1002525 w1002526 hR; omega); (next => clear * - j0 j1 j3 j4 j8 p1 p2 p3 p4 p5 p8 p0 g0 g1 g3 g4 g8 w1002486 l1002523 w1002525 w1002526 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w1002486 l1002523 w1002525 w1002526 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002486 l1002523 w1002525 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002526 hR; omega))
  ·
    have l1002527 := L0 (1) (s 5 + q) (by clear * - hs1002487; omega) (by clear * - hs1002487; omega)
    have l1002528 := L0 (1) (s 5 + q - 1) (by clear * - hs1002487; omega) (by clear * - hs1002487; omega)
    have A1002529 := loc2t (s 8 + q)
    have w1002530 := Wc (s 8) (s 8 + q) (by ring)
    have w1002531 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1002532 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_22_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002529 (by clear * - m5 m6 m7 hs1002487; omega) (by clear * - hq1 m8 m9 hlast hs1002487; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1002485 l1002527 w1002531 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1002485 l1002527 w1002531 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 j6 j7 j8 p3 p4 p5 p6 p7 p8 g3 g4 g6 g7 g8 w1002485 w1002486 l1002527 l1002528 w1002530 hR; omega); (next => clear * - j3 j4 j6 j7 p3 p4 p5 p6 p7 p8 g3 g4 g6 g7 w1002485 w1002486 l1002527 l1002528 w1002531 hR; omega); (next => clear * - j3 j4 j6 j7 p3 p4 p5 p6 p7 p8 g3 g4 g6 g7 w1002485 w1002486 l1002527 l1002528 w1002531 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w1002485 w1002486 l1002527 l1002528 w1002531 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w1002485 w1002486 l1002527 l1002528 w1002531 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 g6 g7 g8 w1002485 w1002486 l1002527 l1002528 w1002530 hR; omega)
    clear A1002529
    have l1002533 := L1 (1) (s 8 + q) (by clear * - hs1002532; omega) (by clear * - hs1002532; omega)
    have l1002534 := L1 (1) (s 8 + q - 1) (by clear * - hs1002532; omega) (by clear * - hs1002532; omega)
    have A1002535 := loc2t (s 1 + q)
    have w1002536 := Wc (s 1) (s 1 + q) (by ring)
    have w1002537 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1002538 : s 1 + q = (s 7 + 0 * K) := by have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002535 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1002532; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 j8 p1 p6 p7 p8 g6 g7 g8 w1002485 l1002527 w1002530 l1002533 w1002537 hR; omega); (next => clear * - j2 p2 g2 w1002536 hR; omega); (next => clear * - j2 p2 g2 w1002536 hR; omega); (next => clear * - j1 j4 p1 p4 p5 g1 g4 w1002486 l1002528 w1002536 hR; omega); (next => clear * - j1 j4 p1 p4 p5 g1 g4 w1002486 l1002528 w1002536 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 g6 g7 g8 w1002485 w1002486 l1002527 l1002528 w1002530 l1002533 w1002536 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 g6 g7 g8 w1002485 w1002486 l1002527 l1002528 w1002530 l1002533 w1002536 hR; omega); (next => clear * - j1 j5 p1 g1 g5 w1002486 l1002528 w1002536 hR; omega); (next => clear * - j1 j5 p1 g1 g5 w1002486 l1002528 w1002536 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1002530 l1002533 w1002536 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w1002530 l1002533 w1002536 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p1 p6 p7 g6 g7 w1002485 l1002527 w1002537 hR; omega)
    clear A1002535
    have l1002539 := L7 (0) (s 1 + q) (by clear * - hs1002538; omega) (by clear * - hq1 hs1002532; omega)
    have l1002540 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs1002538; omega) (by clear * - hs1002538; omega)
    have A1002541 := loc2t (s 2 + q)
    have w1002542 := Wc (s 2) (s 2 + q) (by ring)
    have w1002543 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1002544 : s 2 + q = (s 9 + 0 * K) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002541 (by clear * - hs1002532 hs1002538; omega) (by clear * - m2 m3 m4 hs1002487; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 j4 p1 p3 p4 p5 p8 g1 g3 g4 w1002486 l1002528 w1002531 l1002534 w1002542 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w1002486 l1002528 w1002530 l1002533 w1002542 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w1002486 l1002528 w1002530 l1002533 w1002542 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002543 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002543 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002486 l1002528 w1002542 hR; omega)
    clear A1002541
    have l1002545 := L9 (0) (s 2 + q) (by clear * - hs1002544; omega) (by clear * - m9 hlast hs1002544; omega)
    have l1002546 := L8 (0) (s 2 + q - 1) (by clear * - m8 hs1002544; omega) (by clear * - hs1002544; omega)
    have A1002547 := loc2t (s 6 + q)
    have w1002548 := Wc (s 6) (s 6 + q) (by ring)
    have w1002549 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1002550 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hq1 m5 m6 hs1002487 hs1002538; omega
    clear A1002547
    have l1002551 := L0 (1) (s 6 + q) (by clear * - hs1002550; omega) (by clear * - hs1002550; omega)
    have l1002552 := L0 (1) (s 6 + q - 1) (by clear * - hs1002550; omega) (by clear * - hs1002550; omega)
    have A1002553 := loc2t (s 7 + q)
    have w1002554 := Wc (s 7) (s 7 + q) (by ring)
    have w1002555 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002553 (by clear * - m5 m6 hs1002487; omega) (by clear * - hq1 hs1002538; omega); clear * - j6 j7 p6 p7 g6 g7 w1002485 l1002527 w1002554 hR; omega)
  ·
    have l1002556 := L1 (1) (s 5 + q) (by clear * - hs1002487; omega) (by clear * - hs1002487; omega)
    have l1002557 := L1 (1) (s 5 + q - 1) (by clear * - hs1002487; omega) (by clear * - hs1002487; omega)
    have A1002558 := loc2t (s 8 + q)
    have w1002559 := Wc (s 8) (s 8 + q) (by ring)
    have w1002560 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_24_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002558 (by clear * - m5 m6 m7 hs1002487; omega) (by clear * - hq1 m0 m8 m9 hlast hs1002487; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1002485 l1002556 w1002560 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1002485 l1002556 w1002560 hR; omega); (next => clear * - j2 j6 j7 p2 p6 p7 p8 g2 g6 g7 w1002485 l1002556 w1002560 hR; omega); (next => clear * - j3 j4 j6 j7 p3 p4 p5 p6 p7 p8 g3 g4 g6 g7 w1002485 w1002486 l1002556 l1002557 w1002560 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w1002485 w1002486 l1002556 l1002557 w1002560 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w1002485 w1002486 l1002556 l1002557 w1002560 hR; omega); (next => clear * - j6 j7 j8 p5 p6 p7 p8 g6 g7 g8 w1002485 w1002486 l1002556 l1002557 w1002559 hR; omega))
  ·
    have l1002561 := L2 (1) (s 5 + q) (by clear * - hs1002487; omega) (by clear * - m2 hs1002487; omega)
    have l1002562 := L1 (1) (s 5 + q - 1) (by clear * - m1 hs1002487; omega) (by clear * - hs1002487; omega)
    have A1002563 := loc2t (s 2 + q)
    have w1002564 := Wc (s 2) (s 2 + q) (by ring)
    have w1002565 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1002566 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) := by have hR := rT_6_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002563 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1002487; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 g2 w1002565 hR; omega); (next => clear * - j2 g2 w1002565 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 p4 g2 g4 w1002564 w1002565 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1002564 hR; omega)
    clear A1002563
    have l1002567 := L3 (0) (s 2 + q) (by clear * - hs1002566; omega) (by clear * - hs1002566; omega)
    have l1002568 := L3 (0) (s 2 + q - 1) (by clear * - hs1002566; omega) (by clear * - hs1002566; omega)
    have A1002569 := loc2t (s 8 + q)
    have w1002570 := Wc (s 8) (s 8 + q) (by ring)
    have w1002571 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002569 (by clear * - m5 m6 m7 hs1002487; omega) (by clear * - m0 m1 m8 m9 hlast hs1002566; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1002485 l1002561 w1002571 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w1002485 l1002561 w1002571 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 g6 g7 g8 w1002485 l1002561 w1002564 l1002567 w1002570 hR; omega))
  ·
    have l1002572 := L3 (1) (s 5 + q) (by clear * - hs1002487; omega) (by clear * - hs1002487; omega)
    have l1002573 := L3 (1) (s 5 + q - 1) (by clear * - hs1002487; omega) (by clear * - hs1002487; omega)
    have A1002574 := loc2t (s 2 + q)
    have w1002575 := Wc (s 2) (s 2 + q) (by ring)
    have w1002576 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1002577 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) := by have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002574 (by clear * - m0 m1 m5 m6 m7 m8 m9 hlast hs1002487; omega) (by clear * - hq1 m2 hs1002487; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j4 p4 g2 g4 w1002575 w1002576 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1002575 hR; omega)
    clear A1002574
    have l1002578 := L3 (0) (s 2 + q) (by clear * - hs1002577; omega) (by clear * - hs1002577; omega)
    have l1002579 := L3 (0) (s 2 + q - 1) (by clear * - hs1002577; omega) (by clear * - hs1002577; omega)
    have A1002580 := loc2t (s 0 + q)
    have w1002581 := Wc (s 0) (s 0 + q) (by ring)
    have w1002582 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002580 (by clear * - m5 m6 m7 m8 m9 hlast hs1002487; omega) (by clear * - m0 m1 hs1002577; omega); clear * - j0 j1 p1 p2 g0 g1 w1002576 l1002579 w1002582 hR; omega)
theorem sub2001304 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2001305 := loc2t (s 2 + q)
  have w2001306 := Wc (s 2) (s 2 + q) (by ring)
  have w2001307 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs2001308 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by have hR := rT_6_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001305 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w2001307 hR; omega); (next => clear * - j2 g2 w2001307 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 p4 g2 g4 w2001306 w2001307 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2001306 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j6 p6 g2 g6 w2001306 w2001307 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p7 g2 g7 w2001306 w2001307 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2001307 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2001307 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2001307 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2001307 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 p2 g2 w2001306 hR; omega); (next => clear * - j2 p2 g2 w2001306 hR; omega)
  clear A2001305
  rcases hs2001308 with hs2001308 | hs2001308 | hs2001308 | hs2001308 | hs2001308 | hs2001308 | hs2001308
  ·
    have l2001309 := L3 (0) (s 2 + q) (by clear * - hs2001308; omega) (by clear * - hs2001308; omega)
    have l2001310 := L3 (0) (s 2 + q - 1) (by clear * - hs2001308; omega) (by clear * - hs2001308; omega)
    have A2001311 := loc2t (s 8 + q)
    have w2001312 := Wc (s 8) (s 8 + q) (by ring)
    have w2001313 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2001314 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) := by have hR := rT_18_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001311 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m8 m9 hlast hs2001308; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2001313 hR; omega); (next => clear * - j8 g8 w2001313 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p0 g0 g8 w2001312 w2001313 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2001312 hR; omega); (next => clear * - j1 j8 p1 g1 g8 w2001312 w2001313 hR; omega); (next => clear * - j0 j1 j9 p1 p9 p0 g0 g1 g9 w2001312 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2001306 w2001307 l2001309 l2001310 w2001312 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2001306 w2001307 l2001309 l2001310 w2001312 hR; omega); (next => clear * - j2 j8 g2 g8 w2001307 l2001310 w2001312 w2001313 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2001307 l2001310 w2001312 hR; omega)
    clear A2001311
    have l2001315 := L9 (0) (s 8 + q) (by clear * - hs2001314; omega) (by clear * - hs2001314; omega)
    have l2001316 := L9 (0) (s 8 + q - 1) (by clear * - hs2001314; omega) (by clear * - hs2001314; omega)
    have A2001317 := loc2t (s 4 + q)
    have w2001318 := Wc (s 4) (s 4 + q) (by ring)
    have w2001319 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001317 (by clear * - hA m0 m1 m4 m5 m6 m7 hs2001308 hs2001314; omega) (by clear * - m4 m5 m6 m7 hs2001314; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w2001307 l2001310 w2001312 l2001315 w2001319 hR; omega); (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w2001307 l2001310 w2001312 l2001315 w2001319 hR; omega); (next => clear * - j0 j1 p1 p2 p4 p0 g0 g1 w2001307 l2001310 w2001319 hR; omega))
  ·
    have l2001320 := L5 (0) (s 2 + q) (by clear * - hs2001308; omega) (by clear * - m5 hs2001308; omega)
    have l2001321 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs2001308; omega) (by clear * - hs2001308; omega)
    have A2001322 := loc2u (s 5 - q)
    have w2001323 := Wc (s 5 - q) (s 5) (by ring)
    have w2001324 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2001325 : s 5 - q = (s 2 + 0 * K) := by clear * - hs2001308; omega
    clear A2001322
    have l2001326 := L2 (0) (s 5 - q) (by clear * - hs2001308; omega) (by clear * - m2 hs2001308; omega)
    have l2001327 := L1 (0) (s 5 - q - 1) (by clear * - m1 hs2001308; omega) (by clear * - hs2001308; omega)
    have A2001328 := loc2t (s 8 + q)
    have w2001329 := Wc (s 8) (s 8 + q) (by ring)
    have w2001330 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2001331 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) ∨ s 8 + q = (s 2 + 1 * K) := by have hR := rT_18_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001328 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m8 m9 hlast hs2001308; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2001330 hR; omega); (next => clear * - j8 g8 w2001330 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j3 j4 j6 j7 j8 k3 k4 p1 p2 p3 p4 p6 p7 p8 p0 g1 g6 g7 g8 w2001306 w2001307 l2001320 l2001321 w2001329 w2001330 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2001329 hR; omega); (next => clear * - j1 j8 p1 g1 g8 w2001329 w2001330 hR; omega); (next => clear * - j0 j1 j9 p1 p9 p0 g0 g1 g9 w2001329 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2001306 l2001320 w2001330 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2001306 l2001320 w2001330 hR; omega); (next => clear * - j0 j1 j4 j9 k4 p1 p2 p4 p9 p0 g1 g9 w2001307 l2001321 w2001329 hR; omega); (next => clear * - j4 j8 p4 g4 g8 w2001329 w2001330 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2001307 l2001321 w2001329 hR; omega)
    clear A2001328
    rcases hs2001331 with hs2001331 | hs2001331
    ·
      have l2001332 := L9 (0) (s 8 + q) (by clear * - hs2001331; omega) (by clear * - hs2001331; omega)
      have l2001333 := L9 (0) (s 8 + q - 1) (by clear * - hs2001331; omega) (by clear * - hs2001331; omega)
      have A2001334 := loc2t (s 0 + q)
      have w2001335 := Wc (s 0) (s 0 + q) (by ring)
      have w2001336 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2001337 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_6_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001334 (by clear * - hA m2 m3 m4 m5 m6 m7 hs2001308 hs2001331; omega) (by clear * - m0 m1 hs2001308; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j6 j7 p6 p7 p8 p0 g0 g6 g7 w2001306 l2001320 w2001330 l2001333 w2001335 hR; omega); (next => clear * - j6 j7 p6 p7 p8 p0 g6 g7 w2001306 l2001320 w2001330 l2001333 w2001336 hR; omega); (next => clear * - j0 j3 j6 j7 k3 p3 p6 p7 p8 p0 g6 g7 w2001306 l2001320 w2001330 l2001333 w2001335 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w2001307 l2001321 w2001336 hR; omega)
      clear A2001334
      have l2001338 := L4 (0) (s 0 + q) (by clear * - hs2001337; omega) (by clear * - m0 m1 hs2001308; omega)
      have l2001339 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2001337; omega) (by clear * - hs2001337; omega)
      have A2001340 := loc2t (s 1 + q)
      have w2001341 := Wc (s 1) (s 1 + q) (by ring)
      have w2001342 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2001343 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs2001308 hs2001337; omega
      clear A2001340
      have l2001344 := L4 (0) (s 1 + q) (by clear * - hs2001343; omega) (by clear * - hs2001343; omega)
      have l2001345 := L4 (0) (s 1 + q - 1) (by clear * - hs2001343; omega) (by clear * - hs2001343; omega)
      have A2001346 := loc2t (s 4 + q)
      have w2001347 := Wc (s 4) (s 4 + q) (by ring)
      have w2001348 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001346 (by clear * - hA m5 m6 m7 hs2001331 hs2001337 hs2001343; omega) (by clear * - m5 m6 m7 hs2001331 hs2001343; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2001307 l2001321 w2001329 l2001332 w2001347 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2001307 l2001321 w2001347 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w2001307 l2001321 w2001347 hR; omega))
    ·
      have l2001349 := L2 (1) (s 8 + q) (by clear * - hs2001331; omega) (by clear * - m2 hs2001331; omega)
      have l2001350 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs2001331; omega) (by clear * - hs2001331; omega)
      have A2001351 := loc2t (s 5 + q)
      have w2001352 := Wc (s 5) (s 5 + q) (by ring)
      have w2001353 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs2001354 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001351 (by clear * - hA m0 m1 m8 m9 hlast hs2001308 hs2001331; omega) (by clear * - hq1 hs2001308; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w2001329 l2001349 w2001353 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w2001329 l2001349 w2001353 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w2001307 l2001321 w2001353 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w2001307 l2001321 w2001353 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w2001306 l2001320 w2001352 w2001353 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2001330 l2001350 w2001352 hR; omega)
      clear A2001351
      have l2001355 := L0 (1) (s 5 + q) (by clear * - hs2001354; omega) (by clear * - hs2001354; omega)
      have l2001356 := L0 (1) (s 5 + q - 1) (by clear * - hs2001354; omega) (by clear * - hs2001354; omega)
      have A2001357 := loc2u (s 2 - q)
      have w2001358 := Wc (s 2 - q) (s 2) (by ring)
      have w2001359 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs2001360 : s 2 - q = (s 8 - 1 * K) := by clear * - hs2001331; omega
      clear A2001357
      have l2001361 := L8 (-1) (s 2 - q) (by clear * - hs2001331; omega) (by clear * - m8 hs2001360; omega)
      have l2001362 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hs2001331; omega) (by clear * - hs2001331; omega)
      have A2001363 := loc2u (s 8 - q)
      have w2001364 := Wc (s 8 - q) (s 8) (by ring)
      have w2001365 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
      exfalso; (have hR := rU_26_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001363 (by clear * - m5 m6 m7 hs2001308; omega) (by clear * - m8 m9 hlast hs2001354; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w2001330 l2001350 w2001353 l2001356 w2001365 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w2001330 l2001350 w2001353 l2001356 w2001365 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w2001352 w2001353 l2001355 l2001356 w2001365 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2001329 l2001349 w2001364 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w2001329 l2001349 w2001364 hR; omega))
  ·
    have l2001366 := L5 (0) (s 2 + q) (by clear * - hs2001308; omega) (by clear * - hs2001308; omega)
    have l2001367 := L5 (0) (s 2 + q - 1) (by clear * - hs2001308; omega) (by clear * - hs2001308; omega)
    have A2001368 := loc2t (s 8 + q)
    have w2001369 := Wc (s 8) (s 8 + q) (by ring)
    have w2001370 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_18_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001368 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m8 m9 hlast hs2001308; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2001370 hR; omega); (next => clear * - j0 j1 j6 j7 p1 p2 p6 p7 p8 p0 g0 g1 g6 g7 w2001307 l2001367 w2001369 w2001370 hR; omega); (next => clear * - j0 j1 j6 j7 p1 p2 p6 p7 p8 p0 g0 g1 g6 g7 w2001307 l2001367 w2001370 hR; omega); (next => clear * - j0 j1 j6 j7 p1 p2 p6 p7 p8 p0 g0 g1 g6 g7 w2001307 l2001367 w2001370 hR; omega); (next => clear * - j1 j6 j7 p1 p2 p6 p7 p8 g1 g6 g7 w2001307 l2001367 w2001370 hR; omega); (next => clear * - j1 j6 j7 p1 p2 p6 p7 p8 g1 g6 g7 w2001307 l2001367 w2001370 hR; omega); (next => clear * - j6 j7 p2 p6 p7 p8 g6 g7 w2001307 l2001367 w2001370 hR; omega); (next => clear * - j6 j7 p2 p6 p7 p8 g6 g7 w2001307 l2001367 w2001370 hR; omega); (next => clear * - j2 j6 j7 p6 p7 p8 g2 g6 g7 w2001307 l2001367 w2001370 hR; omega); (next => clear * - j2 j6 j7 p6 p7 p8 g2 g6 g7 w2001307 l2001367 w2001370 hR; omega); (next => clear * - j0 j1 j2 j3 j6 j7 j9 k3 p1 p2 p3 p6 p7 p8 p9 p0 g1 g2 g6 g7 g9 w2001307 l2001367 w2001369 w2001370 hR; omega); (next => clear * - j4 j8 p4 g4 g8 w2001369 w2001370 hR; omega); (next => clear * - j0 j1 j3 j4 j9 p1 p2 p3 p4 p9 p0 g0 g1 g3 g4 g9 w2001306 w2001307 l2001366 l2001367 w2001369 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w2001307 l2001367 w2001369 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2001370 hR; omega))
  ·
    have l2001371 := L6 (0) (s 2 + q) (by clear * - hs2001308; omega) (by clear * - hs2001308; omega)
    have l2001372 := L6 (0) (s 2 + q - 1) (by clear * - hs2001308; omega) (by clear * - hs2001308; omega)
    have A2001373 := loc2t (s 5 + q)
    have w2001374 := Wc (s 5) (s 5 + q) (by ring)
    have w2001375 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_14_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001373 (by clear * - m2 m3 m4 hs2001308; omega) (by clear * - hq1 m5 hs2001308; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w2001306 l2001371 w2001375 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w2001306 l2001371 w2001375 hR; omega); (next => clear * - j3 j4 j6 p3 p4 p5 p6 g3 g4 g6 w2001306 l2001371 w2001374 w2001375 hR; omega); (next => clear * - j0 j1 j6 j9 k6 p1 p2 p6 p9 p0 g1 g9 w2001307 l2001372 w2001374 hR; omega); (next => clear * - j3 j4 j6 p3 p4 p5 p6 g3 g4 g6 w2001306 l2001371 w2001374 w2001375 hR; omega); (next => clear * - j0 j1 j3 j4 j7 j8 j9 k7 p1 p2 p3 p4 p5 p7 p8 p9 p0 g1 g3 g4 g8 g9 w2001306 w2001307 l2001371 l2001372 w2001375 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w2001306 w2001307 l2001371 l2001372 w2001375 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w2001306 w2001307 l2001371 l2001372 w2001375 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w2001306 w2001307 l2001371 l2001372 w2001375 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w2001306 w2001307 l2001371 l2001372 w2001375 hR; omega); (next => clear * - j2 j6 p2 p6 g2 g6 w2001306 l2001371 w2001374 hR; omega))
  ·
    have l2001376 := L7 (0) (s 2 + q) (by clear * - hs2001308; omega) (by clear * - hs2001308; omega)
    have l2001377 := L7 (0) (s 2 + q - 1) (by clear * - hs2001308; omega) (by clear * - hs2001308; omega)
    have A2001378 := loc2t (s 5 + q)
    have w2001379 := Wc (s 5) (s 5 + q) (by ring)
    have w2001380 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001378 (by clear * - m2 m3 m4 hs2001308; omega) (by clear * - hq1 m5 m6 hs2001308; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w2001306 l2001376 w2001380 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w2001306 l2001376 w2001380 hR; omega); (next => clear * - j3 j4 j6 j7 p3 p4 p5 p6 p7 g3 g4 g6 g7 w2001306 l2001376 w2001379 w2001380 hR; omega); (next => clear * - j3 j4 j8 p3 p4 p5 p8 g3 g4 g8 w2001306 l2001376 w2001380 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w2001306 w2001307 l2001376 l2001377 w2001380 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w2001306 w2001307 l2001376 l2001377 w2001380 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w2001306 w2001307 l2001376 l2001377 w2001380 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w2001306 w2001307 l2001376 l2001377 w2001380 hR; omega); (next => clear * - j2 j6 j7 p2 p6 p7 g2 g6 g7 w2001306 l2001376 w2001379 hR; omega))
  ·
    have l2001381 := L8 (0) (s 2 + q) (by clear * - hs2001308; omega) (by clear * - m8 hs2001308; omega)
    have l2001382 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs2001308; omega) (by clear * - hs2001308; omega)
    have A2001383 := loc2t (s 8 + q)
    have w2001384 := Wc (s 8) (s 8 + q) (by ring)
    have w2001385 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001383 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2001308; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w2001385 hR; omega); (next => clear * - j0 j1 p1 p2 p8 p0 g0 g1 w2001307 l2001382 w2001384 w2001385 hR; omega); (next => clear * - j0 j1 p1 p2 p8 p0 g0 g1 w2001307 l2001382 w2001385 hR; omega); (next => clear * - j0 j1 p1 p2 p8 p0 g0 g1 w2001307 l2001382 w2001385 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w2001384 hR; omega); (next => clear * - j1 j8 p1 g1 g8 w2001384 w2001385 hR; omega); (next => clear * - j0 j1 j9 p1 p9 p0 g0 g1 g9 w2001384 hR; omega))
  ·
    have l2001386 := L0 (1) (s 2 + q) (by clear * - hs2001308; omega) (by clear * - hs2001308; omega)
    have l2001387 := L0 (1) (s 2 + q - 1) (by clear * - hs2001308; omega) (by clear * - hs2001308; omega)
    have A2001388 := loc2t (s 5 + q)
    have w2001389 := Wc (s 5) (s 5 + q) (by ring)
    have w2001390 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2001391 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001388 (by clear * - m2 m3 m4 hs2001308; omega) (by clear * - hq1 m5 m6 m7 m8 m9 hlast hs2001308; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w2001306 l2001386 w2001390 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w2001306 l2001386 w2001390 hR; omega); (next => clear * - hR; omega)
    clear A2001388
    have l2001392 := L1 (1) (s 5 + q) (by clear * - hs2001391; omega) (by clear * - hs2001391; omega)
    have l2001393 := L1 (1) (s 5 + q - 1) (by clear * - hs2001391; omega) (by clear * - hs2001391; omega)
    have A2001394 := loc2t (s 0 + q)
    have w2001395 := Wc (s 0) (s 0 + q) (by ring)
    have w2001396 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_4_4 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2001394 (by clear * - m5 m6 m7 m8 m9 hlast hs2001391; omega) (by clear * - hq1 hs2001308; omega); clear * - j0 j1 p1 g0 g1 w2001396 hR; omega)
theorem sub3001828 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3001795 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    (hs3001813 : s 7 + q = (s 1 + 1 * K))
    (hs3001825 : s 1 - q = (s 7 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3001793 := Wc (s 8) (s 8 + q) (by ring)
  have w3001794 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3001807 := L1 (1) (s 8 + q) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
  have l3001808 := L1 (1) (s 8 + q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
  have w3001811 := Wc (s 7) (s 7 + q) (by ring)
  have w3001812 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l3001819 := L1 (1) (s 7 + q) (by clear * - hs3001813; omega) (by clear * - m7 hs3001795; omega)
  have l3001820 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs3001813; omega) (by clear * - hs3001813; omega)
  have w3001823 := Wc (s 1 - q) (s 1) (by ring)
  have w3001824 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l3001826 := L7 (-1) (s 1 - q) (by clear * - hs3001825; omega) (by clear * - hs3001795; omega)
  have l3001827 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs3001813; omega) (by clear * - hs3001813; omega)
  have A3001829 := loc2u (s 2 - q)
  have w3001830 := Wc (s 2 - q) (s 2) (by ring)
  have w3001831 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs3001832 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) ∨ s 2 - q = (s 9 - 1 * K) ∨ ((s 0 + 0 * K) < s 2 - q ∧ s 2 - q < (s 1 + 0 * K)) := by have hR := rU_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001829 (by clear * - hs3001795; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3001831 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3001831 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 p2 g2 w3001830 hR; omega); (next => clear * - j2 p2 g2 w3001830 hR; omega)
  clear A3001829
  rcases hs3001832 with hs3001832 | hs3001832 | hs3001832
  ·
    have l3001833 := L8 (-1) (s 2 - q) (by clear * - hs3001795; omega) (by clear * - hs3001832; omega)
    have l3001834 := L8 (-1) (s 2 - q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001832; omega)
    have A3001835 := loc2t (s 5 + q)
    have w3001836 := Wc (s 5) (s 5 + q) (by ring)
    have w3001837 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3001838 : s 5 + q = (s 8 + 0 * K) := by have hR := rT_12_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001835 (by clear * - hq1 hq2; omega) (by clear * - m5 m6 hs3001813; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w3001837 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 p7 g1 g3 g4 w3001793 l3001807 w3001812 l3001820 w3001830 l3001833 w3001836 w3001837 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 p7 g1 g3 g4 w3001793 l3001807 w3001812 l3001820 w3001830 l3001833 w3001837 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 p7 g1 g3 g4 w3001793 l3001807 w3001812 l3001820 w3001830 l3001833 w3001837 hR; omega); (next => clear * - j1 j3 j4 j6 p1 p3 p4 p5 p6 p7 g1 g3 g4 g6 w3001793 l3001807 w3001812 l3001820 w3001830 l3001833 w3001836 w3001837 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001830 l3001833 w3001837 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001830 l3001833 w3001837 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p3 p4 p5 p0 g0 g1 g3 g4 w3001793 l3001807 w3001830 l3001833 w3001837 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p3 p4 p5 p0 g0 g1 g3 g4 w3001793 l3001807 w3001830 l3001833 w3001837 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001793 l3001807 w3001830 l3001833 w3001837 hR; omega)
    clear A3001835
    have l3001839 := L8 (0) (s 5 + q) (by clear * - hs3001838; omega) (by clear * - hs3001832 hs3001838; omega)
    have l3001840 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs3001838; omega) (by clear * - hs3001838; omega)
    have A3001841 := loc2t (s 2 + q)
    have w3001842 := Wc (s 2) (s 2 + q) (by ring)
    have w3001843 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3001844 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001841 (by clear * - hA m5 m6 m7 hs3001795 hs3001838; omega) (by clear * - m2 m3 m4 hs3001838; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j6 p1 p2 p6 p7 g1 g6 w3001812 l3001820 w3001843 hR; omega); (next => clear * - j1 j6 p1 p2 p6 p7 g1 g6 w3001812 l3001820 w3001843 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001837 l3001840 w3001842 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001837 l3001840 w3001842 hR; omega)
    clear A3001841
    have l3001845 := L6 (0) (s 2 + q) (by clear * - hs3001844; omega) (by clear * - hs3001844; omega)
    have l3001846 := L6 (0) (s 2 + q - 1) (by clear * - hs3001844; omega) (by clear * - hs3001844; omega)
    have A3001847 := loc2u (s 4 - q)
    have w3001848 := Wc (s 4 - q) (s 4) (by ring)
    have w3001849 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001847 (by clear * - m2 m3 hs3001795; omega) (by clear * - hA m4 hs3001795 hs3001813 hs3001838 hs3001844; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w3001830 l3001833 w3001848 hR; omega); (next => clear * - j0 j1 j4 p1 p0 g0 g1 g4 w3001793 l3001807 w3001848 w3001849 hR; omega); (next => clear * - j0 j1 j3 p1 p3 p4 p0 g0 g1 g3 w3001793 l3001807 w3001830 l3001833 w3001849 hR; omega); (next => clear * - j0 j1 j3 p1 p3 p4 p0 g0 g1 g3 w3001793 l3001807 w3001830 l3001833 w3001849 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 g1 g3 g4 w3001793 l3001807 w3001830 l3001833 w3001848 hR; omega))
  ·
    have l3001850 := L9 (-1) (s 2 - q) (by clear * - hs3001832; omega) (by clear * - m9 hlast hs3001832; omega)
    have l3001851 := L8 (-1) (s 2 - q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001832; omega)
    have A3001852 := loc2t (s 9 + q)
    have w3001853 := Wc (s 9) (s 9 + q) (by ring)
    have w3001854 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs3001855 : s 9 + q = (s 2 + 1 * K) := by clear * - hs3001832; omega
    clear A3001852
    have l3001856 := L2 (1) (s 9 + q) (by clear * - hs3001832; omega) (by clear * - m2 hs3001832; omega)
    have l3001857 := L1 (1) (s 9 + q - 1) (by clear * - m8 hs3001795; omega) (by clear * - hs3001832; omega)
    have A3001858 := loc2u (s 5 - q)
    have w3001859 := Wc (s 5 - q) (s 5) (by ring)
    have w3001860 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs3001861 : ((s 0 + 0 * K) < s 5 - q ∧ s 5 - q < (s 1 + 0 * K)) ∨ s 5 - q = (s 2 + 0 * K) ∨ ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by have hR := rU_20_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001858 (by clear * - m2 m3 m4 hs3001832; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001830 l3001850 w3001860 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001830 l3001850 w3001860 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p1 g1 g5 w3001859 w3001860 hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w3001812 l3001820 w3001859 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001860 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001860 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 p5 g5 w3001859 hR; omega); (next => clear * - j5 p5 g5 w3001859 hR; omega)
    clear A3001858
    rcases hs3001861 with hs3001861 | hs3001861 | hs3001861
    ·
      have l3001862 := L0 (0) (s 5 - q) (by clear * - hs3001861; omega) (by clear * - hs3001861; omega)
      have l3001863 := L0 (0) (s 5 - q - 1) (by clear * - hs3001861; omega) (by clear * - hs3001861; omega)
      have A3001864 := loc2t (s 2 + q)
      have w3001865 := Wc (s 2) (s 2 + q) (by ring)
      have w3001866 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001864 (by clear * - hs3001795 hs3001861; omega) (by clear * - hq1 hs3001855; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w3001860 l3001863 w3001865 w3001866 hR; omega); (next => clear * - j1 j5 p1 p2 g1 g5 w3001860 l3001863 w3001866 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w3001860 l3001863 w3001865 w3001866 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 p8 g1 g3 g4 w3001794 l3001808 w3001860 l3001863 w3001865 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 p8 g1 g3 g4 w3001794 l3001808 w3001860 l3001863 w3001865 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001793 l3001807 w3001860 l3001863 w3001865 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001793 l3001807 w3001860 l3001863 w3001865 hR; omega))
    ·
      have l3001867 := L2 (0) (s 5 - q) (by clear * - hs3001861; omega) (by clear * - m2 hs3001861; omega)
      have l3001868 := L1 (0) (s 5 - q - 1) (by clear * - hs3001795 hs3001861; omega) (by clear * - hs3001861; omega)
      have A3001869 := loc2t (s 2 + q)
      have w3001870 := Wc (s 2) (s 2 + q) (by ring)
      have w3001871 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3001872 : s 2 + q = (s 5 + 0 * K) := by clear * - hs3001861; omega
      clear A3001869
      have l3001873 := L5 (0) (s 2 + q) (by clear * - hs3001861; omega) (by clear * - m5 hs3001861; omega)
      have l3001874 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs3001861; omega) (by clear * - hs3001861; omega)
      have A3001875 := loc2t (s 5 + q)
      have w3001876 := Wc (s 5) (s 5 + q) (by ring)
      have w3001877 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3001878 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001875 (by clear * - hA m5 m6 m7 hs3001795 hs3001832 hs3001861; omega) (by clear * - m5 m6 hs3001813; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 p1 p0 g0 g1 w3001860 l3001868 w3001877 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3001860 l3001868 w3001877 hR; omega); (next => clear * - hR; omega)
      clear A3001875
      have l3001879 := L0 (1) (s 5 + q) (by clear * - hs3001878; omega) (by clear * - hs3001878; omega)
      have l3001880 := L0 (1) (s 5 + q - 1) (by clear * - hs3001878; omega) (by clear * - hs3001878; omega)
      have A3001881 := loc2t (s 6 + q)
      have w3001882 := Wc (s 6) (s 6 + q) (by ring)
      have w3001883 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs3001884 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 hs3001813 hs3001878; omega
      clear A3001881
      have l3001885 := L0 (1) (s 6 + q) (by clear * - hs3001884; omega) (by clear * - hs3001884; omega)
      have l3001886 := L0 (1) (s 6 + q - 1) (by clear * - hs3001884; omega) (by clear * - hs3001884; omega)
      have A3001887 := loc2u (s 8 - q)
      have w3001888 := Wc (s 8 - q) (s 8) (by ring)
      have w3001889 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
      have hs3001890 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)) := by have hR := rU_26_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001887 (by clear * - m5 m6 m7 hs3001861; omega) (by clear * - m8 m9 hlast hs3001878; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001793 l3001807 w3001877 l3001880 w3001888 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001794 l3001808 w3001877 l3001880 w3001889 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w3001876 w3001877 l3001879 l3001880 w3001889 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w3001876 w3001877 l3001879 l3001880 w3001889 hR; omega); (next => clear * - hR; omega)
      clear A3001887
      have l3001891 := L4 (0) (s 8 - q) (by clear * - hs3001890; omega) (by clear * - hs3001890; omega)
      have l3001892 := L4 (0) (s 8 - q - 1) (by clear * - hs3001890; omega) (by clear * - hs3001890; omega)
      have A3001893 := loc2t (s 1 + q)
      have w3001894 := Wc (s 1) (s 1 + q) (by ring)
      have w3001895 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3001896 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hA m5 m6 hs3001795 hs3001825 hs3001861 hs3001890; omega
      clear A3001893
      have l3001897 := L4 (0) (s 1 + q) (by clear * - hs3001896; omega) (by clear * - hs3001896; omega)
      have l3001898 := L4 (0) (s 1 + q - 1) (by clear * - hs3001896; omega) (by clear * - hs3001896; omega)
      have A3001899 := loc2u (s 0 - q)
      have w3001900 := Wc (s 0 - q) (s 0) (by ring)
      have w3001901 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (have hR := rU_10_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001899 (by clear * - m8 m9 hlast hs3001890; omega) (by clear * - hs3001878; omega); clear * - j0 j1 p1 p5 g0 g1 w3001860 l3001868 w3001901 hR; omega)
    ·
      have l3001902 := L3 (0) (s 5 - q) (by clear * - hs3001861; omega) (by clear * - hs3001861; omega)
      have l3001903 := L3 (0) (s 5 - q - 1) (by clear * - hs3001861; omega) (by clear * - hs3001861; omega)
      have A3001904 := loc2t (s 2 + q)
      have w3001905 := Wc (s 2) (s 2 + q) (by ring)
      have w3001906 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001904 (by clear * - hA m2 m5 m6 m7 hs3001795 hs3001861; omega) (by clear * - m2 hs3001861; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j6 p1 p2 p6 p7 g1 g6 w3001812 l3001820 w3001859 l3001902 w3001906 hR; omega); (next => clear * - j0 j1 j4 p1 p2 p4 p0 g0 g1 g4 w3001830 l3001850 w3001905 w3001906 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3001905 hR; omega))
  ·
    have l3001907 := L0 (0) (s 2 - q) (by clear * - hs3001832; omega) (by clear * - hs3001832; omega)
    have l3001908 := L0 (0) (s 2 - q - 1) (by clear * - hs3001832; omega) (by clear * - hs3001832; omega)
    have A3001909 := loc2t (s 0 + q)
    have w3001910 := Wc (s 0) (s 0 + q) (by ring)
    have w3001911 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_4_4 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001909 (by clear * - m8 m9 hlast hs3001795; omega) (by clear * - hs3001832; omega); clear * - j0 j1 p1 g0 g1 w3001911 hR; omega)

theorem sub3001821 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3001795 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    (hs3001813 : s 7 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3001793 := Wc (s 8) (s 8 + q) (by ring)
  have w3001794 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3001807 := L1 (1) (s 8 + q) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
  have l3001808 := L1 (1) (s 8 + q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
  have w3001811 := Wc (s 7) (s 7 + q) (by ring)
  have w3001812 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l3001819 := L1 (1) (s 7 + q) (by clear * - hs3001813; omega) (by clear * - m7 hs3001795; omega)
  have l3001820 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs3001813; omega) (by clear * - hs3001813; omega)
  have A3001822 := loc2u (s 1 - q)
  have w3001823 := Wc (s 1 - q) (s 1) (by ring)
  have w3001824 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs3001825 : s 1 - q = (s 7 - 1 * K) := by clear * - hs3001813; omega
  clear A3001822
  have l3001826 := L7 (-1) (s 1 - q) (by clear * - hs3001825; omega) (by clear * - hs3001795; omega)
  have l3001827 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs3001813; omega) (by clear * - hs3001813; omega)
  exact sub3001828 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3001795 hs3001813 hs3001825

theorem sub3001914 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3001795 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    (hs3001813 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3001793 := Wc (s 8) (s 8 + q) (by ring)
  have w3001794 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3001807 := L1 (1) (s 8 + q) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
  have l3001808 := L1 (1) (s 8 + q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
  have w3001811 := Wc (s 7) (s 7 + q) (by ring)
  have w3001812 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l3001912 := L1 (1) (s 7 + q) (by clear * - hs3001813; omega) (by clear * - hs3001813; omega)
  have l3001913 := L1 (1) (s 7 + q - 1) (by clear * - hs3001813; omega) (by clear * - hs3001813; omega)
  have A3001915 := loc2u (s 2 - q)
  have w3001916 := Wc (s 2 - q) (s 2) (by ring)
  have w3001917 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs3001918 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) ∨ s 2 - q = (s 9 - 1 * K) ∨ ((s 0 + 0 * K) < s 2 - q ∧ s 2 - q < (s 1 + 0 * K)) := by have hR := rU_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001915 (by clear * - hs3001795; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3001917 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w3001917 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 p2 g2 w3001916 hR; omega); (next => clear * - j2 p2 g2 w3001916 hR; omega)
  clear A3001915
  rcases hs3001918 with hs3001918 | hs3001918 | hs3001918
  ·
    have l3001919 := L8 (-1) (s 2 - q) (by clear * - hs3001795; omega) (by clear * - hs3001918; omega)
    have l3001920 := L8 (-1) (s 2 - q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001918; omega)
    have A3001921 := loc2t (s 5 + q)
    have w3001922 := Wc (s 5) (s 5 + q) (by ring)
    have w3001923 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3001924 : s 5 + q = (s 8 + 0 * K) := by have hR := rT_12_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001921 (by clear * - hq1 hq2; omega) (by clear * - m5 m6 m7 hs3001795; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w3001923 hR; omega); (next => clear * - j5 g5 w3001923 hR; omega); (next => clear * - j3 j4 j7 p3 p4 p5 p7 p8 g3 g4 g7 w3001793 w3001794 l3001807 l3001808 w3001916 l3001919 w3001923 hR; omega); (next => clear * - j3 j4 j7 p3 p4 p5 p7 p8 g3 g4 g7 w3001793 w3001794 l3001807 l3001808 w3001916 l3001919 w3001923 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w3001922 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001916 l3001919 w3001923 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001916 l3001919 w3001923 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p3 p4 p5 p0 g0 g1 g3 g4 w3001793 l3001807 w3001916 l3001919 w3001923 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p3 p4 p5 p0 g0 g1 g3 g4 w3001793 l3001807 w3001916 l3001919 w3001923 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001793 l3001807 w3001916 l3001919 w3001923 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001793 l3001807 w3001916 l3001919 w3001923 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3001794 l3001808 w3001922 hR; omega)
    clear A3001921
    have l3001925 := L8 (0) (s 5 + q) (by clear * - hs3001924; omega) (by clear * - hs3001918 hs3001924; omega)
    have l3001926 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs3001924; omega) (by clear * - hs3001924; omega)
    have A3001927 := loc2t (s 2 + q)
    have w3001928 := Wc (s 2) (s 2 + q) (by ring)
    have w3001929 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3001930 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001927 (by clear * - hA m5 m6 m7 hs3001795 hs3001924; omega) (by clear * - m2 m3 m4 hs3001924; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j6 j7 p2 p6 p7 p8 g6 g7 w3001794 l3001808 w3001929 hR; omega); (next => clear * - j2 j6 p6 g2 g6 w3001928 w3001929 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001923 l3001926 w3001928 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001923 l3001926 w3001928 hR; omega)
    clear A3001927
    have l3001931 := L6 (0) (s 2 + q) (by clear * - hs3001930; omega) (by clear * - hs3001930; omega)
    have l3001932 := L6 (0) (s 2 + q - 1) (by clear * - hs3001930; omega) (by clear * - hs3001930; omega)
    have A3001933 := loc2u (s 5 - q)
    have w3001934 := Wc (s 5 - q) (s 5) (by ring)
    have w3001935 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (have hR := rU_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001933 (by clear * - m2 m3 m4 hs3001795; omega) (by clear * - m5 hs3001930; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001916 l3001919 w3001935 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001916 l3001919 w3001935 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p3 p4 p5 p0 g0 g1 g3 g4 w3001793 l3001807 w3001916 l3001919 w3001935 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p3 p4 p5 p0 g0 g1 g3 g4 w3001793 l3001807 w3001916 l3001919 w3001935 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001793 l3001807 w3001916 l3001919 w3001935 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001793 l3001807 w3001916 l3001919 w3001935 hR; omega); (next => clear * - j2 j6 p2 p6 g2 g6 w3001928 l3001931 w3001934 hR; omega))
  ·
    have l3001936 := L9 (-1) (s 2 - q) (by clear * - hs3001918; omega) (by clear * - m9 hlast hs3001918; omega)
    have l3001937 := L8 (-1) (s 2 - q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001918; omega)
    have A3001938 := loc2t (s 9 + q)
    have w3001939 := Wc (s 9) (s 9 + q) (by ring)
    have w3001940 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs3001941 : s 9 + q = (s 2 + 1 * K) := by clear * - hs3001918; omega
    clear A3001938
    have l3001942 := L2 (1) (s 9 + q) (by clear * - hs3001918; omega) (by clear * - m2 hs3001918; omega)
    have l3001943 := L1 (1) (s 9 + q - 1) (by clear * - m7 m8 hs3001813; omega) (by clear * - hs3001918; omega)
    have A3001944 := loc2u (s 5 - q)
    have w3001945 := Wc (s 5 - q) (s 5) (by ring)
    have w3001946 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs3001947 : ((s 0 + 0 * K) < s 5 - q ∧ s 5 - q < (s 1 + 0 * K)) ∨ s 5 - q = (s 2 + 0 * K) ∨ ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by have hR := rU_20_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001944 (by clear * - m2 m3 m4 hs3001918; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001916 l3001936 w3001946 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001916 l3001936 w3001946 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p1 g1 g5 w3001945 w3001946 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3001794 l3001808 w3001945 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001946 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001946 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 p5 g5 w3001945 hR; omega); (next => clear * - j5 p5 g5 w3001945 hR; omega)
    clear A3001944
    rcases hs3001947 with hs3001947 | hs3001947 | hs3001947
    ·
      have l3001948 := L0 (0) (s 5 - q) (by clear * - hs3001947; omega) (by clear * - hs3001947; omega)
      have l3001949 := L0 (0) (s 5 - q - 1) (by clear * - hs3001947; omega) (by clear * - hs3001947; omega)
      have A3001950 := loc2t (s 2 + q)
      have w3001951 := Wc (s 2) (s 2 + q) (by ring)
      have w3001952 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001950 (by clear * - hs3001795 hs3001947; omega) (by clear * - hq1 hs3001918; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w3001946 l3001949 w3001951 w3001952 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 p7 g1 g3 g4 w3001812 l3001913 w3001946 l3001949 w3001951 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 p7 g1 g3 g4 w3001812 l3001913 w3001946 l3001949 w3001951 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 p8 g1 g3 g4 w3001794 l3001808 w3001946 l3001949 w3001951 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 p8 g1 g3 g4 w3001794 l3001808 w3001946 l3001949 w3001951 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001793 l3001807 w3001946 l3001949 w3001951 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001793 l3001807 w3001946 l3001949 w3001951 hR; omega))
    ·
      have l3001953 := L2 (0) (s 5 - q) (by clear * - hs3001947; omega) (by clear * - m2 hs3001947; omega)
      have l3001954 := L1 (0) (s 5 - q - 1) (by clear * - hs3001795 hs3001947; omega) (by clear * - hs3001947; omega)
      have A3001955 := loc2t (s 2 + q)
      have w3001956 := Wc (s 2) (s 2 + q) (by ring)
      have w3001957 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3001958 : s 2 + q = (s 5 + 0 * K) := by clear * - hs3001947; omega
      clear A3001955
      have l3001959 := L5 (0) (s 2 + q) (by clear * - hs3001947; omega) (by clear * - m5 hs3001947; omega)
      have l3001960 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs3001947; omega) (by clear * - hs3001947; omega)
      have A3001961 := loc2t (s 5 + q)
      have w3001962 := Wc (s 5) (s 5 + q) (by ring)
      have w3001963 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3001964 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001961 (by clear * - hA m0 m9 hlast hs3001813 hs3001918 hs3001947; omega) (by clear * - m5 m6 m7 hs3001795; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p0 g0 g1 w3001946 l3001954 w3001963 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3001946 l3001954 w3001963 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001945 l3001953 w3001962 w3001963 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3001794 l3001808 w3001962 hR; omega)
      clear A3001961
      have l3001965 := L0 (1) (s 5 + q) (by clear * - hs3001964; omega) (by clear * - hs3001964; omega)
      have l3001966 := L0 (1) (s 5 + q - 1) (by clear * - hs3001964; omega) (by clear * - hs3001964; omega)
      have A3001967 := loc2u (s 8 - q)
      have w3001968 := Wc (s 8 - q) (s 8) (by ring)
      have w3001969 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
      have hs3001970 : ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)) := by have hR := rU_26_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001967 (by clear * - m5 m6 m7 hs3001947; omega) (by clear * - m8 m9 hlast hs3001964; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001793 l3001807 w3001963 l3001966 w3001968 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w3001794 l3001808 w3001963 l3001966 w3001969 hR; omega); (next => clear * - j1 j4 j7 p1 p4 p5 p8 g1 g4 g7 w3001812 l3001913 w3001963 l3001966 w3001969 hR; omega); (next => clear * - j1 j4 j7 p1 p4 p5 p8 g1 g4 g7 w3001812 l3001913 w3001963 l3001966 w3001969 hR; omega); (next => clear * - hR; omega)
      clear A3001967
      have l3001971 := L4 (0) (s 8 - q) (by clear * - hs3001970; omega) (by clear * - hs3001970; omega)
      have l3001972 := L4 (0) (s 8 - q - 1) (by clear * - hs3001970; omega) (by clear * - hs3001970; omega)
      have A3001973 := loc2t (s 1 + q)
      have w3001974 := Wc (s 1) (s 1 + q) (by ring)
      have w3001975 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3001976 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hA hs3001795 hs3001947 hs3001964 hs3001970; omega
      clear A3001973
      have l3001977 := L4 (0) (s 1 + q) (by clear * - hs3001976; omega) (by clear * - hs3001976; omega)
      have l3001978 := L4 (0) (s 1 + q - 1) (by clear * - hs3001976; omega) (by clear * - hs3001976; omega)
      have A3001979 := loc2u (s 0 - q)
      have w3001980 := Wc (s 0 - q) (s 0) (by ring)
      have w3001981 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (have hR := rU_10_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001979 (by clear * - m8 m9 hlast hs3001970; omega) (by clear * - hs3001964; omega); clear * - j0 j1 p1 p5 g0 g1 w3001946 l3001954 w3001981 hR; omega)
    ·
      have l3001982 := L3 (0) (s 5 - q) (by clear * - hs3001947; omega) (by clear * - hs3001947; omega)
      have l3001983 := L3 (0) (s 5 - q - 1) (by clear * - hs3001947; omega) (by clear * - hs3001947; omega)
      have A3001984 := loc2t (s 2 + q)
      have w3001985 := Wc (s 2) (s 2 + q) (by ring)
      have w3001986 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001984 (by clear * - hA m2 m5 m6 m7 hs3001795 hs3001947; omega) (by clear * - m2 hs3001947; omega); rcases hR with hR | hR | hR; (next => clear * - j6 j7 p2 p6 p7 p8 g6 g7 w3001794 l3001808 w3001945 l3001982 w3001986 hR; omega); (next => clear * - j0 j1 j4 p1 p2 p4 p0 g0 g1 g4 w3001916 l3001936 w3001985 w3001986 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3001985 hR; omega))
  ·
    have l3001987 := L0 (0) (s 2 - q) (by clear * - hs3001918; omega) (by clear * - hs3001918; omega)
    have l3001988 := L0 (0) (s 2 - q - 1) (by clear * - hs3001918; omega) (by clear * - hs3001918; omega)
    have A3001989 := loc2t (s 0 + q)
    have w3001990 := Wc (s 0) (s 0 + q) (by ring)
    have w3001991 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_4_4 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001989 (by clear * - m7 m8 m9 hlast hs3001813; omega) (by clear * - hs3001918; omega); clear * - j0 j1 p1 g0 g1 w3001991 hR; omega)

theorem sub3001809 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3001795 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3001793 := Wc (s 8) (s 8 + q) (by ring)
  have w3001794 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l3001807 := L1 (1) (s 8 + q) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
  have l3001808 := L1 (1) (s 8 + q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
  have A3001810 := loc2t (s 7 + q)
  have w3001811 := Wc (s 7) (s 7 + q) (by ring)
  have w3001812 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3001813 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) ∨ s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001810 (by clear * - hq1 hq2; omega) (by clear * - m7 hs3001795; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w3001811 hR; omega); (next => clear * - j8 p8 g8 w3001811 hR; omega); (next => clear * - j0 j1 p1 p8 p0 g0 g1 w3001794 l3001808 w3001811 hR; omega); (next => clear * - j0 j1 p1 p8 p0 g0 g1 w3001794 l3001808 w3001811 hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w3001793 l3001807 w3001811 hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w3001793 l3001807 w3001811 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A3001810
  rcases hs3001813 with hs3001813 | hs3001813 | hs3001813
  ·
    have l3001814 := L7 (0) (s 7 + q) (by clear * - hs3001813; omega) (by clear * - hs3001813; omega)
    have l3001815 := L7 (0) (s 7 + q - 1) (by clear * - hs3001813; omega) (by clear * - hs3001813; omega)
    have A3001816 := loc2t (s 2 + q)
    have w3001817 := Wc (s 2) (s 2 + q) (by ring)
    have w3001818 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001816 (by clear * - hA hs3001795 hs3001813; omega) (by clear * - m2 m3 m4 m5 m6 hs3001813; omega); clear * - j2 j8 p2 p8 g2 g8 w3001793 l3001807 w3001817 hR; omega)
  ·
    have l3001819 := L1 (1) (s 7 + q) (by clear * - hs3001813; omega) (by clear * - m7 hs3001795; omega)
    have l3001820 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs3001813; omega) (by clear * - hs3001813; omega)
    exact sub3001821 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3001795 hs3001813
  ·
    have l3001912 := L1 (1) (s 7 + q) (by clear * - hs3001813; omega) (by clear * - hs3001813; omega)
    have l3001913 := L1 (1) (s 7 + q - 1) (by clear * - hs3001813; omega) (by clear * - hs3001813; omega)
    exact sub3001914 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3001795 hs3001813

theorem sub3001791 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3001792 := loc2t (s 8 + q)
  have w3001793 := Wc (s 8) (s 8 + q) (by ring)
  have w3001794 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs3001795 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) ∨ s 8 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) ∨ ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) ∨ s 8 + q = (s 5 + 1 * K) ∨ ((s 6 + 1 * K) < s 8 + q ∧ s 8 + q < (s 7 + 1 * K)) := by have hR := rT_18_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001792 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w3001794 hR; omega); (next => clear * - j8 g8 w3001794 hR; omega); (next => clear * - j9 p9 g9 w3001793 hR; omega); (next => clear * - j0 j8 p0 g0 g8 w3001793 w3001794 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 g1 g8 w3001793 w3001794 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p3 g3 g8 w3001793 w3001794 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j8 p4 g4 g8 w3001793 w3001794 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3001794 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3001794 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w3001793 hR; omega); (next => clear * - j8 p8 g8 w3001793 hR; omega)
  clear A3001792
  rcases hs3001795 with hs3001795 | hs3001795 | hs3001795 | hs3001795 | hs3001795 | hs3001795 | hs3001795 | hs3001795
  ·
    have l3001796 := L0 (1) (s 8 + q) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
    have l3001797 := L0 (1) (s 8 + q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
    have A3001798 := loc2u (s 1 - q)
    have w3001799 := Wc (s 1 - q) (s 1) (by ring)
    have w3001800 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3001801 : ((s 0 + 0 * K) < s 1 - q ∧ s 1 - q < (s 1 + 0 * K)) := by have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001798 (by clear * - hs3001795; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j8 p1 g1 g8 w3001794 l3001797 w3001799 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3001799 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w3001799 hR; omega); (next => clear * - j8 j9 p1 p9 g8 g9 w3001794 l3001797 w3001800 hR; omega); (next => clear * - hR; omega)
    clear A3001798
    have l3001802 := L0 (0) (s 1 - q) (by clear * - hs3001801; omega) (by clear * - hs3001801; omega)
    have l3001803 := L0 (0) (s 1 - q - 1) (by clear * - hs3001801; omega) (by clear * - hs3001801; omega)
    have A3001804 := loc2t (s 0 + q)
    have w3001805 := Wc (s 0) (s 0 + q) (by ring)
    have w3001806 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_2_2 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3001804 (by clear * - hs3001801; omega) (by clear * - hs3001801; omega); clear * - j8 j9 p9 p0 g8 g9 w3001794 l3001797 w3001806 hR; omega)
  ·
    have l3001807 := L1 (1) (s 8 + q) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
    have l3001808 := L1 (1) (s 8 + q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
    exact sub3001809 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3001795
  ·
    have l3001992 := L2 (1) (s 8 + q) (by clear * - hs3001795; omega) (by clear * - m2 hs3001795; omega)
    have l3001993 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs3001795; omega) (by clear * - hs3001795; omega)
    have A3001994 := loc2u (s 2 - q)
    have w3001995 := Wc (s 2 - q) (s 2) (by ring)
    have w3001996 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs3001997 : s 2 - q = (s 8 - 1 * K) := by clear * - hs3001795; omega
    clear A3001994
    have l3001998 := L8 (-1) (s 2 - q) (by clear * - hs3001795; omega) (by clear * - m8 hs3001795; omega)
    have l3001999 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hs3001997; omega) (by clear * - hs3001795; omega)
    have A3002000 := loc2t (s 5 + q)
    have w3002001 := Wc (s 5) (s 5 + q) (by ring)
    have w3002002 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3002003 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 8 + 0 * K) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_12_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002000 (by clear * - hq1 hq2; omega) (by clear * - m5 m6 m7 hs3001997; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w3002002 hR; omega); (next => clear * - j5 g5 w3002002 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j7 p7 g5 g7 w3002001 w3002002 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w3002001 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001793 l3001992 w3002002 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001793 l3001992 w3002002 hR; omega); (next => clear * - j3 j4 j9 p3 p4 p5 p9 g3 g4 g9 w3001793 l3001992 w3002002 hR; omega); (next => clear * - j0 j5 p0 g0 g5 w3002001 w3002002 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p1 g1 g5 w3002001 w3002002 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3001794 l3001993 w3002001 hR; omega)
    clear A3002000
    rcases hs3002003 with hs3002003 | hs3002003 | hs3002003
    ·
      have l3002004 := L6 (0) (s 5 + q) (by clear * - hs3002003; omega) (by clear * - hs3002003; omega)
      have l3002005 := L6 (0) (s 5 + q - 1) (by clear * - hs3002003; omega) (by clear * - hs3002003; omega)
      have A3002006 := loc2t (s 0 + q)
      have w3002007 := Wc (s 0) (s 0 + q) (by ring)
      have w3002008 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs3002009 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002006 (by clear * - m8 m9 hlast hs3001795; omega) (by clear * - m0 m1 m2 m3 m4 hs3002003; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j4 j7 k1 p1 p3 p4 p5 p7 p8 g3 g4 g7 w3001794 l3001993 w3002002 l3002005 w3002007 w3002008 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3001793 l3001992 w3002008 hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3001793 l3001992 w3002008 hR; omega); (next => clear * - j3 j4 j9 p3 p4 p9 p0 g3 g4 g9 w3001793 l3001992 w3002008 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3002007 w3002008 hR; omega); (next => clear * - j3 j4 j9 p3 p4 p5 p9 p0 g3 g4 g9 w3001793 l3001992 w3002001 w3002002 l3002004 l3002005 w3002008 hR; omega); (next => clear * - j3 j4 j9 p3 p4 p5 p9 p0 g3 g4 g9 w3001793 l3001992 w3002001 w3002002 l3002004 l3002005 w3002008 hR; omega); (next => clear * - j3 j4 j9 p3 p4 p5 p9 p0 g3 g4 g9 w3001793 l3001992 w3002002 l3002005 w3002008 hR; omega)
      clear A3002006
      have l3002010 := L3 (0) (s 0 + q) (by clear * - hs3002009; omega) (by clear * - m3 hs3002009; omega)
      have l3002011 := L2 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs3001997; omega) (by clear * - hs3002009; omega)
      have A3002012 := loc2t (s 2 + q)
      have w3002013 := Wc (s 2) (s 2 + q) (by ring)
      have w3002014 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002012 (by clear * - hA m2 m3 m4 m7 hs3001795 hs3002003; omega) (by clear * - m2 m3 m4 hs3002003; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 j7 p2 p3 p4 p5 p7 p8 g3 g4 g7 w3001794 l3001993 w3002002 l3002005 w3002013 w3002014 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3002002 l3002005 w3002013 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3002002 l3002005 w3002013 hR; omega))
    ·
      have l3002015 := L8 (0) (s 5 + q) (by clear * - hs3002003; omega) (by clear * - m8 hs3002003; omega)
      have l3002016 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs3002003; omega) (by clear * - hs3002003; omega)
      have A3002017 := loc2t (s 2 + q)
      have w3002018 := Wc (s 2) (s 2 + q) (by ring)
      have w3002019 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3002020 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002017 (by clear * - hA m5 m6 m7 hs3001795 hs3002003; omega) (by clear * - hq1 hs3001795; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j6 j7 p2 p6 p7 p8 g6 g7 w3001794 l3001993 w3002019 hR; omega); (next => clear * - j2 j6 p6 g2 g6 w3002018 w3002019 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3002002 l3002016 w3002018 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3002002 l3002016 w3002018 hR; omega)
      clear A3002017
      have l3002021 := L6 (0) (s 2 + q) (by clear * - hs3002020; omega) (by clear * - hs3002020; omega)
      have l3002022 := L6 (0) (s 2 + q - 1) (by clear * - hs3002020; omega) (by clear * - hs3002020; omega)
      have A3002023 := loc2u (s 5 - q)
      have w3002024 := Wc (s 5 - q) (s 5) (by ring)
      have w3002025 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      exfalso; (have hR := rU_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002023 (by clear * - m2 m3 m4 hs3001795; omega) (by clear * - m5 hs3002020; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001793 l3001992 w3002025 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001793 l3001992 w3002025 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w3002018 w3002019 l3002021 l3002022 w3002025 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w3002018 w3002019 l3002021 l3002022 w3002025 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w3002018 w3002019 l3002021 l3002022 w3002025 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w3002018 w3002019 l3002021 l3002022 w3002025 hR; omega); (next => clear * - j2 j6 p2 p6 g2 g6 w3002018 l3002021 w3002024 hR; omega))
    ·
      have l3002026 := L0 (1) (s 5 + q) (by clear * - hs3002003; omega) (by clear * - hs3002003; omega)
      have l3002027 := L0 (1) (s 5 + q - 1) (by clear * - hs3002003; omega) (by clear * - hs3002003; omega)
      have A3002028 := loc2t (s 0 + q)
      have w3002029 := Wc (s 0) (s 0 + q) (by ring)
      have w3002030 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs3002031 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_6_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002028 (by clear * - m8 m9 hlast hs3001795; omega) (by clear * - hq1 hs3002003; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3002002 l3002027 w3002029 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3001793 l3001992 w3002030 hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3001793 l3001992 w3002030 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3002001 l3002026 w3002030 hR; omega)
      clear A3002028
      have l3002032 := L3 (0) (s 0 + q) (by clear * - hs3002031; omega) (by clear * - m3 hs3002031; omega)
      have l3002033 := L2 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs3001795; omega) (by clear * - hs3002031; omega)
      have A3002034 := loc2t (s 2 + q)
      have w3002035 := Wc (s 2) (s 2 + q) (by ring)
      have w3002036 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3002037 : s 2 + q = (s 5 + 0 * K) := by have hR := rT_8_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002034 (by clear * - m5 m6 m7 hs3001795 hs3002003 hs3002031; omega) (by clear * - hq1 hs3001795; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j4 p1 p2 p4 p5 g1 g4 w3002002 l3002027 w3002036 hR; omega); (next => clear * - j1 j4 p1 p2 p4 p5 g1 g4 w3002002 l3002027 w3002036 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w3002035 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w3002002 l3002027 w3002035 w3002036 hR; omega); (next => clear * - j1 j5 p1 p2 g1 g5 w3002002 l3002027 w3002036 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w3002002 l3002027 w3002035 w3002036 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 p8 g1 g3 g4 w3001794 l3001993 w3002002 l3002027 w3002035 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 p8 g1 g3 g4 w3001794 l3001993 w3002002 l3002027 w3002035 hR; omega)
      clear A3002034
      have l3002038 := L5 (0) (s 2 + q) (by clear * - hs3002037; omega) (by clear * - m5 hs3002037; omega)
      have l3002039 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs3002037; omega) (by clear * - hs3002037; omega)
      have A3002040 := loc2t (s 9 + q)
      have w3002041 := Wc (s 9) (s 9 + q) (by ring)
      have w3002042 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      have hs3002043 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by clear * - m8 m9 hlast hs3001795 hs3002031; omega
      clear A3002040
      have l3002044 := L2 (1) (s 9 + q) (by clear * - hs3002043; omega) (by clear * - hs3002043; omega)
      have l3002045 := L2 (1) (s 9 + q - 1) (by clear * - hs3002043; omega) (by clear * - hs3002043; omega)
      have A3002046 := loc2u (s 0 - q)
      have w3002047 := Wc (s 0 - q) (s 0) (by ring)
      have w3002048 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (have hR := rU_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002046 (by clear * - hq1 hs3002031; omega) (by clear * - hs3002003; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3001793 l3001992 w3002048 hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w3001793 l3001992 w3002048 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w3002036 l3002039 w3002048 hR; omega))
  ·
    have l3002049 := L2 (1) (s 8 + q) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
    have l3002050 := L2 (1) (s 8 + q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
    have A3002051 := loc2t (s 5 + q)
    have w3002052 := Wc (s 5) (s 5 + q) (by ring)
    have w3002053 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_12_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002051 (by clear * - hq1 hq2; omega) (by clear * - m5 m6 m7 hs3001795; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 g5 w3002053 hR; omega); (next => clear * - j5 g5 w3002053 hR; omega); (next => clear * - j3 j4 j7 p3 p4 p5 p7 p8 g3 g4 g7 w3001794 l3002050 w3002053 hR; omega); (next => clear * - j3 j4 j7 p3 p4 p5 p7 p8 g3 g4 g7 w3001794 l3002050 w3002053 hR; omega); (next => clear * - j3 j4 p3 p4 p5 p8 g3 g4 w3001794 l3002050 w3002053 hR; omega); (next => clear * - j3 j4 p3 p4 p5 p8 g3 g4 w3001794 l3002050 w3002053 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001793 l3002049 w3002053 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3001793 l3002049 w3002053 hR; omega); (next => clear * - j3 j4 j6 j7 p3 p4 p5 p6 p7 p8 g3 g4 g6 g7 w3001794 l3002050 w3002052 w3002053 hR; omega); (next => clear * - j0 j5 p0 g0 g5 w3002052 w3002053 hR; omega); (next => clear * - j3 j4 j6 j7 p3 p4 p5 p6 p7 p8 g3 g4 g6 g7 w3001794 l3002050 w3002052 w3002053 hR; omega); (next => clear * - j1 j5 p1 g1 g5 w3002052 w3002053 hR; omega); (next => clear * - j2 j6 j7 p2 p6 p7 p8 g2 g6 g7 w3001794 l3002050 w3002052 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3001794 l3002050 w3002052 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3002053 hR; omega))
  ·
    have l3002054 := L3 (1) (s 8 + q) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
    have l3002055 := L3 (1) (s 8 + q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
    have A3002056 := loc2u (s 5 - q)
    have w3002057 := Wc (s 5 - q) (s 5) (by ring)
    have w3002058 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs3002059 : s 5 - q = (s 2 + 0 * K) := by have hR := rU_18_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002056 (by clear * - m4 hs3001795; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w3001794 l3002055 w3002057 w3002058 hR; omega); (next => clear * - j4 j8 p4 p5 g4 g8 w3001794 l3002055 w3002058 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w3001794 l3002055 w3002057 w3002058 hR; omega); (next => clear * - j0 j5 p0 g0 g5 w3002057 w3002058 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w3001794 l3002055 w3002057 w3002058 hR; omega); (next => clear * - j1 j5 p1 g1 g5 w3002057 w3002058 hR; omega); (next => clear * - j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w3001794 l3002055 w3002057 w3002058 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3002058 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3002058 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3001794 l3002055 w3002057 hR; omega); (next => clear * - j5 p5 g5 w3002057 hR; omega); (next => clear * - j5 p5 g5 w3002057 hR; omega)
    clear A3002056
    have l3002060 := L2 (0) (s 5 - q) (by clear * - hs3002059; omega) (by clear * - m2 hs3002059; omega)
    have l3002061 := L1 (0) (s 5 - q - 1) (by clear * - m1 hs3002059; omega) (by clear * - hs3002059; omega)
    have A3002062 := loc2t (s 0 + q)
    have w3002063 := Wc (s 0) (s 0 + q) (by ring)
    have w3002064 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002062 (by clear * - m8 m9 hlast hs3001795; omega) (by clear * - m0 m1 hs3002059; omega); rcases hR with hR | hR | hR; (next => clear * - j8 j9 p9 p0 g8 g9 w3001794 l3002055 w3002064 hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3001794 l3002055 w3002064 hR; omega); (next => clear * - j0 j1 p1 p5 g0 g1 w3002058 l3002061 w3002064 hR; omega))
  ·
    have l3002065 := L4 (1) (s 8 + q) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
    have l3002066 := L4 (1) (s 8 + q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
    have A3002067 := loc2t (s 0 + q)
    have w3002068 := Wc (s 0) (s 0 + q) (by ring)
    have w3002069 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3002070 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002067 (by clear * - m8 m9 hlast hs3001795; omega) (by clear * - hq1 m0 m1 m2 m3 hs3001795; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 j9 p9 p0 g8 g9 w3001794 l3002066 w3002069 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w3002068 w3002069 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k7 p7 p8 p9 p0 g8 g9 w3002068 w3002069 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3002069 hR; omega)
    clear A3002067
    rcases hs3002070 with hs3002070 | hs3002070 | hs3002070
    ·
      have l3002071 := L5 (0) (s 0 + q) (by clear * - hs3002070; omega) (by clear * - hs3002070; omega)
      have l3002072 := L5 (0) (s 0 + q - 1) (by clear * - hs3002070; omega) (by clear * - hs3002070; omega)
      have A3002073 := loc2t (s 2 + q)
      have w3002074 := Wc (s 2) (s 2 + q) (by ring)
      have w3002075 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002073 (by clear * - m0 m1 hs3002070; omega) (by clear * - hq1 m2 m3 hs3001795; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 g0 g1 w3002069 l3002072 w3002075 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w3002069 l3002072 w3002075 hR; omega); (next => clear * - j0 j3 j4 j7 j8 k7 p3 p4 p7 p8 g3 g4 g8 w3001793 l3002065 w3002068 w3002069 l3002071 l3002072 w3002074 hR; omega); (next => clear * - j3 j4 p3 p4 p8 g3 g4 w3001794 l3002066 w3002074 hR; omega); (next => clear * - j3 j4 p3 p4 p8 g3 g4 w3001794 l3002066 w3002074 hR; omega))
    ·
      have l3002076 := L6 (0) (s 0 + q) (by clear * - hs3002070; omega) (by clear * - m6 hs3002070; omega)
      have l3002077 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3002070; omega) (by clear * - hs3002070; omega)
      have A3002078 := loc2t (s 2 + q)
      have w3002079 := Wc (s 2) (s 2 + q) (by ring)
      have w3002080 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3002081 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002078 (by clear * - m0 m1 hs3002070; omega) (by clear * - hq1 m2 m3 hs3001795; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p8 g3 g4 w3001794 l3002066 w3002079 hR; omega); (next => clear * - j3 j4 p3 p4 p8 g3 g4 w3001794 l3002066 w3002079 hR; omega)
      clear A3002078
      have l3002082 := L6 (0) (s 2 + q) (by clear * - hs3002081; omega) (by clear * - hs3002081; omega)
      have l3002083 := L6 (0) (s 2 + q - 1) (by clear * - hs3002081; omega) (by clear * - hs3002081; omega)
      have A3002084 := loc2t (s 1 + q)
      have w3002085 := Wc (s 1) (s 1 + q) (by ring)
      have w3002086 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3002087 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 hs3002070 hs3002081; omega
      clear A3002084
      have l3002088 := L6 (0) (s 1 + q) (by clear * - hs3002087; omega) (by clear * - hs3002087; omega)
      have l3002089 := L6 (0) (s 1 + q - 1) (by clear * - hs3002087; omega) (by clear * - hs3002087; omega)
      have A3002090 := loc2t (s 3 + q)
      have w3002091 := Wc (s 3) (s 3 + q) (by ring)
      have w3002092 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3002093 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002090 (by clear * - m2 hs3002081; omega) (by clear * - hq1 m3 hs3001795; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w3001793 l3002065 w3002091 hR; omega); (next => clear * - j3 j4 p4 p8 g3 g4 w3001794 l3002066 w3002092 hR; omega)
      clear A3002090
      have l3002094 := L6 (0) (s 3 + q) (by clear * - hs3002093; omega) (by clear * - hs3002093; omega)
      have l3002095 := L6 (0) (s 3 + q - 1) (by clear * - hs3002093; omega) (by clear * - hs3002093; omega)
      have A3002096 := loc2t (s 4 + q)
      have w3002097 := Wc (s 4) (s 4 + q) (by ring)
      have w3002098 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3002099 : s 4 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002096 (by clear * - m2 m3 hs3002081; omega) (by clear * - hq1 hs3001795; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w3002079 l3002082 w3002097 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j8 p8 g4 g8 w3001793 l3002065 w3002098 hR; omega)
      clear A3002096
      have l3002100 := L7 (0) (s 4 + q) (by clear * - hs3002099; omega) (by clear * - hq1 hs3001795; omega)
      have l3002101 := L6 (0) (s 4 + q - 1) (by clear * - m2 m3 hs3002081; omega) (by clear * - hs3002099; omega)
      have A3002102 := loc2t (s 5 + q)
      have w3002103 := Wc (s 5) (s 5 + q) (by ring)
      have w3002104 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3002105 : s 5 + q = (s 9 + 0 * K) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002102 (by clear * - hs3001795 hs3002099; omega) (by clear * - hq1 m5 hs3002070; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p8 g0 g1 g3 g4 w3001794 l3002066 w3002069 l3002077 w3002079 w3002080 l3002082 l3002083 w3002103 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 g0 g1 g3 g4 w3001793 l3002065 w3002069 l3002077 w3002079 w3002080 l3002082 l3002083 w3002103 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 g0 g1 g3 g4 w3001793 l3002065 w3002069 l3002077 w3002079 w3002080 l3002082 l3002083 w3002103 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j4 p1 p2 p4 p5 p0 g0 g1 g4 w3002080 l3002083 w3002091 l3002094 w3002104 hR; omega)
      clear A3002102
      have l3002106 := L9 (0) (s 5 + q) (by clear * - hs3002105; omega) (by clear * - hq1 m5 hs3002070; omega)
      have l3002107 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs3002105; omega) (by clear * - hs3002105; omega)
      have A3002108 := loc2t (s 6 + q)
      have w3002109 := Wc (s 6) (s 6 + q) (by ring)
      have w3002110 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002108 (by clear * - m5 hs3002105; omega) (by clear * - hq1 hs3002070; omega); clear * - j0 j1 p1 p2 p0 g0 g1 w3002080 l3002083 w3002109 hR; omega)
    ·
      have l3002111 := L7 (0) (s 0 + q) (by clear * - hs3002070; omega) (by clear * - hq1 m0 m1 m2 m3 hs3001795; omega)
      have l3002112 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3002070; omega) (by clear * - hs3002070; omega)
      have A3002113 := loc2t (s 1 + q)
      have w3002114 := Wc (s 1) (s 1 + q) (by ring)
      have w3002115 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3002116 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 hs3001795 hs3002070; omega
      clear A3002113
      have l3002117 := L7 (0) (s 1 + q) (by clear * - hs3002116; omega) (by clear * - hs3002116; omega)
      have l3002118 := L7 (0) (s 1 + q - 1) (by clear * - hs3002116; omega) (by clear * - hs3002116; omega)
      have A3002119 := loc2t (s 2 + q)
      have w3002120 := Wc (s 2) (s 2 + q) (by ring)
      have w3002121 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002119 (by clear * - m1 hs3002116; omega) (by clear * - hq1 m2 m3 hs3001795; omega); clear * - j3 j4 p3 p4 p8 g3 g4 w3001794 l3002066 w3002120 hR; omega)
  ·
    have l3002122 := L5 (1) (s 8 + q) (by clear * - hs3001795; omega) (by clear * - m5 hs3001795; omega)
    have l3002123 := L4 (1) (s 8 + q - 1) (by clear * - m4 hs3001795; omega) (by clear * - hs3001795; omega)
    have A3002124 := loc2t (s 5 + q)
    have w3002125 := Wc (s 5) (s 5 + q) (by ring)
    have w3002126 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3002127 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002124 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3001795; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 g5 w3002126 hR; omega); (next => clear * - j5 g5 w3002126 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w3002125 hR; omega); (next => clear * - j6 j7 p6 p7 g6 g7 w3002125 hR; omega)
    clear A3002124
    have l3002128 := L6 (0) (s 5 + q) (by clear * - hs3002127; omega) (by clear * - hs3002127; omega)
    have l3002129 := L6 (0) (s 5 + q - 1) (by clear * - hs3002127; omega) (by clear * - hs3002127; omega)
    have A3002130 := loc2t (s 2 + q)
    have w3002131 := Wc (s 2) (s 2 + q) (by ring)
    have w3002132 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3002133 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002130 (by clear * - m0 m1 m8 m9 hlast hs3001795; omega) (by clear * - m2 m3 m4 hs3002127; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3002126 l3002129 w3002131 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w3002126 l3002129 w3002131 hR; omega)
    clear A3002130
    have l3002134 := L5 (0) (s 2 + q) (by clear * - hs3002133; omega) (by clear * - hs3002133; omega)
    have l3002135 := L5 (0) (s 2 + q - 1) (by clear * - hs3002133; omega) (by clear * - hs3002133; omega)
    have A3002136 := loc2t (s 0 + q)
    have w3002137 := Wc (s 0) (s 0 + q) (by ring)
    have w3002138 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002136 (by clear * - m8 m9 hlast hs3001795; omega) (by clear * - m0 m1 hs3002133; omega); clear * - j0 j1 p1 p2 g0 g1 w3002132 l3002135 w3002138 hR; omega)
  ·
    have l3002139 := L6 (1) (s 8 + q) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
    have l3002140 := L6 (1) (s 8 + q - 1) (by clear * - hs3001795; omega) (by clear * - hs3001795; omega)
    have A3002141 := loc2t (s 0 + q)
    have w3002142 := Wc (s 0) (s 0 + q) (by ring)
    have w3002143 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3002141 (by clear * - m8 m9 hlast hs3001795; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 hs3001795; omega); rcases hR with hR | hR | hR; (next => clear * - j8 j9 p9 p0 g8 g9 w3001794 l3002140 w3002143 hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3001794 l3002140 w3002143 hR; omega); (next => clear * - j7 j9 p7 p9 p0 g7 g9 w3001793 l3002139 w3002143 hR; omega))
theorem sub617 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A618 := loc2t (s 2 + q)
  have w619 := Wc (s 2) (s 2 + q) (by ring)
  have w620 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs621 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by have hR := rT_6_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A618 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w620 hR; omega); (next => clear * - j2 g2 w620 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 p4 g2 g4 w619 w620 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w619 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j6 p6 g2 g6 w619 w620 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 g9 w620 hR; omega); (next => clear * - j2 j8 p8 g2 g8 w619 w620 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w620 hR; omega); (next => clear * - j0 j1 j9 p1 p2 p9 p0 g0 g1 g9 w620 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w620 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w620 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 p2 g2 w619 hR; omega); (next => clear * - j2 p2 g2 w619 hR; omega)
  clear A618
  rcases hs621 with hs621 | hs621 | hs621 | hs621 | hs621 | hs621
  ·
    have l622 := L3 (0) (s 2 + q) (by clear * - hs621; omega) (by clear * - hs621; omega)
    have l623 := L3 (0) (s 2 + q - 1) (by clear * - hs621; omega) (by clear * - hs621; omega)
    have A624 := loc2t (s 7 + q)
    have w625 := Wc (s 7) (s 7 + q) (by ring)
    have w626 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs627 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A624 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m7 m8 m9 hlast hs621; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w626 hR; omega); (next => clear * - j7 g7 w626 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w625 w626 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w625 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w625 w626 hR; omega); (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w625 hR; omega); (next => clear * - j1 j7 p1 g1 g7 w625 w626 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p8 p9 p0 g0 g1 g8 g9 w625 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 g9 w619 w620 l622 l623 w625 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 g9 w619 w620 l622 l623 w625 hR; omega); (next => clear * - j2 j7 g2 g7 w620 l623 w625 w626 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 g9 w620 l623 w625 hR; omega)
    clear A624
    have l628 := L8 (0) (s 7 + q) (by clear * - hs627; omega) (by clear * - hs627; omega)
    have l629 := L8 (0) (s 7 + q - 1) (by clear * - hs627; omega) (by clear * - hs627; omega)
    have A630 := loc2t (s 4 + q)
    have w631 := Wc (s 4) (s 4 + q) (by ring)
    have w632 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A630 (by clear * - hA m0 m1 m4 m5 m6 m9 hlast hs621 hs627; omega) (by clear * - m4 m5 m6 hs627; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j4 j5 j6 j7 j9 k6 p1 p2 p4 p5 p6 p7 p9 p0 g1 g4 g5 g7 g9 w620 l623 w626 l629 w631 hR; omega); (next => clear * - j0 j1 j4 j9 p1 p2 p4 p9 p0 g0 g1 g4 g9 w620 l623 w631 hR; omega); (next => clear * - j0 j1 j4 j9 p1 p2 p4 p9 p0 g0 g1 g4 g9 w620 l623 w631 hR; omega))
  ·
    have l633 := L5 (0) (s 2 + q) (by clear * - hs621; omega) (by clear * - m5 hs621; omega)
    have l634 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs621; omega) (by clear * - hs621; omega)
    have A635 := loc2u (s 5 - q)
    have w636 := Wc (s 5 - q) (s 5) (by ring)
    have w637 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs638 : s 5 - q = (s 2 + 0 * K) := by clear * - hs621; omega
    clear A635
    have l639 := L2 (0) (s 5 - q) (by clear * - hs621; omega) (by clear * - m2 hs621; omega)
    have l640 := L1 (0) (s 5 - q - 1) (by clear * - m1 hs621; omega) (by clear * - hs621; omega)
    have A641 := loc2t (s 7 + q)
    have w642 := Wc (s 7) (s 7 + q) (by ring)
    have w643 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs644 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_16_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A641 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m7 m8 m9 hlast hs621; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w643 hR; omega); (next => clear * - j7 g7 w643 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w642 w643 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w642 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w642 w643 hR; omega); (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w642 hR; omega); (next => clear * - j1 j7 p1 g1 g7 w642 w643 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p8 p9 p0 g0 g1 g8 g9 w642 hR; omega); (next => clear * - j0 j1 j6 j8 j9 k6 p1 p6 p7 p8 p9 p0 g1 g8 g9 w619 l633 w642 w643 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 p3 g3 g7 w642 w643 hR; omega); (next => clear * - j0 j1 j4 j8 j9 k4 p1 p2 p4 p8 p9 p0 g1 g8 g9 w620 l634 w642 hR; omega); (next => clear * - j4 j7 p4 g4 g7 w642 w643 hR; omega); (next => clear * - j0 j1 j5 j6 j7 j8 j9 k6 p1 p2 p5 p6 p7 p8 p9 p0 g1 g5 g7 g8 g9 w620 l634 w642 hR; omega)
    clear A641
    rcases hs644 with hs644 | hs644
    ·
      have l645 := L8 (0) (s 7 + q) (by clear * - hs644; omega) (by clear * - hs644; omega)
      have l646 := L8 (0) (s 7 + q - 1) (by clear * - hs644; omega) (by clear * - hs644; omega)
      have A647 := loc2t (s 0 + q)
      have w648 := Wc (s 0) (s 0 + q) (by ring)
      have w649 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs650 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_6_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A647 (by clear * - hA m2 m3 m4 m5 m6 m9 hlast hs621 hs644; omega) (by clear * - m0 m1 hs621; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j6 j9 p6 p7 p9 p0 g0 g6 g9 w619 l633 w643 l646 w648 hR; omega); (next => clear * - j6 j9 p6 p7 p9 p0 g6 g9 w619 l633 w643 l646 w649 hR; omega); (next => clear * - j0 j3 j6 j9 k3 p3 p6 p7 p9 p0 g6 g9 w619 l633 w643 l646 w648 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w620 l634 w649 hR; omega)
      clear A647
      have l651 := L4 (0) (s 0 + q) (by clear * - hs650; omega) (by clear * - m0 m1 hs621; omega)
      have l652 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs650; omega) (by clear * - hs650; omega)
      have A653 := loc2t (s 1 + q)
      have w654 := Wc (s 1) (s 1 + q) (by ring)
      have w655 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs656 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs621 hs650; omega
      clear A653
      have l657 := L4 (0) (s 1 + q) (by clear * - hs656; omega) (by clear * - hs656; omega)
      have l658 := L4 (0) (s 1 + q - 1) (by clear * - hs656; omega) (by clear * - hs656; omega)
      have A659 := loc2t (s 3 + q)
      have w660 := Wc (s 3) (s 3 + q) (by ring)
      have w661 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A659 (by clear * - m2 hs621; omega) (by clear * - m3 m5 m6 hs644 hs656; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 j9 p6 p7 p9 p0 g6 g9 w643 l646 w649 l652 w660 hR; omega); (next => clear * - j0 j1 j4 j9 k4 p1 p2 p4 p7 p9 p0 g1 g9 w620 l634 w643 l646 w660 hR; omega); (next => clear * - j0 j1 j4 j9 k4 p1 p2 p4 p7 p9 p0 g1 g9 w620 l634 w643 l646 w660 hR; omega); (next => clear * - j3 j7 p7 g3 g7 w660 w661 hR; omega); (next => clear * - j0 j1 j4 j9 k4 p1 p2 p4 p9 p0 g1 g9 w620 l634 w642 l645 w660 hR; omega); (next => clear * - j0 j1 j4 j9 k4 p1 p2 p4 p9 p0 g1 g9 w620 l634 w660 hR; omega); (next => clear * - j0 j1 j4 j9 k4 p1 p2 p4 p9 p0 g1 g9 w620 l634 w660 hR; omega))
    ·
      have l662 := L2 (1) (s 7 + q) (by clear * - hs644; omega) (by clear * - hs644; omega)
      have l663 := L2 (1) (s 7 + q - 1) (by clear * - hs644; omega) (by clear * - hs644; omega)
      have A664 := loc2t (s 0 + q)
      have w665 := Wc (s 0) (s 0 + q) (by ring)
      have w666 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs667 : s 0 + q = (s 4 + 0 * K) := by have hR := rT_6_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A664 (by clear * - m7 m8 m9 hlast hs644; omega) (by clear * - m0 m1 hs621; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w642 l662 w665 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w642 l662 w666 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p3 p8 p9 p0 g8 g9 w642 l662 w665 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w620 l634 w666 hR; omega)
      clear A664
      have l668 := L4 (0) (s 0 + q) (by clear * - hs667; omega) (by clear * - m0 m1 hs621; omega)
      have l669 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs667; omega) (by clear * - hs667; omega)
      have A670 := loc2t (s 1 + q)
      have w671 := Wc (s 1) (s 1 + q) (by ring)
      have w672 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs673 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs621 hs667; omega
      clear A670
      have l674 := L4 (0) (s 1 + q) (by clear * - hs673; omega) (by clear * - hs673; omega)
      have l675 := L4 (0) (s 1 + q - 1) (by clear * - hs673; omega) (by clear * - hs673; omega)
      have A676 := loc2t (s 3 + q)
      have w677 := Wc (s 3) (s 3 + q) (by ring)
      have w678 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs679 : s 3 + q = (s 9 + 0 * K) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A676 (by clear * - hs621 hs644; omega) (by clear * - hq1 m3 hs667; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j6 p3 p6 p7 g3 g6 w643 l663 w677 hR; omega); (next => clear * - j0 j1 j4 j8 j9 k4 p1 p2 p4 p7 p8 p9 p0 g1 g8 g9 w620 l634 w642 w643 l662 l663 w677 hR; omega); (next => clear * - j0 j1 j4 j8 j9 k4 p1 p2 p4 p7 p8 p9 p0 g1 g8 g9 w620 l634 w642 w643 l662 l663 w677 hR; omega); (next => clear * - j3 j7 p3 g3 g7 w643 l663 w677 hR; omega); (next => clear * - j3 j7 p3 g3 g7 w643 l663 w677 hR; omega); (next => clear * - j0 j1 j4 j9 k4 p1 p2 p4 p9 p0 g1 g9 w620 l634 w677 hR; omega); (next => clear * - j0 j1 j4 j9 k4 p1 p2 p4 p9 p0 g1 g9 w620 l634 w677 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p3 p8 p9 g8 g9 w642 l662 w678 hR; omega)
      clear A676
      have l680 := L9 (0) (s 3 + q) (by clear * - hs679; omega) (by clear * - hq1 m3 hs667; omega)
      have l681 := L8 (0) (s 3 + q - 1) (by clear * - m8 hs679; omega) (by clear * - hs679; omega)
      have A682 := loc2t (s 4 + q)
      have w683 := Wc (s 4) (s 4 + q) (by ring)
      have w684 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A682 (by clear * - m3 hs679; omega) (by clear * - hq1 hs667; omega); clear * - j0 j1 p1 p2 p0 g0 g1 w620 l634 w683 hR; omega)
  ·
    have l685 := L5 (0) (s 2 + q) (by clear * - hs621; omega) (by clear * - hs621; omega)
    have l686 := L5 (0) (s 2 + q - 1) (by clear * - hs621; omega) (by clear * - hs621; omega)
    have A687 := loc2t (s 7 + q)
    have w688 := Wc (s 7) (s 7 + q) (by ring)
    have w689 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_16_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A687 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m7 m8 m9 hlast hs621; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w689 hR; omega); (next => clear * - j7 g7 w689 hR; omega); (next => clear * - j0 j1 j6 j9 p1 p2 p6 p7 p9 p0 g0 g1 g6 g9 w620 l686 w689 hR; omega); (next => clear * - j0 j1 j6 j8 k8 p1 p2 p6 p7 p8 p0 g1 g6 w620 l686 w688 w689 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 p7 p0 g0 g1 g6 w620 l686 w689 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 p7 p0 g0 g1 g6 w620 l686 w689 hR; omega); (next => clear * - j1 j6 p1 p2 p6 p7 g1 g6 w620 l686 w689 hR; omega); (next => clear * - j1 j6 p1 p2 p6 p7 g1 g6 w620 l686 w689 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p8 p9 p0 g0 g1 g8 g9 w688 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 g9 w619 w620 l685 l686 w688 hR; omega); (next => clear * - j2 j6 p6 p7 g2 g6 w620 l686 w689 hR; omega); (next => clear * - j2 j6 p6 p7 g2 g6 w620 l686 w689 hR; omega); (next => clear * - j0 j1 j6 j8 j9 p1 p2 p6 p7 p8 p9 p0 g0 g1 g6 g8 g9 w620 l686 w688 w689 hR; omega); (next => clear * - j4 j7 p4 g4 g7 w688 w689 hR; omega); (next => clear * - j0 j1 j3 j4 j6 j7 j8 j9 k6 p1 p2 p3 p4 p6 p7 p8 p9 p0 g1 g3 g4 g7 g8 g9 w619 w620 l685 l686 w688 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 g9 w620 l686 w688 hR; omega); (next => clear * - j0 j1 j8 j9 p1 p2 p8 p9 p0 g0 g1 g8 g9 w620 l686 w688 hR; omega))
  ·
    have l690 := L6 (0) (s 2 + q) (by clear * - hs621; omega) (by clear * - hs621; omega)
    have l691 := L6 (0) (s 2 + q - 1) (by clear * - hs621; omega) (by clear * - hs621; omega)
    have A692 := loc2t (s 5 + q)
    have w693 := Wc (s 5) (s 5 + q) (by ring)
    have w694 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_14_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A692 (by clear * - m2 m3 m4 hs621; omega) (by clear * - hq1 m5 hs621; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w619 l690 w694 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w619 l690 w694 hR; omega); (next => clear * - j3 j4 j6 p3 p4 p5 p6 g3 g4 g6 w619 l690 w693 w694 hR; omega); (next => clear * - j3 j4 j7 p3 p4 p5 p7 g3 g4 g7 w619 l690 w694 hR; omega); (next => clear * - j3 j4 j6 p3 p4 p5 p6 g3 g4 g6 w619 l690 w693 w694 hR; omega); (next => clear * - j0 j1 j3 j4 j7 j8 j9 k8 p1 p2 p3 p4 p5 p7 p8 p9 p0 g1 g3 g4 g7 g9 w619 w620 l690 l691 w694 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w619 w620 l690 l691 w694 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w619 w620 l690 l691 w694 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w619 w620 l690 l691 w694 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w619 w620 l690 l691 w694 hR; omega); (next => clear * - j2 j6 p2 p6 g2 g6 w619 l690 w693 hR; omega))
  ·
    have l695 := L7 (0) (s 2 + q) (by clear * - hs621; omega) (by clear * - m7 hs621; omega)
    have l696 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs621; omega) (by clear * - hs621; omega)
    have A697 := loc2t (s 4 + q)
    have w698 := Wc (s 4) (s 4 + q) (by ring)
    have w699 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs700 : s 4 + q = (s 0 + 1 * K) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A697 (by clear * - m2 m3 hs621; omega) (by clear * - hq1 m4 m5 m6 hs621; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w619 l695 w698 hR; omega); (next => clear * - j0 j1 j5 j6 j9 k6 p1 p2 p5 p6 p9 p0 g1 g5 g9 w620 l696 w698 hR; omega); (next => clear * - j0 j1 j5 j6 j9 k6 p1 p2 p5 p6 p9 p0 g1 g5 g9 w620 l696 w698 hR; omega); (next => clear * - j0 j1 j5 j6 k6 p1 p2 p5 p6 p0 g1 g5 w620 l696 w698 hR; omega); (next => clear * - j0 j1 j5 j6 k6 p1 p2 p5 p6 p0 g1 g5 w620 l696 w698 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j8 j9 k3 p3 p4 p8 p9 p0 g8 g9 w619 l695 w699 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p3 p4 p8 p9 p0 g8 g9 w619 l695 w699 hR; omega); (next => clear * - j0 j1 j3 j8 j9 k3 p1 p3 p4 p8 p9 p0 g1 g8 g9 w619 l695 w699 hR; omega)
    clear A697
    have l701 := L0 (1) (s 4 + q) (by clear * - hs700; omega) (by clear * - m0 hs700; omega)
    have l702 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs700; omega) (by clear * - hs700; omega)
    have A703 := loc2t (s 0 + q)
    have w704 := Wc (s 0) (s 0 + q) (by ring)
    have w705 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_2_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A703 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs700; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j4 j5 j6 j8 j9 k3 k4 k6 p1 p2 p3 p4 p5 p6 p8 p9 p0 g1 g5 g8 g9 w619 w620 l695 l696 w705 hR; omega); (next => clear * - j0 j1 j3 j4 j5 j6 j8 j9 k3 k4 k6 p1 p2 p3 p4 p5 p6 p8 p9 p0 g1 g5 g8 g9 w619 w620 l695 l696 w705 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w705 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w705 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w699 l702 w704 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w619 l695 w705 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p3 p8 p9 p0 g8 g9 w619 l695 w704 hR; omega))
  ·
    have l706 := L0 (1) (s 2 + q) (by clear * - hs621; omega) (by clear * - hs621; omega)
    have l707 := L0 (1) (s 2 + q - 1) (by clear * - hs621; omega) (by clear * - hs621; omega)
    have A708 := loc2t (s 5 + q)
    have w709 := Wc (s 5) (s 5 + q) (by ring)
    have w710 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs711 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A708 (by clear * - m2 m3 m4 hs621; omega) (by clear * - hq1 m5 m6 m7 m8 m9 hlast hs621; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w619 l706 w710 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w619 l706 w710 hR; omega); (next => clear * - hR; omega)
    clear A708
    have l712 := L1 (1) (s 5 + q) (by clear * - hs711; omega) (by clear * - hs711; omega)
    have l713 := L1 (1) (s 5 + q - 1) (by clear * - hs711; omega) (by clear * - hs711; omega)
    have A714 := loc2t (s 0 + q)
    have w715 := Wc (s 0) (s 0 + q) (by ring)
    have w716 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_4_4 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A714 (by clear * - m5 m6 m7 m8 m9 hlast hs711; omega) (by clear * - hq1 hs621; omega); clear * - j0 j1 p1 g0 g1 w716 hR; omega)
theorem sub1002768 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1002587 : s 2 + q = (s 5 + 0 * K))
    (hs1002611 : s 5 - q = (s 2 + 0 * K))
    (hs1002618 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)))
    (hs1002664 : s 0 + q = (s 3 + 0 * K))
    (hs1002711 : s 3 - q = (s 0 + 0 * K))
    (hs1002718 : s 1 + q = (s 4 + 0 * K))
    (hs1002765 : s 4 - q = (s 1 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1002585 := Wc (s 2) (s 2 + q) (by ring)
  have w1002586 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1002605 := L5 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m5 hs1002587; omega)
  have l1002606 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1002609 := Wc (s 5 - q) (s 5) (by ring)
  have w1002610 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have l1002612 := L2 (0) (s 5 - q) (by clear * - hs1002587; omega) (by clear * - m2 hs1002587; omega)
  have l1002613 := L1 (0) (s 5 - q - 1) (by clear * - m1 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1002616 := Wc (s 9) (s 9 + q) (by ring)
  have w1002617 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1002658 := L2 (1) (s 9 + q) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
  have l1002659 := L2 (1) (s 9 + q - 1) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
  have w1002662 := Wc (s 0) (s 0 + q) (by ring)
  have w1002663 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1002705 := L3 (0) (s 0 + q) (by clear * - hs1002664; omega) (by clear * - m3 hs1002664; omega)
  have l1002706 := L2 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1002618; omega) (by clear * - hs1002664; omega)
  have w1002709 := Wc (s 3 - q) (s 3) (by ring)
  have w1002710 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1002712 := L0 (0) (s 3 - q) (by clear * - hs1002664; omega) (by clear * - m0 hs1002664; omega)
  have l1002713 := L9 (-1) (s 3 - q - 1) (by clear * - hs1002618; omega) (by clear * - hs1002664; omega)
  have w1002716 := Wc (s 1) (s 1 + q) (by ring)
  have w1002717 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l1002759 := L4 (0) (s 1 + q) (by clear * - hs1002718; omega) (by clear * - m1 hs1002587; omega)
  have l1002760 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs1002664; omega) (by clear * - hs1002718; omega)
  have w1002763 := Wc (s 4 - q) (s 4) (by ring)
  have w1002764 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1002766 := L1 (0) (s 4 - q) (by clear * - hs1002718; omega) (by clear * - m4 hs1002587; omega)
  have l1002767 := L0 (0) (s 4 - q - 1) (by clear * - m3 hs1002664; omega) (by clear * - hs1002718; omega)
  have A1002769 := loc2t (s 4 + q)
  have w1002770 := Wc (s 4) (s 4 + q) (by ring)
  have w1002771 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs1002772 : s 4 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_12_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002769 (by clear * - m3 hs1002587 hs1002618; omega) (by clear * - hq1 hs1002718; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w1002585 l1002605 w1002770 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j7 p7 g4 g7 w1002770 w1002771 hR; omega); (next => clear * - j3 j4 j8 p3 p4 p8 p9 g3 g4 g8 w1002617 l1002659 w1002770 hR; omega); (next => clear * - j3 j4 p3 p4 p9 g3 g4 w1002617 l1002659 w1002770 hR; omega); (next => clear * - j3 j4 p3 p4 p9 g3 g4 w1002617 l1002659 w1002770 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002606 w1002770 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002606 w1002770 hR; omega); (next => clear * - j3 j9 p3 p4 g3 g9 w1002617 l1002659 w1002771 hR; omega); (next => clear * - hR; omega)
  clear A1002769
  rcases hs1002772 with hs1002772 | hs1002772 | hs1002772
  ·
    have l1002773 := L6 (0) (s 4 + q) (by clear * - hs1002772; omega) (by clear * - m6 hs1002772; omega)
    have l1002774 := L5 (0) (s 4 + q - 1) (by clear * - m3 hs1002587 hs1002618; omega) (by clear * - hs1002772; omega)
    have A1002775 := loc2t (s 3 + q)
    have w1002776 := Wc (s 3) (s 3 + q) (by ring)
    have w1002777 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1002778 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - m2 m3 hs1002587 hs1002772; omega
    clear A1002775
    have l1002779 := L5 (0) (s 3 + q) (by clear * - hs1002778; omega) (by clear * - hs1002778; omega)
    have l1002780 := L5 (0) (s 3 + q - 1) (by clear * - hs1002778; omega) (by clear * - hs1002778; omega)
    have A1002781 := loc2t (s 6 + q)
    have w1002782 := Wc (s 6) (s 6 + q) (by ring)
    have w1002783 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1002784 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002781 (by clear * - hA m6 m7 m8 hs1002618 hs1002718 hs1002772 hs1002778; omega) (by clear * - m6 m7 m8 hs1002618; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1002770 l1002773 w1002782 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1002770 l1002773 w1002782 hR; omega)
    clear A1002781
    have l1002785 := L1 (1) (s 6 + q) (by clear * - hs1002784; omega) (by clear * - hs1002784; omega)
    have l1002786 := L1 (1) (s 6 + q - 1) (by clear * - hs1002784; omega) (by clear * - hs1002784; omega)
    have A1002787 := loc2t (s 5 + q)
    have w1002788 := Wc (s 5) (s 5 + q) (by ring)
    have w1002789 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1002790 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_23_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002787 (by clear * - hA hs1002587 hs1002718 hs1002772 hs1002784; omega) (by clear * - hs1002778 hs1002784; omega); rcases hR with hR | hR; (next => clear * - j1 j3 j4 p1 p3 p4 p5 p6 g1 g3 g4 w1002585 l1002605 w1002783 l1002786 w1002789 hR; omega); (next => clear * - hR; omega)
    clear A1002787
    have l1002791 := L1 (1) (s 5 + q) (by clear * - hs1002790; omega) (by clear * - hs1002790; omega)
    have l1002792 := L1 (1) (s 5 + q - 1) (by clear * - hs1002790; omega) (by clear * - hs1002790; omega)
    have A1002793 := loc2t (s 7 + q)
    have w1002794 := Wc (s 7) (s 7 + q) (by ring)
    have w1002795 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1002796 : s 7 + q = (s 2 + 1 * K) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002793 (by clear * - m6 hs1002778 hs1002790; omega) (by clear * - m7 m8 hs1002618; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 j8 p2 p3 p4 p8 p9 g3 g4 g8 w1002586 l1002606 w1002617 l1002659 w1002794 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p7 g3 g4 w1002770 l1002773 w1002795 hR; omega)
    clear A1002793
    have l1002797 := L2 (1) (s 7 + q) (by clear * - hs1002796; omega) (by clear * - m7 m8 hs1002618; omega)
    have l1002798 := L1 (1) (s 7 + q - 1) (by clear * - m6 hs1002778 hs1002790; omega) (by clear * - hs1002796; omega)
    have A1002799 := loc2t (s 8 + q)
    have w1002800 := Wc (s 8) (s 8 + q) (by ring)
    have w1002801 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1002802 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 hs1002618 hs1002796; omega
    clear A1002799
    have l1002803 := L2 (1) (s 8 + q) (by clear * - hs1002802; omega) (by clear * - hs1002802; omega)
    have l1002804 := L2 (1) (s 8 + q - 1) (by clear * - hs1002802; omega) (by clear * - hs1002802; omega)
    have A1002805 := loc2u (s 0 - q)
    have w1002806 := Wc (s 0 - q) (s 0) (by ring)
    have w1002807 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_10_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002805 (by clear * - m6 m7 m8 m9 hlast hs1002772; omega) (by clear * - m0 hs1002790; omega); clear * - j0 j1 p1 p2 g0 g1 w1002586 l1002606 w1002807 hR; omega)
  ·
    have l1002808 := L6 (0) (s 4 + q) (by clear * - hs1002772; omega) (by clear * - hs1002772; omega)
    have l1002809 := L6 (0) (s 4 + q - 1) (by clear * - hs1002772; omega) (by clear * - hs1002772; omega)
    have A1002810 := loc2t (s 7 + q)
    have w1002811 := Wc (s 7) (s 7 + q) (by ring)
    have w1002812 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1002813 : s 7 + q = (s 2 + 1 * K) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002810 (by clear * - hA m3 m7 m8 hs1002618 hs1002718 hs1002772; omega) (by clear * - m7 m8 hs1002618; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j8 p2 p8 p9 g2 g8 w1002617 l1002659 w1002811 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p7 g3 g4 w1002770 l1002808 w1002812 hR; omega)
    clear A1002810
    have l1002814 := L2 (1) (s 7 + q) (by clear * - hs1002813; omega) (by clear * - m7 m8 hs1002618; omega)
    have l1002815 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs1002813; omega) (by clear * - hs1002813; omega)
    have A1002816 := loc2t (s 5 + q)
    have w1002817 := Wc (s 5) (s 5 + q) (by ring)
    have w1002818 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1002819 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_23_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002816 (by clear * - hA hs1002587 hs1002718 hs1002772 hs1002813; omega) (by clear * - m3 m7 m8 hs1002587 hs1002618 hs1002772; omega); rcases hR with hR | hR; (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w1002585 l1002605 w1002817 w1002818 hR; omega); (next => clear * - hR; omega)
    clear A1002816
    have l1002820 := L1 (1) (s 5 + q) (by clear * - hs1002819; omega) (by clear * - hs1002819; omega)
    have l1002821 := L1 (1) (s 5 + q - 1) (by clear * - hs1002819; omega) (by clear * - hs1002819; omega)
    have A1002822 := loc2t (s 6 + q)
    have w1002823 := Wc (s 6) (s 6 + q) (by ring)
    have w1002824 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1002825 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - m5 hs1002772 hs1002813 hs1002819; omega
    clear A1002822
    have l1002826 := L1 (1) (s 6 + q) (by clear * - hs1002825; omega) (by clear * - hs1002825; omega)
    have l1002827 := L1 (1) (s 6 + q - 1) (by clear * - hs1002825; omega) (by clear * - hs1002825; omega)
    have A1002828 := loc2t (s 8 + q)
    have w1002829 := Wc (s 8) (s 8 + q) (by ring)
    have w1002830 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1002831 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 hs1002618 hs1002813; omega
    clear A1002828
    have l1002832 := L2 (1) (s 8 + q) (by clear * - hs1002831; omega) (by clear * - hs1002831; omega)
    have l1002833 := L2 (1) (s 8 + q - 1) (by clear * - hs1002831; omega) (by clear * - hs1002831; omega)
    have A1002834 := loc2u (s 0 - q)
    have w1002835 := Wc (s 0 - q) (s 0) (by ring)
    have w1002836 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_10_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002834 (by clear * - m7 m8 m9 hlast hs1002772; omega) (by clear * - m0 hs1002819; omega); clear * - j0 j1 p1 p2 g0 g1 w1002586 l1002606 w1002836 hR; omega)
  ·
    have l1002837 := L0 (1) (s 4 + q) (by clear * - hs1002772; omega) (by clear * - hs1002772; omega)
    have l1002838 := L0 (1) (s 4 + q - 1) (by clear * - hs1002772; omega) (by clear * - hs1002772; omega)
    have A1002839 := loc2t (s 5 + q)
    have w1002840 := Wc (s 5) (s 5 + q) (by ring)
    have w1002841 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1002842 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002839 (by clear * - m4 hs1002772; omega) (by clear * - hq1 hs1002587; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 g1 g3 g4 w1002585 l1002605 w1002770 l1002837 w1002840 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 g1 g3 g4 w1002585 l1002605 w1002770 l1002837 w1002840 hR; omega)
    clear A1002839
    have l1002843 := L0 (1) (s 5 + q) (by clear * - hs1002842; omega) (by clear * - hs1002842; omega)
    have l1002844 := L0 (1) (s 5 + q - 1) (by clear * - hs1002842; omega) (by clear * - hs1002842; omega)
    have A1002845 := loc2t (s 7 + q)
    have w1002846 := Wc (s 7) (s 7 + q) (by ring)
    have w1002847 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1002848 : s 7 + q = (s 2 + 1 * K) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002845 (by clear * - m4 m5 m6 hs1002772; omega) (by clear * - m7 m8 hs1002618; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j4 j8 p3 p4 p8 p9 g3 g4 g8 w1002617 l1002659 w1002770 l1002837 w1002846 hR; omega); (next => clear * - j1 j7 p1 g1 g7 w1002846 w1002847 hR; omega); (next => clear * - j1 j3 j4 j8 p1 p3 p4 p8 p9 g1 g3 g4 g8 w1002617 l1002659 w1002770 l1002837 w1002846 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 j6 p3 p4 p6 p7 g3 g4 g6 w1002770 l1002837 w1002840 l1002843 w1002847 hR; omega)
    clear A1002845
    have l1002849 := L2 (1) (s 7 + q) (by clear * - hs1002848; omega) (by clear * - m7 m8 hs1002618; omega)
    have l1002850 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs1002848; omega) (by clear * - hs1002848; omega)
    have A1002851 := loc2t (s 8 + q)
    have w1002852 := Wc (s 8) (s 8 + q) (by ring)
    have w1002853 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1002854 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 hs1002618 hs1002848; omega
    clear A1002851
    have l1002855 := L2 (1) (s 8 + q) (by clear * - hs1002854; omega) (by clear * - hs1002854; omega)
    have l1002856 := L2 (1) (s 8 + q - 1) (by clear * - hs1002854; omega) (by clear * - hs1002854; omega)
    have A1002857 := loc2u (s 0 - q)
    have w1002858 := Wc (s 0 - q) (s 0) (by ring)
    have w1002859 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002857 (by clear * - hq1 hs1002664; omega) (by clear * - hs1002772; omega); clear * - j3 j9 p3 p0 g3 g9 w1002617 l1002659 w1002859 hR; omega)

theorem sub1002761 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1002587 : s 2 + q = (s 5 + 0 * K))
    (hs1002611 : s 5 - q = (s 2 + 0 * K))
    (hs1002618 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)))
    (hs1002664 : s 0 + q = (s 3 + 0 * K))
    (hs1002711 : s 3 - q = (s 0 + 0 * K))
    (hs1002718 : s 1 + q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1002585 := Wc (s 2) (s 2 + q) (by ring)
  have w1002586 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1002605 := L5 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m5 hs1002587; omega)
  have l1002606 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1002609 := Wc (s 5 - q) (s 5) (by ring)
  have w1002610 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have l1002612 := L2 (0) (s 5 - q) (by clear * - hs1002587; omega) (by clear * - m2 hs1002587; omega)
  have l1002613 := L1 (0) (s 5 - q - 1) (by clear * - m1 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1002616 := Wc (s 9) (s 9 + q) (by ring)
  have w1002617 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1002658 := L2 (1) (s 9 + q) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
  have l1002659 := L2 (1) (s 9 + q - 1) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
  have w1002662 := Wc (s 0) (s 0 + q) (by ring)
  have w1002663 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1002705 := L3 (0) (s 0 + q) (by clear * - hs1002664; omega) (by clear * - m3 hs1002664; omega)
  have l1002706 := L2 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1002618; omega) (by clear * - hs1002664; omega)
  have w1002709 := Wc (s 3 - q) (s 3) (by ring)
  have w1002710 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1002712 := L0 (0) (s 3 - q) (by clear * - hs1002664; omega) (by clear * - m0 hs1002664; omega)
  have l1002713 := L9 (-1) (s 3 - q - 1) (by clear * - hs1002618; omega) (by clear * - hs1002664; omega)
  have w1002716 := Wc (s 1) (s 1 + q) (by ring)
  have w1002717 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l1002759 := L4 (0) (s 1 + q) (by clear * - hs1002718; omega) (by clear * - m1 hs1002587; omega)
  have l1002760 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs1002664; omega) (by clear * - hs1002718; omega)
  have A1002762 := loc2u (s 4 - q)
  have w1002763 := Wc (s 4 - q) (s 4) (by ring)
  have w1002764 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs1002765 : s 4 - q = (s 1 + 0 * K) := by clear * - hs1002718; omega
  clear A1002762
  have l1002766 := L1 (0) (s 4 - q) (by clear * - hs1002718; omega) (by clear * - m4 hs1002587; omega)
  have l1002767 := L0 (0) (s 4 - q - 1) (by clear * - m3 hs1002664; omega) (by clear * - hs1002718; omega)
  exact sub1002768 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1002587 hs1002611 hs1002618 hs1002664 hs1002711 hs1002718 hs1002765

theorem sub1002714 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1002587 : s 2 + q = (s 5 + 0 * K))
    (hs1002611 : s 5 - q = (s 2 + 0 * K))
    (hs1002618 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)))
    (hs1002664 : s 0 + q = (s 3 + 0 * K))
    (hs1002711 : s 3 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1002585 := Wc (s 2) (s 2 + q) (by ring)
  have w1002586 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1002605 := L5 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m5 hs1002587; omega)
  have l1002606 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1002609 := Wc (s 5 - q) (s 5) (by ring)
  have w1002610 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have l1002612 := L2 (0) (s 5 - q) (by clear * - hs1002587; omega) (by clear * - m2 hs1002587; omega)
  have l1002613 := L1 (0) (s 5 - q - 1) (by clear * - m1 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1002616 := Wc (s 9) (s 9 + q) (by ring)
  have w1002617 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1002658 := L2 (1) (s 9 + q) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
  have l1002659 := L2 (1) (s 9 + q - 1) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
  have w1002662 := Wc (s 0) (s 0 + q) (by ring)
  have w1002663 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1002705 := L3 (0) (s 0 + q) (by clear * - hs1002664; omega) (by clear * - m3 hs1002664; omega)
  have l1002706 := L2 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1002618; omega) (by clear * - hs1002664; omega)
  have w1002709 := Wc (s 3 - q) (s 3) (by ring)
  have w1002710 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1002712 := L0 (0) (s 3 - q) (by clear * - hs1002664; omega) (by clear * - m0 hs1002664; omega)
  have l1002713 := L9 (-1) (s 3 - q - 1) (by clear * - hs1002618; omega) (by clear * - hs1002664; omega)
  have A1002715 := loc2t (s 1 + q)
  have w1002716 := Wc (s 1) (s 1 + q) (by ring)
  have w1002717 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1002718 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs1002587 hs1002664; omega
  clear A1002715
  rcases hs1002718 with hs1002718 | hs1002718 | hs1002718
  ·
    have l1002719 := L3 (0) (s 1 + q) (by clear * - hs1002718; omega) (by clear * - hs1002718; omega)
    have l1002720 := L3 (0) (s 1 + q - 1) (by clear * - hs1002718; omega) (by clear * - hs1002718; omega)
    have A1002721 := loc2u (s 4 - q)
    have w1002722 := Wc (s 4 - q) (s 4) (by ring)
    have w1002723 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs1002724 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by clear * - m4 hs1002587 hs1002718; omega
    clear A1002721
    have l1002725 := L1 (0) (s 4 - q) (by clear * - hs1002718; omega) (by clear * - hs1002724; omega)
    have l1002726 := L1 (0) (s 4 - q - 1) (by clear * - hs1002718; omega) (by clear * - hs1002724; omega)
    have A1002727 := loc2t (s 5 + q)
    have w1002728 := Wc (s 5) (s 5 + q) (by ring)
    have w1002729 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1002730 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_12_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002727 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j4 p1 p4 p5 p0 g0 g1 g4 w1002585 l1002605 w1002616 l1002658 w1002716 l1002719 w1002729 hR; omega); (next => clear * - j0 j1 j4 p1 p4 p5 p0 g0 g1 g4 w1002585 l1002605 w1002616 l1002658 w1002716 l1002719 w1002729 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j4 j6 j8 k6 p1 p4 p5 p6 p8 p9 p0 g1 g4 g8 w1002616 w1002617 l1002658 l1002659 w1002716 l1002719 w1002728 w1002729 hR; omega); (next => clear * - j0 j1 j4 j6 j7 k6 p1 p4 p5 p6 p7 p0 g1 g4 g7 w1002585 l1002605 w1002616 l1002658 w1002716 l1002719 w1002729 hR; omega); (next => clear * - j0 j1 j4 j6 j7 k6 p1 p4 p5 p6 p7 p0 g1 g4 g7 w1002585 l1002605 w1002616 l1002658 w1002716 l1002719 w1002729 hR; omega); (next => clear * - j0 j1 j4 p1 p4 p5 p9 p0 g0 g1 g4 w1002616 w1002617 l1002658 l1002659 w1002716 l1002719 w1002729 hR; omega); (next => clear * - j0 j1 j4 p1 p4 p5 p9 p0 g0 g1 g4 w1002616 w1002617 l1002658 l1002659 w1002716 l1002719 w1002729 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002606 w1002729 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002606 w1002729 hR; omega); (next => clear * - j1 j4 p1 p4 p5 g1 g4 w1002716 l1002719 w1002729 hR; omega); (next => clear * - j1 j4 p1 p4 p5 g1 g4 w1002716 l1002719 w1002729 hR; omega); (next => clear * - hR; omega)
    clear A1002727
    rcases hs1002730 with hs1002730 | hs1002730
    ·
      have l1002731 := L6 (0) (s 5 + q) (by clear * - hs1002730; omega) (by clear * - hs1002730; omega)
      have l1002732 := L6 (0) (s 5 + q - 1) (by clear * - hs1002730; omega) (by clear * - hs1002730; omega)
      have A1002733 := loc2t (s 7 + q)
      have w1002734 := Wc (s 7) (s 7 + q) (by ring)
      have w1002735 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_26_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002733 (by clear * - hA m0 m4 m7 m8 m9 hlast hs1002587 hs1002718 hs1002730; omega) (by clear * - m7 m8 hs1002618; omega); clear * - j0 j1 j4 p1 p4 p5 p7 p0 g0 g1 g4 w1002616 l1002658 w1002716 l1002719 w1002729 l1002732 w1002735 hR; omega)
    ·
      have l1002736 := L1 (1) (s 5 + q) (by clear * - hs1002730; omega) (by clear * - hs1002730; omega)
      have l1002737 := L1 (1) (s 5 + q - 1) (by clear * - hs1002730; omega) (by clear * - hs1002730; omega)
      have A1002738 := loc2t (s 6 + q)
      have w1002739 := Wc (s 6) (s 6 + q) (by ring)
      have w1002740 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1002741 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002738 (by clear * - m5 hs1002730; omega) (by clear * - m6 m7 m8 hs1002618; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j6 p1 p6 p0 g0 g1 g6 w1002616 l1002658 w1002728 l1002736 w1002739 hR; omega); (next => clear * - j0 j1 j6 p1 p6 p0 g0 g1 g6 w1002616 l1002658 w1002728 l1002736 w1002739 hR; omega)
      clear A1002738
      have l1002742 := L1 (1) (s 6 + q) (by clear * - hs1002741; omega) (by clear * - hs1002741; omega)
      have l1002743 := L1 (1) (s 6 + q - 1) (by clear * - hs1002741; omega) (by clear * - hs1002741; omega)
      have A1002744 := loc2t (s 7 + q)
      have w1002745 := Wc (s 7) (s 7 + q) (by ring)
      have w1002746 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1002747 : s 7 + q = (s 2 + 1 * K) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002744 (by clear * - m5 m6 hs1002730; omega) (by clear * - m7 m8 hs1002618; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j8 p1 p8 p9 p0 g0 g1 g8 w1002616 w1002617 l1002658 l1002659 w1002745 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j6 p1 p6 p7 p0 g0 g1 g6 w1002616 l1002658 w1002728 l1002736 w1002746 hR; omega)
      clear A1002744
      have l1002748 := L2 (1) (s 7 + q) (by clear * - hs1002747; omega) (by clear * - m7 m8 hs1002618; omega)
      have l1002749 := L1 (1) (s 7 + q - 1) (by clear * - m5 m6 hs1002730; omega) (by clear * - hs1002747; omega)
      have A1002750 := loc2t (s 8 + q)
      have w1002751 := Wc (s 8) (s 8 + q) (by ring)
      have w1002752 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1002753 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 hs1002618 hs1002747; omega
      clear A1002750
      have l1002754 := L2 (1) (s 8 + q) (by clear * - hs1002753; omega) (by clear * - hs1002753; omega)
      have l1002755 := L2 (1) (s 8 + q - 1) (by clear * - hs1002753; omega) (by clear * - hs1002753; omega)
      have A1002756 := loc2u (s 0 - q)
      have w1002757 := Wc (s 0 - q) (s 0) (by ring)
      have w1002758 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (have hR := rU_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002756 (by clear * - m5 m6 hs1002587 hs1002664 hs1002747; omega) (by clear * - m0 hs1002730; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 p1 g0 g1 w1002716 l1002719 w1002758 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1002716 l1002719 w1002758 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002586 l1002606 w1002758 hR; omega))
  ·
    have l1002759 := L4 (0) (s 1 + q) (by clear * - hs1002718; omega) (by clear * - m1 hs1002587; omega)
    have l1002760 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs1002664; omega) (by clear * - hs1002718; omega)
    exact sub1002761 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1002587 hs1002611 hs1002618 hs1002664 hs1002711 hs1002718
  ·
    have l1002860 := L4 (0) (s 1 + q) (by clear * - hs1002718; omega) (by clear * - hs1002718; omega)
    have l1002861 := L4 (0) (s 1 + q - 1) (by clear * - hs1002718; omega) (by clear * - hs1002718; omega)
    have A1002862 := loc2u (s 2 - q)
    have w1002863 := Wc (s 2 - q) (s 2) (by ring)
    have w1002864 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1002865 : s 2 - q = (s 7 - 1 * K) := by have hR := rU_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002862 (by clear * - hq1 hs1002587; omega) (by clear * - hs1002618; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 j4 p2 p3 p4 g1 g3 g4 w1002585 l1002605 w1002717 l1002861 w1002864 hR; omega); (next => clear * - j1 j3 j4 p2 p3 p4 g1 g3 g4 w1002585 l1002605 w1002717 l1002861 w1002864 hR; omega); (next => clear * - j1 j3 j4 p2 p3 p4 g1 g3 g4 w1002717 l1002861 w1002863 w1002864 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 j4 p2 p3 p4 g1 g3 g4 w1002717 l1002861 w1002863 w1002864 hR; omega); (next => clear * - j1 j3 j4 j8 p2 p3 p4 p8 p9 g1 g3 g4 g8 w1002617 l1002659 w1002717 l1002861 w1002864 hR; omega); (next => clear * - j1 j3 j4 p2 p3 p4 p9 g1 g3 g4 w1002617 l1002659 w1002717 l1002861 w1002864 hR; omega)
    clear A1002862
    have l1002866 := L7 (-1) (s 2 - q) (by clear * - hs1002865; omega) (by clear * - m7 hs1002865; omega)
    have l1002867 := L6 (-1) (s 2 - q - 1) (by clear * - m6 hs1002865; omega) (by clear * - hs1002865; omega)
    have A1002868 := loc2t (s 5 + q)
    have w1002869 := Wc (s 5) (s 5 + q) (by ring)
    have w1002870 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1002871 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002868 (by clear * - hA m3 hs1002587 hs1002618 hs1002718 hs1002865; omega) (by clear * - m5 m6 hs1002865; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002863 l1002866 w1002870 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002863 l1002866 w1002870 hR; omega); (next => clear * - j3 j4 p3 p4 p5 p9 g3 g4 w1002617 l1002659 w1002870 hR; omega); (next => clear * - j3 j4 p3 p4 p5 p9 g3 g4 w1002617 l1002659 w1002870 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002606 w1002870 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002606 w1002870 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 j4 p3 p4 g1 g3 g4 w1002585 l1002605 w1002717 l1002861 w1002869 hR; omega); (next => clear * - j1 j3 j4 p3 p4 g1 g3 g4 w1002585 l1002605 w1002717 l1002861 w1002869 hR; omega)
    clear A1002868
    have l1002872 := L0 (1) (s 5 + q) (by clear * - hs1002871; omega) (by clear * - hs1002871; omega)
    have l1002873 := L0 (1) (s 5 + q - 1) (by clear * - hs1002871; omega) (by clear * - hs1002871; omega)
    have A1002874 := loc2t (s 7 + q)
    have w1002875 := Wc (s 7) (s 7 + q) (by ring)
    have w1002876 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1002877 : s 7 + q = (s 2 + 1 * K) := by clear * - hs1002865; omega
    clear A1002874
    have l1002878 := L2 (1) (s 7 + q) (by clear * - hs1002865; omega) (by clear * - m7 m8 hs1002618; omega)
    have l1002879 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs1002865; omega) (by clear * - hs1002877; omega)
    have A1002880 := loc2t (s 8 + q)
    have w1002881 := Wc (s 8) (s 8 + q) (by ring)
    have w1002882 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1002883 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 hs1002618 hs1002865; omega
    clear A1002880
    have l1002884 := L2 (1) (s 8 + q) (by clear * - hs1002883; omega) (by clear * - hs1002883; omega)
    have l1002885 := L2 (1) (s 8 + q - 1) (by clear * - hs1002883; omega) (by clear * - hs1002883; omega)
    have A1002886 := loc2u (s 0 - q)
    have w1002887 := Wc (s 0 - q) (s 0) (by ring)
    have w1002888 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002886 (by clear * - hq1 hs1002664; omega) (by clear * - hs1002871; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j9 p3 p0 g3 g9 w1002617 l1002659 w1002888 hR; omega); (next => clear * - j3 j9 p3 p0 g3 g9 w1002617 l1002659 w1002888 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002586 l1002606 w1002888 hR; omega))

theorem sub1002707 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1002587 : s 2 + q = (s 5 + 0 * K))
    (hs1002611 : s 5 - q = (s 2 + 0 * K))
    (hs1002618 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)))
    (hs1002664 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1002585 := Wc (s 2) (s 2 + q) (by ring)
  have w1002586 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1002605 := L5 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m5 hs1002587; omega)
  have l1002606 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1002609 := Wc (s 5 - q) (s 5) (by ring)
  have w1002610 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have l1002612 := L2 (0) (s 5 - q) (by clear * - hs1002587; omega) (by clear * - m2 hs1002587; omega)
  have l1002613 := L1 (0) (s 5 - q - 1) (by clear * - m1 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1002616 := Wc (s 9) (s 9 + q) (by ring)
  have w1002617 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1002658 := L2 (1) (s 9 + q) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
  have l1002659 := L2 (1) (s 9 + q - 1) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
  have w1002662 := Wc (s 0) (s 0 + q) (by ring)
  have w1002663 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1002705 := L3 (0) (s 0 + q) (by clear * - hs1002664; omega) (by clear * - m3 hs1002664; omega)
  have l1002706 := L2 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1002618; omega) (by clear * - hs1002664; omega)
  have A1002708 := loc2u (s 3 - q)
  have w1002709 := Wc (s 3 - q) (s 3) (by ring)
  have w1002710 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs1002711 : s 3 - q = (s 0 + 0 * K) := by clear * - hs1002664; omega
  clear A1002708
  have l1002712 := L0 (0) (s 3 - q) (by clear * - hs1002664; omega) (by clear * - m0 hs1002664; omega)
  have l1002713 := L9 (-1) (s 3 - q - 1) (by clear * - hs1002618; omega) (by clear * - hs1002664; omega)
  exact sub1002714 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1002587 hs1002611 hs1002618 hs1002664 hs1002711

theorem sub1002660 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1002587 : s 2 + q = (s 5 + 0 * K))
    (hs1002611 : s 5 - q = (s 2 + 0 * K))
    (hs1002618 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1002585 := Wc (s 2) (s 2 + q) (by ring)
  have w1002586 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1002605 := L5 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m5 hs1002587; omega)
  have l1002606 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1002609 := Wc (s 5 - q) (s 5) (by ring)
  have w1002610 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have l1002612 := L2 (0) (s 5 - q) (by clear * - hs1002587; omega) (by clear * - m2 hs1002587; omega)
  have l1002613 := L1 (0) (s 5 - q - 1) (by clear * - m1 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1002616 := Wc (s 9) (s 9 + q) (by ring)
  have w1002617 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1002658 := L2 (1) (s 9 + q) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
  have l1002659 := L2 (1) (s 9 + q - 1) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
  have A1002661 := loc2t (s 0 + q)
  have w1002662 := Wc (s 0) (s 0 + q) (by ring)
  have w1002663 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1002664 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) := by have hR := rT_6_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002661 (by clear * - m9 hlast hs1002618; omega) (by clear * - m0 m1 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j9 p3 p0 g3 g9 w1002617 l1002659 w1002663 hR; omega); (next => clear * - j3 j9 p3 p0 g3 g9 w1002617 l1002659 w1002663 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002586 l1002606 w1002663 hR; omega)
  clear A1002661
  rcases hs1002664 with hs1002664 | hs1002664
  ·
    have l1002665 := L2 (0) (s 0 + q) (by clear * - hs1002664; omega) (by clear * - hs1002664; omega)
    have l1002666 := L2 (0) (s 0 + q - 1) (by clear * - hs1002664; omega) (by clear * - hs1002664; omega)
    have A1002667 := loc2t (s 5 + q)
    have w1002668 := Wc (s 5) (s 5 + q) (by ring)
    have w1002669 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1002670 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_12_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002667 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002585 l1002605 w1002669 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002585 l1002605 w1002669 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j6 j8 k6 p3 p4 p5 p6 p8 p9 p0 g3 g4 g8 w1002616 w1002617 l1002658 l1002659 w1002662 l1002665 w1002668 w1002669 hR; omega); (next => clear * - j0 j3 j4 j6 j7 k6 p3 p4 p5 p6 p7 p0 g3 g4 g7 w1002585 l1002605 w1002616 l1002658 w1002662 l1002665 w1002669 hR; omega); (next => clear * - j0 j5 j6 j7 k6 p6 p7 p0 g5 g7 w1002616 l1002658 w1002662 l1002665 w1002669 hR; omega); (next => clear * - j3 j4 p3 p4 p5 p9 g3 g4 w1002617 l1002659 w1002669 hR; omega); (next => clear * - j3 j4 p3 p4 p5 p9 g3 g4 w1002617 l1002659 w1002669 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002606 w1002669 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002606 w1002669 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002662 l1002665 w1002669 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w1002585 l1002605 w1002668 w1002669 hR; omega); (next => clear * - hR; omega)
    clear A1002667
    rcases hs1002670 with hs1002670 | hs1002670
    ·
      have l1002671 := L6 (0) (s 5 + q) (by clear * - hs1002670; omega) (by clear * - hs1002670; omega)
      have l1002672 := L6 (0) (s 5 + q - 1) (by clear * - hs1002670; omega) (by clear * - hs1002670; omega)
      have A1002673 := loc2t (s 7 + q)
      have w1002674 := Wc (s 7) (s 7 + q) (by ring)
      have w1002675 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_26_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002673 (by clear * - hA m3 m4 hs1002587 hs1002664 hs1002670; omega) (by clear * - m7 m8 m9 hlast hs1002664; omega); clear * - j3 j4 p3 p4 p5 p7 g3 g4 w1002669 l1002672 w1002675 hR; omega)
    ·
      have l1002676 := L1 (1) (s 5 + q) (by clear * - hs1002670; omega) (by clear * - hs1002670; omega)
      have l1002677 := L1 (1) (s 5 + q - 1) (by clear * - hs1002670; omega) (by clear * - hs1002670; omega)
      have A1002678 := loc2t (s 6 + q)
      have w1002679 := Wc (s 6) (s 6 + q) (by ring)
      have w1002680 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1002681 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002678 (by clear * - m5 hs1002670; omega) (by clear * - m6 m7 m8 m9 hlast hs1002664; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j6 p1 p6 p0 g0 g1 g6 w1002616 l1002658 w1002668 l1002676 w1002679 hR; omega); (next => clear * - j0 j1 j6 p1 p6 p0 g0 g1 g6 w1002616 l1002658 w1002668 l1002676 w1002679 hR; omega)
      clear A1002678
      have l1002682 := L1 (1) (s 6 + q) (by clear * - hs1002681; omega) (by clear * - hs1002681; omega)
      have l1002683 := L1 (1) (s 6 + q - 1) (by clear * - hs1002681; omega) (by clear * - hs1002681; omega)
      have A1002684 := loc2t (s 7 + q)
      have w1002685 := Wc (s 7) (s 7 + q) (by ring)
      have w1002686 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1002687 : s 7 + q = (s 2 + 1 * K) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002684 (by clear * - m5 m6 hs1002670; omega) (by clear * - m7 m8 m9 hlast hs1002664; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j8 p1 p8 p9 p0 g0 g1 g8 w1002616 w1002617 l1002658 l1002659 w1002685 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j6 p1 p6 p7 p0 g0 g1 g6 w1002616 l1002658 w1002668 l1002676 w1002686 hR; omega)
      clear A1002684
      have l1002688 := L2 (1) (s 7 + q) (by clear * - hs1002687; omega) (by clear * - m7 m8 m9 hlast hs1002664; omega)
      have l1002689 := L1 (1) (s 7 + q - 1) (by clear * - m5 m6 hs1002670; omega) (by clear * - hs1002687; omega)
      have A1002690 := loc2t (s 8 + q)
      have w1002691 := Wc (s 8) (s 8 + q) (by ring)
      have w1002692 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1002693 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 m9 hlast hs1002664 hs1002687; omega
      clear A1002690
      have l1002694 := L2 (1) (s 8 + q) (by clear * - hs1002693; omega) (by clear * - hs1002693; omega)
      have l1002695 := L2 (1) (s 8 + q - 1) (by clear * - hs1002693; omega) (by clear * - hs1002693; omega)
      have A1002696 := loc2u (s 2 - q)
      have w1002697 := Wc (s 2 - q) (s 2) (by ring)
      have w1002698 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs1002699 : s 2 - q = (s 7 - 1 * K) := by clear * - hs1002687; omega
      clear A1002696
      have l1002700 := L7 (-1) (s 2 - q) (by clear * - hs1002687; omega) (by clear * - hs1002693; omega)
      have l1002701 := L6 (-1) (s 2 - q - 1) (by clear * - hs1002681; omega) (by clear * - hs1002699; omega)
      have A1002702 := loc2u (s 7 - q)
      have w1002703 := Wc (s 7 - q) (s 7) (by ring)
      have w1002704 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
      exfalso; (have hR := rU_26_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002702 (by clear * - hq1 hs1002699; omega) (by clear * - m0 m7 m8 m9 hlast hs1002670; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j6 p1 p6 p7 p0 g0 g1 g6 w1002616 l1002658 w1002668 l1002676 w1002704 hR; omega); (next => clear * - j0 j1 j6 p1 p6 p7 p0 g0 g1 g6 w1002616 l1002658 w1002668 l1002676 w1002704 hR; omega); (next => clear * - j3 j8 p3 p8 p9 g3 g8 w1002617 l1002659 w1002703 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1002685 l1002688 w1002703 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1002685 l1002688 w1002703 hR; omega))
  ·
    have l1002705 := L3 (0) (s 0 + q) (by clear * - hs1002664; omega) (by clear * - m3 hs1002664; omega)
    have l1002706 := L2 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1002618; omega) (by clear * - hs1002664; omega)
    exact sub1002707 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1002587 hs1002611 hs1002618 hs1002664

theorem sub1002614 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1002587 : s 2 + q = (s 5 + 0 * K))
    (hs1002611 : s 5 - q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1002585 := Wc (s 2) (s 2 + q) (by ring)
  have w1002586 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1002605 := L5 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m5 hs1002587; omega)
  have l1002606 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1002609 := Wc (s 5 - q) (s 5) (by ring)
  have w1002610 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have l1002612 := L2 (0) (s 5 - q) (by clear * - hs1002587; omega) (by clear * - m2 hs1002587; omega)
  have l1002613 := L1 (0) (s 5 - q - 1) (by clear * - m1 hs1002587; omega) (by clear * - hs1002587; omega)
  have A1002615 := loc2t (s 9 + q)
  have w1002616 := Wc (s 9) (s 9 + q) (by ring)
  have w1002617 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1002618 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) ∨ s 9 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by have hR := rT_20_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002615 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m9 hlast hs1002587; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1002617 hR; omega); (next => clear * - j9 g9 w1002617 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1002616 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1002616 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j9 p3 g3 g9 w1002616 w1002617 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002606 w1002616 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002606 w1002616 hR; omega)
  clear A1002615
  rcases hs1002618 with hs1002618 | hs1002618 | hs1002618 | hs1002618
  ·
    have l1002619 := L0 (1) (s 9 + q) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
    have l1002620 := L0 (1) (s 9 + q - 1) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
    have A1002621 := loc2t (s 5 + q)
    have w1002622 := Wc (s 5) (s 5 + q) (by ring)
    have w1002623 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1002624 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002621 (by clear * - hA m1 m2 m3 m4 hs1002587 hs1002618; omega) (by clear * - m5 m6 m7 m8 hs1002618; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002606 w1002623 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002606 w1002623 hR; omega); (next => clear * - hR; omega)
    clear A1002621
    have l1002625 := L0 (1) (s 5 + q) (by clear * - hs1002624; omega) (by clear * - hs1002624; omega)
    have l1002626 := L0 (1) (s 5 + q - 1) (by clear * - hs1002624; omega) (by clear * - hs1002624; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1002616 l1002619; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1002616 l1002619; omega
    have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 k3 k4 p1 p2 p3 p4 p5 p0 g1 g3 g4 w1002586 l1002606 w1002616 l1002619 w1002623 l1002626; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1002616 l1002619; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1002616 l1002619; omega
    have e5 : v 5 = 1 := by clear * - j5 g5 w1002622 w1002623 l1002625 l1002626; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1002616 l1002619; omega
    have e7 : v 7 = 1 := by clear * - j0 j3 j4 j6 j7 j8 j9 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g3 g4 g7 g9 w1002585 l1002605 w1002616 l1002619 w1002623 l1002626; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1002616 l1002619; omega
    have e9 : v 9 = 1 := by clear * - j9 g9 w1002616 w1002617 l1002619 l1002620; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
  ·
    have l1002627 := L2 (1) (s 9 + q) (by clear * - hs1002618; omega) (by clear * - m2 hs1002618; omega)
    have l1002628 := L1 (1) (s 9 + q - 1) (by clear * - m1 hs1002618; omega) (by clear * - hs1002618; omega)
    have A1002629 := loc2u (s 2 - q)
    have w1002630 := Wc (s 2 - q) (s 2) (by ring)
    have w1002631 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1002632 : s 2 - q = (s 9 - 1 * K) := by clear * - hs1002618; omega
    clear A1002629
    have l1002633 := L9 (-1) (s 2 - q) (by clear * - hs1002618; omega) (by clear * - m9 hlast hs1002632; omega)
    have l1002634 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hs1002618; omega) (by clear * - hs1002618; omega)
    have A1002635 := loc2u (s 9 - q)
    have w1002636 := Wc (s 9 - q) (s 9) (by ring)
    have w1002637 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs1002638 : ((s 2 + 0 * K) < s 9 - q ∧ s 9 - q < (s 3 + 0 * K)) ∨ ((s 3 + 0 * K) < s 9 - q ∧ s 9 - q < (s 4 + 0 * K)) := by have hR := rU_26_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002635 (by clear * - m5 m6 m7 m8 hs1002587; omega) (by clear * - hA m0 m1 m9 hlast hs1002587 hs1002618; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j3 p1 p3 p0 g0 g1 g3 w1002617 l1002628 w1002636 w1002637 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002606 w1002636 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002606 w1002636 hR; omega)
    clear A1002635
    rcases hs1002638 with hs1002638 | hs1002638
    ·
      have l1002639 := L2 (0) (s 9 - q) (by clear * - hs1002638; omega) (by clear * - hs1002638; omega)
      have l1002640 := L2 (0) (s 9 - q - 1) (by clear * - hs1002638; omega) (by clear * - hs1002638; omega)
      have A1002641 := loc2t (s 5 + q)
      have w1002642 := Wc (s 5) (s 5 + q) (by ring)
      have w1002643 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1002644 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002641 (by clear * - m3 m4 hs1002638; omega) (by clear * - m5 m6 m7 m8 hs1002618; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002606 w1002643 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002606 w1002643 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w1002617 l1002628 w1002637 l1002640 w1002643 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w1002585 l1002605 w1002642 w1002643 hR; omega); (next => clear * - hR; omega)
      clear A1002641
      have l1002645 := L1 (1) (s 5 + q) (by clear * - hs1002644; omega) (by clear * - hs1002644; omega)
      have l1002646 := L1 (1) (s 5 + q - 1) (by clear * - hs1002644; omega) (by clear * - hs1002644; omega)
      have A1002647 := loc2t (s 6 + q)
      have w1002648 := Wc (s 6) (s 6 + q) (by ring)
      have w1002649 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1002650 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - m5 m6 m7 m8 hs1002618 hs1002644; omega
      clear A1002647
      have l1002651 := L1 (1) (s 6 + q) (by clear * - hs1002650; omega) (by clear * - hs1002650; omega)
      have l1002652 := L1 (1) (s 6 + q - 1) (by clear * - hs1002650; omega) (by clear * - hs1002650; omega)
      have A1002653 := loc2t (s 7 + q)
      have w1002654 := Wc (s 7) (s 7 + q) (by ring)
      have w1002655 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002653 (by clear * - m5 m6 hs1002644; omega) (by clear * - m7 m8 hs1002618; omega); clear * - j0 j1 j8 p1 p8 p9 p0 g0 g1 g8 w1002616 l1002627 w1002637 l1002640 w1002654 hR; omega)
    ·
      have l1002656 := L3 (0) (s 9 - q) (by clear * - hs1002638; omega) (by clear * - hs1002638; omega)
      have l1002657 := L3 (0) (s 9 - q - 1) (by clear * - hs1002638; omega) (by clear * - hs1002638; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p0 g0 g1 w1002617 l1002628 w1002636 w1002637 l1002656 l1002657; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p0 g1 w1002617 l1002628 w1002636 w1002637 l1002656 l1002657; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p0 g0 g1 g3 w1002616 w1002617 l1002627 l1002628 w1002636 w1002637 l1002656 l1002657; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p0 g1 g3 w1002617 l1002628 w1002636 w1002637 l1002656 l1002657; omega
      have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p0 g1 g4 w1002617 l1002628 w1002636 w1002637 l1002656 l1002657; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j4 j5 j6 j7 j8 k4 k6 k8 p1 p4 p5 p6 p7 p8 p9 p0 g1 g5 g7 w1002617 l1002628 w1002636 w1002637 l1002656 l1002657; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p0 g1 g6 w1002617 l1002628 w1002636 w1002637 l1002656 l1002657; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j3 j6 j7 j8 k6 k8 p1 p3 p6 p7 p8 p9 p0 g1 g3 g7 w1002585 l1002605 w1002617 l1002628 w1002636 w1002637 l1002656 l1002657; omega
      have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p0 g1 g8 w1002617 l1002628 w1002636 w1002637 l1002656 l1002657; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1002636 w1002637 l1002656 l1002657; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
  ·
    have l1002658 := L2 (1) (s 9 + q) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
    have l1002659 := L2 (1) (s 9 + q - 1) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
    exact sub1002660 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1002587 hs1002611 hs1002618
  ·
    have l1002889 := L3 (1) (s 9 + q) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
    have l1002890 := L3 (1) (s 9 + q - 1) (by clear * - hs1002618; omega) (by clear * - hs1002618; omega)
    have A1002891 := loc2t (s 0 + q)
    have w1002892 := Wc (s 0) (s 0 + q) (by ring)
    have w1002893 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1002894 : ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) := by have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002891 (by clear * - m9 hlast hs1002618; omega) (by clear * - m0 m1 hs1002587; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002586 l1002606 w1002893 hR; omega)
    clear A1002891
    rcases hs1002894 with hs1002894 | hs1002894
    ·
      have l1002895 := L3 (0) (s 0 + q) (by clear * - hs1002894; omega) (by clear * - hs1002894; omega)
      have l1002896 := L3 (0) (s 0 + q - 1) (by clear * - hs1002894; omega) (by clear * - hs1002894; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1002616 l1002889 w1002892 l1002895; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1002616 l1002889 w1002892 l1002895; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 k1 k3 p1 p2 p3 p0 g1 g3 w1002616 l1002889 w1002892 l1002895; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1002616 l1002889 w1002892 l1002895; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1002616 l1002889 w1002892 l1002895; omega
      have e5 : v 5 = 1 := by clear * - j0 j4 j5 j6 j7 j8 j9 k4 k6 k8 p4 p5 p6 p7 p8 p9 p0 g5 g7 g9 w1002616 l1002889 w1002892 l1002895; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1002616 l1002889 w1002892 l1002895; omega
      have e7 : v 7 = 1 := by clear * - j0 j3 j6 j7 j8 j9 k6 k8 p3 p6 p7 p8 p9 p0 g3 g7 g9 w1002585 l1002605 w1002616 l1002889 w1002892 l1002895; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1002616 l1002889 w1002892 l1002895; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1002616 w1002617 l1002889 l1002890; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1002897 := L4 (0) (s 0 + q) (by clear * - hs1002894; omega) (by clear * - m0 m1 hs1002587; omega)
      have l1002898 := L3 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1002618; omega) (by clear * - hs1002894; omega)
      have A1002899 := loc2t (s 1 + q)
      have w1002900 := Wc (s 1) (s 1 + q) (by ring)
      have w1002901 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1002902 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs1002587 hs1002894; omega
      clear A1002899
      have l1002903 := L4 (0) (s 1 + q) (by clear * - hs1002902; omega) (by clear * - hs1002902; omega)
      have l1002904 := L4 (0) (s 1 + q - 1) (by clear * - hs1002902; omega) (by clear * - hs1002902; omega)
      have A1002905 := loc2t (s 4 + q)
      have w1002906 := Wc (s 4) (s 4 + q) (by ring)
      have w1002907 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1002908 : s 4 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002905 (by clear * - m2 hs1002587 hs1002618; omega) (by clear * - hq1 hs1002894; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1002585 w1002586 l1002605 l1002606 w1002616 l1002889 w1002906 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j7 p1 p2 p4 p7 p0 g0 g1 g7 w1002586 l1002606 w1002616 l1002889 w1002906 w1002907 hR; omega); (next => clear * - j0 j1 j3 j6 j7 k6 p1 p2 p3 p6 p7 p0 g1 g3 g7 w1002585 w1002586 l1002605 l1002606 w1002616 l1002889 w1002906 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002606 w1002906 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002606 w1002906 hR; omega)
      clear A1002905
      rcases hs1002908 with hs1002908 | hs1002908 | hs1002908 | hs1002908
      ·
        have l1002909 := L6 (0) (s 4 + q) (by clear * - hs1002908; omega) (by clear * - m6 hs1002908; omega)
        have l1002910 := L5 (0) (s 4 + q - 1) (by clear * - m2 hs1002587 hs1002618; omega) (by clear * - hs1002908; omega)
        have A1002911 := loc2t (s 3 + q)
        have w1002912 := Wc (s 3) (s 3 + q) (by ring)
        have w1002913 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs1002914 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - m2 hs1002587 hs1002618 hs1002908; omega
        clear A1002911
        have l1002915 := L5 (0) (s 3 + q) (by clear * - hs1002914; omega) (by clear * - hs1002914; omega)
        have l1002916 := L5 (0) (s 3 + q - 1) (by clear * - hs1002914; omega) (by clear * - hs1002914; omega)
        have A1002917 := loc2t (s 5 + q)
        have w1002918 := Wc (s 5) (s 5 + q) (by ring)
        have w1002919 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        have hs1002920 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by have hR := rT_14_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002917 (by clear * - m4 hs1002908; omega) (by clear * - hq1 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j3 j6 j7 k6 p1 p2 p3 p5 p6 p7 p0 g1 g3 g7 w1002585 w1002586 l1002605 l1002606 w1002616 l1002889 w1002919 hR; omega); (next => clear * - j0 j1 j3 j6 j7 k6 p1 p2 p3 p5 p6 p7 p0 g1 g3 g7 w1002585 w1002586 l1002605 l1002606 w1002616 l1002889 w1002919 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002606 w1002919 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002606 w1002919 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j3 p1 p3 p0 g0 g1 g3 w1002585 l1002605 w1002616 l1002889 w1002918 hR; omega); (next => clear * - j0 j1 j3 p1 p3 p0 g0 g1 g3 w1002585 l1002605 w1002616 l1002889 w1002918 hR; omega)
        clear A1002917
        rcases hs1002920 with hs1002920 | hs1002920 | hs1002920 | hs1002920 | hs1002920
        ·
          have l1002921 := L6 (0) (s 5 + q) (by clear * - hs1002920; omega) (by clear * - hs1002920; omega)
          have l1002922 := L6 (0) (s 5 + q - 1) (by clear * - hs1002920; omega) (by clear * - hs1002920; omega)
          have e0 : v 0 = -1 := by clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1002585 w1002586 l1002605 l1002606 w1002616 l1002889 w1002906 l1002909 w1002918 l1002921; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1002606 w1002892 l1002897; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p0 g0 g1 g3 w1002585 w1002586 l1002605 l1002606 w1002616 l1002889 w1002906 l1002909 w1002918 l1002921; omega
          have e3 : v 3 = -1 := by clear * - j3 p3 p4 g3 w1002585 l1002605 w1002907 l1002910; omega
          have e4 : v 4 = -1 := by clear * - j0 j1 j3 k4 p1 p2 p3 p0 g1 g3 g4 w1002585 w1002586 l1002605 l1002606 w1002616 l1002889 w1002906 l1002909 w1002918 l1002921; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1002906 l1002909 w1002918 l1002921; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 j3 k6 p1 p2 p3 p0 g1 g3 g6 w1002585 w1002586 l1002605 l1002606 w1002616 l1002889 w1002906 l1002909 w1002918 l1002921; omega
          have e7 : v 7 = 1 := by clear * - j0 j1 j3 j7 j8 j9 k8 p1 p2 p3 p7 p8 p9 p0 g1 g3 g7 g9 w1002585 w1002586 l1002605 l1002606 w1002616 l1002889 w1002906 l1002909 w1002918 l1002921; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 j3 k8 p1 p2 p3 p0 g1 g3 g8 w1002585 w1002586 l1002605 l1002606 w1002616 l1002889 w1002906 l1002909 w1002918 l1002921; omega
          have e9 : v 9 = 1 := by clear * - j9 g9 w1002616 w1002617 l1002889 l1002890; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1002923 := L7 (0) (s 5 + q) (by clear * - hs1002920; omega) (by clear * - m7 hs1002920; omega)
          have l1002924 := L6 (0) (s 5 + q - 1) (by clear * - m6 hs1002920; omega) (by clear * - hs1002920; omega)
          have A1002925 := loc2t (s 6 + q)
          have w1002926 := Wc (s 6) (s 6 + q) (by ring)
          have w1002927 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
          have hs1002928 : s 6 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 6 + q ∧ s 6 + q < (s 4 + 1 * K)) := by have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002925 (by clear * - hA m7 m8 hs1002587 hs1002618 hs1002908 hs1002920; omega) (by clear * - m6 m7 m8 hs1002618; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1002586 l1002606 w1002616 l1002889 w1002906 l1002909 w1002926 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
          clear A1002925
          rcases hs1002928 with hs1002928 | hs1002928
          ·
            have l1002929 := L3 (1) (s 6 + q) (by clear * - hs1002928; omega) (by clear * - m6 m7 m8 hs1002618; omega)
            have l1002930 := L2 (1) (s 6 + q - 1) (by clear * - m2 hs1002928; omega) (by clear * - hs1002928; omega)
            have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002606 w1002616 l1002889 w1002906 l1002909 w1002926 l1002929; omega
            have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1002606 w1002892 l1002897; omega
            have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g3 w1002586 l1002606 w1002616 l1002889 w1002906 l1002909 w1002926 l1002929; omega
            have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p0 g1 g3 w1002586 l1002606 w1002616 l1002889 w1002906 l1002909 w1002926 l1002929; omega
            have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 p0 g1 g4 w1002586 l1002606 w1002616 l1002889 w1002906 l1002909 w1002926 l1002929; omega
            have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1002906 w1002907 l1002909 l1002910 w1002926 l1002929; omega
            have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p0 g1 g6 w1002586 l1002606 w1002616 l1002889 w1002906 l1002909 w1002926 l1002929; omega
            have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1002907 l1002910 w1002918 l1002923 w1002926 l1002929; omega
            have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p0 g1 g8 w1002586 l1002606 w1002616 l1002889 w1002906 l1002909 w1002926 l1002929; omega
            have e9 : v 9 = 1 := by clear * - j9 g9 w1002616 w1002617 l1002889 l1002890; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
          ·
            have l1002931 := L3 (1) (s 6 + q) (by clear * - hs1002928; omega) (by clear * - hs1002928; omega)
            have l1002932 := L3 (1) (s 6 + q - 1) (by clear * - hs1002928; omega) (by clear * - hs1002928; omega)
            have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002606 w1002616 l1002889 w1002906 l1002909 w1002926 l1002931; omega
            have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1002606 w1002892 l1002897; omega
            have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g3 w1002586 l1002606 w1002616 l1002889 w1002906 l1002909 w1002926 l1002931; omega
            have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p0 g1 g3 w1002586 l1002606 w1002616 l1002889 w1002906 l1002909 w1002926 l1002931; omega
            have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 p0 g1 g4 w1002586 l1002606 w1002616 l1002889 w1002906 l1002909 w1002926 l1002931; omega
            have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1002906 w1002907 l1002909 l1002910 w1002926 l1002931; omega
            have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p0 g1 g6 w1002586 l1002606 w1002616 l1002889 w1002906 l1002909 w1002926 l1002931; omega
            have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1002907 l1002910 w1002918 l1002923 w1002926 l1002931; omega
            have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p0 g1 g8 w1002586 l1002606 w1002616 l1002889 w1002906 l1002909 w1002926 l1002931; omega
            have e9 : v 9 = 1 := by clear * - j9 g9 w1002616 w1002617 l1002889 l1002890; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1002933 := L8 (0) (s 5 + q) (by clear * - hs1002920; omega) (by clear * - hs1002920; omega)
          have l1002934 := L8 (0) (s 5 + q - 1) (by clear * - hs1002920; omega) (by clear * - hs1002920; omega)
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p5 p9 p0 g0 g1 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002934; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1002606 w1002892 l1002897; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p5 p9 p0 g1 g3 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002934; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p5 p9 p0 g1 g3 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002934; omega
          have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 p5 p9 p0 g1 g4 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002934; omega
          have e5 : v 5 = 1 := by clear * - j5 p4 p9 g5 w1002617 l1002890 w1002907 l1002910 w1002919 l1002934; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p5 p9 p0 g1 g6 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002934; omega
          have e7 : v 7 = 1 := by clear * - j0 j1 j3 j6 j7 j8 k6 k8 p1 p2 p3 p5 p6 p7 p8 p9 p0 g1 g3 g7 w1002585 w1002586 l1002605 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002934; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p5 p9 p0 g1 g8 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002934; omega
          have e9 : v 9 = 1 := by clear * - j9 g9 w1002616 w1002617 l1002889 l1002890; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1002935 := L9 (0) (s 5 + q) (by clear * - hs1002920; omega) (by clear * - m9 hlast hs1002920; omega)
          have l1002936 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs1002920; omega) (by clear * - hs1002920; omega)
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p5 p9 p0 g0 g1 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002936; omega
          have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p5 p9 p0 g1 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002936; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p5 p9 p0 g1 g3 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002936; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p5 p9 p0 g1 g3 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002936; omega
          have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 p5 p9 p0 g1 g4 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002936; omega
          have e5 : v 5 = 1 := by clear * - j5 p4 p9 g5 w1002617 l1002890 w1002907 l1002910 w1002919 l1002936; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p5 p9 p0 g1 g6 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002936; omega
          have e7 : v 7 = 1 := by clear * - j0 j1 j6 j7 j8 k6 k8 p1 p2 p5 p6 p7 p8 p9 p0 g1 g7 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002918 w1002919 l1002935 l1002936; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p5 p9 p0 g1 g8 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002919 l1002936; omega
          have e9 : v 9 = 1 := by clear * - j9 g9 w1002616 w1002617 l1002889 l1002890; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1002937 := L0 (1) (s 5 + q) (by clear * - hs1002920; omega) (by clear * - hs1002920; omega)
          have l1002938 := L0 (1) (s 5 + q - 1) (by clear * - hs1002920; omega) (by clear * - hs1002920; omega)
          have e0 : v 0 = -1 := by clear * - j0 j3 p3 p0 g0 g3 w1002585 l1002605 w1002616 l1002889 w1002918 l1002937; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1002606 w1002892 l1002897; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p0 g0 g1 g3 w1002585 w1002586 l1002605 l1002606 w1002616 l1002889 w1002892 l1002897 w1002918 l1002937; omega
          have e3 : v 3 = -1 := by clear * - j3 p3 p4 g3 w1002585 l1002605 w1002907 l1002910; omega
          have e4 : v 4 = -1 := by clear * - j0 j3 k4 p3 p0 g3 g4 w1002585 l1002605 w1002616 l1002889 w1002918 l1002937; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1002892 l1002897 w1002918 l1002937; omega
          have e6 : v 6 = -1 := by clear * - j0 j3 k6 p3 p0 g3 g6 w1002585 l1002605 w1002616 l1002889 w1002918 l1002937; omega
          have e7 : v 7 = 1 := by clear * - j0 j3 j6 j7 j8 j9 k6 k8 p3 p6 p7 p8 p9 p0 g3 g7 g9 w1002585 l1002605 w1002616 l1002889 w1002918 l1002937; omega
          have e8 : v 8 = -1 := by clear * - j0 j3 k8 p3 p0 g3 g8 w1002585 l1002605 w1002616 l1002889 w1002918 l1002937; omega
          have e9 : v 9 = 1 := by clear * - j9 g9 w1002616 w1002617 l1002889 l1002890; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1002939 := L6 (0) (s 4 + q) (by clear * - hs1002908; omega) (by clear * - hs1002908; omega)
        have l1002940 := L6 (0) (s 4 + q - 1) (by clear * - hs1002908; omega) (by clear * - hs1002908; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p4 p0 g0 g1 w1002586 l1002606 w1002616 l1002889 w1002906 w1002907 l1002939 l1002940; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1002606 w1002892 l1002897; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p4 p0 g1 g3 w1002586 l1002606 w1002616 l1002889 w1002906 w1002907 l1002939 l1002940; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p4 p0 g1 g3 w1002586 l1002606 w1002616 l1002889 w1002906 w1002907 l1002939 l1002940; omega
        have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 p4 p0 g1 g4 w1002586 l1002606 w1002616 l1002889 w1002906 w1002907 l1002939 l1002940; omega
        have e5 : v 5 = 1 := by clear * - j0 j1 j5 j6 k6 p1 p2 p4 p5 p6 p0 g1 g5 w1002586 l1002606 w1002616 l1002889 w1002906 w1002907 l1002939 l1002940; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p4 p0 g1 g6 w1002586 l1002606 w1002616 l1002889 w1002906 w1002907 l1002939 l1002940; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j7 j8 j9 k8 p1 p2 p4 p7 p8 p9 p0 g1 g7 g9 w1002586 l1002606 w1002616 l1002889 w1002906 w1002907 l1002939 l1002940; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p4 p0 g1 g8 w1002586 l1002606 w1002616 l1002889 w1002906 w1002907 l1002939 l1002940; omega
        have e9 : v 9 = 1 := by clear * - j9 g9 w1002616 w1002617 l1002889 l1002890; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1002941 := L8 (0) (s 4 + q) (by clear * - hs1002908; omega) (by clear * - m8 hs1002908; omega)
        have l1002942 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1002908; omega) (by clear * - hs1002908; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p9 p0 g0 g1 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002941; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1002606 w1002892 l1002897; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p9 p0 g1 g3 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002941; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p9 p0 g1 g3 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002941; omega
        have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 p9 p0 g1 g4 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002941; omega
        have e5 : v 5 = 1 := by clear * - j0 j1 j5 j6 j7 k6 p1 p2 p4 p5 p6 p7 p9 p0 g1 g5 g7 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 w1002907 l1002941 l1002942; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p9 p0 g1 g6 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002941; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j3 j6 j7 k6 p1 p2 p3 p4 p6 p7 p9 p0 g1 g3 g7 w1002585 w1002586 l1002605 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 w1002907 l1002941 l1002942; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p9 p0 g1 g8 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002941; omega
        have e9 : v 9 = 1 := by clear * - j9 g9 w1002616 w1002617 l1002889 l1002890; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1002943 := L8 (0) (s 4 + q) (by clear * - hs1002908; omega) (by clear * - hs1002908; omega)
        have l1002944 := L8 (0) (s 4 + q - 1) (by clear * - hs1002908; omega) (by clear * - hs1002908; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p9 p0 g0 g1 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002943; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1002606 w1002892 l1002897; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p9 p0 g1 g3 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002943; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p9 p0 g1 g3 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002943; omega
        have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 p9 p0 g1 g4 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002943; omega
        have e5 : v 5 = 1 := by clear * - j0 j1 j5 j6 j7 j8 k6 k8 p1 p2 p5 p6 p7 p8 p9 p0 g1 g5 g7 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002943; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p9 p0 g1 g6 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002943; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j3 j6 j7 j8 k6 k8 p1 p2 p3 p6 p7 p8 p9 p0 g1 g3 g7 w1002585 w1002586 l1002605 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002943; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p9 p0 g1 g8 w1002586 l1002606 w1002616 w1002617 l1002889 l1002890 w1002906 l1002943; omega
        have e9 : v 9 = 1 := by clear * - j9 g9 w1002616 w1002617 l1002889 l1002890; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38

theorem sub1002607 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1002587 : s 2 + q = (s 5 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1002585 := Wc (s 2) (s 2 + q) (by ring)
  have w1002586 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1002605 := L5 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m5 hs1002587; omega)
  have l1002606 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs1002587; omega) (by clear * - hs1002587; omega)
  have A1002608 := loc2u (s 5 - q)
  have w1002609 := Wc (s 5 - q) (s 5) (by ring)
  have w1002610 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have hs1002611 : s 5 - q = (s 2 + 0 * K) := by clear * - hs1002587; omega
  clear A1002608
  have l1002612 := L2 (0) (s 5 - q) (by clear * - hs1002587; omega) (by clear * - m2 hs1002587; omega)
  have l1002613 := L1 (0) (s 5 - q - 1) (by clear * - m1 hs1002587; omega) (by clear * - hs1002587; omega)
  exact sub1002614 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1002587 hs1002611

theorem sub1003061 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1002587 : s 2 + q = (s 7 + 0 * K))
    (hs1003044 : s 7 - q = (s 2 + 0 * K))
    (hs1003051 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)))
    (hs1003058 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1002585 := Wc (s 2) (s 2 + q) (by ring)
  have w1002586 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1003038 := L7 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m7 hs1002587; omega)
  have l1003039 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1003042 := Wc (s 7 - q) (s 7) (by ring)
  have w1003043 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1003045 := L2 (0) (s 7 - q) (by clear * - hs1002587; omega) (by clear * - m2 hs1002587; omega)
  have l1003046 := L1 (0) (s 7 - q - 1) (by clear * - m1 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1003049 := Wc (s 5) (s 5 + q) (by ring)
  have w1003050 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1003052 := L8 (0) (s 5 + q) (by clear * - hs1003051; omega) (by clear * - hs1003051; omega)
  have l1003053 := L8 (0) (s 5 + q - 1) (by clear * - hs1003051; omega) (by clear * - hs1003051; omega)
  have w1003056 := Wc (s 3) (s 3 + q) (by ring)
  have w1003057 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have l1003059 := L7 (0) (s 3 + q) (by clear * - hs1003058; omega) (by clear * - hs1003058; omega)
  have l1003060 := L7 (0) (s 3 + q - 1) (by clear * - hs1003058; omega) (by clear * - hs1003058; omega)
  have A1003062 := loc2t (s 4 + q)
  have w1003063 := Wc (s 4) (s 4 + q) (by ring)
  have w1003064 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs1003065 : s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003062 (by clear * - m3 hs1003058; omega) (by clear * - m4 hs1003051; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w1002585 l1003038 w1003063 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1003062
  rcases hs1003065 with hs1003065 | hs1003065
  ·
    have l1003066 := L8 (0) (s 4 + q) (by clear * - hs1003065; omega) (by clear * - m4 hs1003051; omega)
    have l1003067 := L7 (0) (s 4 + q - 1) (by clear * - m3 hs1003058; omega) (by clear * - hs1003065; omega)
    have A1003068 := loc2u (s 8 - q)
    have w1003069 := Wc (s 8 - q) (s 8) (by ring)
    have w1003070 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs1003071 : s 8 - q = (s 4 + 0 * K) := by clear * - hs1003065; omega
    clear A1003068
    have l1003072 := L4 (0) (s 8 - q) (by clear * - hs1003065; omega) (by clear * - hs1003051; omega)
    have l1003073 := L3 (0) (s 8 - q - 1) (by clear * - hs1003058; omega) (by clear * - hs1003065; omega)
    have A1003074 := loc2u (s 0 - q)
    have w1003075 := Wc (s 0 - q) (s 0) (by ring)
    have w1003076 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1003077 : ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) ∨ ((s 7 - 1 * K) < s 0 - q ∧ s 0 - q < (s 8 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 9 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003074 (by clear * - m9 hlast hs1003051; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002586 l1003039 w1003076 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002586 l1003039 w1003076 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j5 j6 k6 p1 p2 p6 g1 g5 w1002586 l1003039 w1003050 l1003053 w1003076 hR; omega); (next => clear * - j0 j1 j5 j6 k6 p1 p2 p6 g1 g5 w1002586 l1003039 w1003050 l1003053 w1003076 hR; omega); (next => clear * - hR; omega)
    clear A1003074
    rcases hs1003077 with hs1003077 | hs1003077 | hs1003077 | hs1003077 | hs1003077
    ·
      have l1003078 := L5 (-1) (s 0 - q) (by clear * - hs1003077; omega) (by clear * - hs1003077; omega)
      have l1003079 := L5 (-1) (s 0 - q - 1) (by clear * - hs1003077; omega) (by clear * - hs1003077; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w1003075 w1003076 l1003078 l1003079; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003075 w1003076 l1003078 l1003079; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k1 k4 p1 p2 p3 p4 p5 g1 g3 g4 g5 w1002585 l1003038 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003075 w1003076 l1003078 l1003079; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003075 w1003076 l1003078 l1003079; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003075 w1003076 l1003078 l1003079; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003075 w1003076 l1003078 l1003079; omega
      have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 k4 k6 p4 p5 p6 p7 g5 g7 w1003056 l1003059 w1003075 w1003076 l1003078 l1003079; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003075 w1003076 l1003078 l1003079; omega
      have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003076 l1003079; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003080 := L6 (-1) (s 0 - q) (by clear * - hs1003077; omega) (by clear * - m6 hs1003077; omega)
      have l1003081 := L5 (-1) (s 0 - q - 1) (by clear * - m9 hlast hs1003051; omega) (by clear * - hs1003077; omega)
      have A1003082 := loc2t (s 0 + q)
      have w1003083 := Wc (s 0) (s 0 + q) (by ring)
      have w1003084 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1003085 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_2_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003082 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1003077; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003084 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003084 hR; omega); (next => clear * - j0 j3 j4 p3 p4 p5 g0 g3 g4 w1003049 w1003050 l1003052 l1003053 w1003076 l1003081 w1003083 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j5 j6 k6 p1 p2 p5 p6 g1 g5 w1002586 l1003039 w1003084 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1003083 w1003084 hR; omega); (next => clear * - hR; omega)
      clear A1003082
      rcases hs1003085 with hs1003085 | hs1003085 | hs1003085 | hs1003085 | hs1003085 | hs1003085
      ·
        have l1003086 := L0 (0) (s 0 + q) (by clear * - hs1003085; omega) (by clear * - hs1003085; omega)
        have l1003087 := L0 (0) (s 0 + q - 1) (by clear * - hs1003085; omega) (by clear * - hs1003085; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003084 l1003087; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003084 l1003087; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 k4 k6 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003076 l1003081 w1003084 l1003087; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003084 l1003087; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003084 l1003087; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003084 l1003087; omega
        have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 k4 k6 p4 p5 p6 p7 g5 g7 w1003056 l1003059 w1003084 l1003087; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003084 l1003087; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003076 l1003081; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003088 := L1 (0) (s 0 + q) (by clear * - hs1003085; omega) (by clear * - m1 hs1003085; omega)
        have l1003089 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs1003085; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003084 l1003089; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003084 l1003089; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 k4 k6 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003076 l1003081 w1003084 l1003089; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003084 l1003089; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003084 l1003089; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003084 l1003089; omega
        have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 k4 k6 p4 p5 p6 p7 g5 g7 w1003056 l1003059 w1003084 l1003089; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003084 l1003089; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003076 l1003081; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003090 := L3 (0) (s 0 + q) (by clear * - hs1003085; omega) (by clear * - m3 hs1003085; omega)
        have l1003091 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1003085; omega) (by clear * - hs1003085; omega)
        have e0 : v 0 = -1 := by clear * - j0 j4 p4 p5 g0 g4 w1003049 w1003050 l1003052 l1003053 w1003076 l1003081 w1003083 l1003090; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1003039 w1003075 l1003080; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 p1 p2 p3 p4 p5 g0 g1 g3 g4 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003075 w1003076 l1003080 l1003081 w1003083 l1003090; omega
        have e3 : v 3 = -1 := by clear * - j3 p3 g3 w1002585 l1003038 w1003056 l1003059; omega
        have e4 : v 4 = -1 := by clear * - j0 j4 k4 p4 p5 g4 w1003049 w1003050 l1003052 l1003053 w1003076 l1003081 w1003083 l1003090; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 j4 k6 p4 p5 g4 g6 w1003049 w1003050 l1003052 l1003053 w1003076 l1003081 w1003083 l1003090; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003056 l1003059 w1003075 l1003080 w1003083 l1003090; omega
        have e8 : v 8 = -1 := by clear * - j0 j4 k8 p4 p5 g4 g8 w1003049 w1003050 l1003052 l1003053 w1003076 l1003081 w1003083 l1003090; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003076 l1003081; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003092 := L3 (0) (s 0 + q) (by clear * - hs1003085; omega) (by clear * - hs1003085; omega)
        have l1003093 := L3 (0) (s 0 + q - 1) (by clear * - hs1003085; omega) (by clear * - hs1003085; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003083 w1003084 l1003092 l1003093; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003083 w1003084 l1003092 l1003093; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 p1 p2 p3 p4 p5 g0 g1 g3 g4 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003075 w1003076 l1003080 l1003081 w1003083 l1003092; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003083 w1003084 l1003092 l1003093; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003083 w1003084 l1003092 l1003093; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003083 w1003084 l1003092 l1003093; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003056 l1003059 w1003075 l1003080 w1003083 l1003092; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003083 w1003084 l1003092 l1003093; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003076 l1003081; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003094 := L4 (0) (s 0 + q) (by clear * - hs1003085; omega) (by clear * - m4 hs1003085; omega)
        have l1003095 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1003085; omega) (by clear * - hs1003085; omega)
        have A1003096 := loc2t (s 1 + q)
        have w1003097 := Wc (s 1) (s 1 + q) (by ring)
        have w1003098 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs1003099 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003096 (by clear * - m0 hs1003085; omega) (by clear * - m1 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003076 l1003081 w1003097 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003076 l1003081 w1003097 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
        clear A1003096
        rcases hs1003099 with hs1003099 | hs1003099 | hs1003099
        ·
          have l1003100 := L4 (0) (s 1 + q) (by clear * - hs1003099; omega) (by clear * - hs1003099; omega)
          have l1003101 := L4 (0) (s 1 + q - 1) (by clear * - hs1003099; omega) (by clear * - hs1003099; omega)
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p5 g0 g1 w1003049 w1003050 l1003052 l1003053 w1003076 l1003081 w1003097 l1003100; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1003039 w1003075 l1003080; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 p5 g1 g3 g4 w1002585 l1003038 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003076 l1003081 w1003097 l1003100; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p5 g1 g3 w1003049 w1003050 l1003052 l1003053 w1003076 l1003081 w1003097 l1003100; omega
          have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p5 g1 g4 w1003049 w1003050 l1003052 l1003053 w1003076 l1003081 w1003097 l1003100; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p5 g1 g6 w1003049 w1003050 l1003052 l1003053 w1003076 l1003081 w1003097 l1003100; omega
          have e7 : v 7 = 1 := by clear * - j0 j1 j4 j7 k4 p1 p4 p5 p7 g1 g7 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003075 w1003076 l1003080 l1003081 w1003097 l1003100; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p5 g1 g8 w1003049 w1003050 l1003052 l1003053 w1003076 l1003081 w1003097 l1003100; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003076 l1003081; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1003102 := L6 (0) (s 1 + q) (by clear * - hs1003099; omega) (by clear * - m1 hs1002587; omega)
          have l1003103 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs1003099; omega) (by clear * - hs1003099; omega)
          have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1003076 l1003081 w1003098 l1003103; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 p1 g1 w1003076 l1003081 w1003098 l1003103; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k4 p1 p2 p3 p4 p5 g1 g3 g4 g5 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003075 w1003076 l1003080 l1003081 w1003098 l1003103; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w1003076 l1003081 w1003098 l1003103; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p1 g4 w1003076 l1003081 w1003098 l1003103; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w1003076 l1003081 w1003098 l1003103; omega
          have e7 : v 7 = 1 := by clear * - j0 j4 j5 j7 k4 p1 p4 p5 p7 g5 g7 w1003056 l1003059 w1003075 w1003076 l1003080 l1003081 w1003098 l1003103; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1003076 l1003081 w1003098 l1003103; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003076 l1003081; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1003104 := L6 (0) (s 1 + q) (by clear * - hs1003099; omega) (by clear * - hs1003099; omega)
          have l1003105 := L6 (0) (s 1 + q - 1) (by clear * - hs1003099; omega) (by clear * - hs1003099; omega)
          have A1003106 := loc2t (s 6 + q)
          have w1003107 := Wc (s 6) (s 6 + q) (by ring)
          have w1003108 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
          have hs1003109 : s 6 + q = (s 0 + 1 * K) := by clear * - hs1003077; omega
          clear A1003106
          have l1003110 := L0 (1) (s 6 + q) (by clear * - hs1003077; omega) (by clear * - hq1 hs1003099; omega)
          have l1003111 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1003077; omega) (by clear * - hs1003109; omega)
          have A1003112 := loc2t (s 7 + q)
          have w1003113 := Wc (s 7) (s 7 + q) (by ring)
          have w1003114 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
          have hs1003115 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003112 (by clear * - m6 hs1003109; omega) (by clear * - hq1 hs1002587; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j3 p1 p3 g0 g1 g3 w1002585 l1003038 w1003084 l1003095 w1003113 hR; omega); (next => clear * - j0 j1 j3 p1 p3 g0 g1 g3 w1002585 l1003038 w1003084 l1003095 w1003113 hR; omega)
          clear A1003112
          have l1003116 := L0 (1) (s 7 + q) (by clear * - hs1003115; omega) (by clear * - hs1003115; omega)
          have l1003117 := L0 (1) (s 7 + q - 1) (by clear * - hs1003115; omega) (by clear * - hs1003115; omega)
          have e0 : v 0 = -1 := by clear * - j0 j3 p3 g0 g3 w1002585 l1003038 w1003084 l1003095 w1003113 l1003116; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1003039 w1003075 l1003080; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 k1 p1 p2 p3 p4 p5 g1 g3 g4 w1002585 l1003038 w1003049 w1003050 l1003052 l1003053 w1003076 l1003081 w1003113 l1003116; omega
          have e3 : v 3 = -1 := by clear * - j3 p3 g3 w1002585 l1003038 w1003056 l1003059; omega
          have e4 : v 4 = -1 := by clear * - j0 j3 k4 p3 g3 g4 w1002585 l1003038 w1003084 l1003095 w1003113 l1003116; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
          have e6 : v 6 = -1 := by clear * - j0 j3 k6 p3 g3 g6 w1002585 l1003038 w1003084 l1003095 w1003113 l1003116; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003075 l1003080 w1003113 l1003116; omega
          have e8 : v 8 = -1 := by clear * - j0 j3 k8 p3 g3 g8 w1002585 l1003038 w1003084 l1003095 w1003113 l1003116; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003076 l1003081; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003118 := L5 (0) (s 0 + q) (by clear * - hs1003085; omega) (by clear * - hs1003085; omega)
        have l1003119 := L5 (0) (s 0 + q - 1) (by clear * - hs1003085; omega) (by clear * - hs1003085; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003076 l1003081 w1003083 l1003118; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003076 l1003081 w1003083 l1003118; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k4 p1 p2 p3 p4 p5 g1 g3 g4 g5 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003075 w1003076 l1003080 l1003081 w1003083 l1003118; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003076 l1003081 w1003083 l1003118; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003076 l1003081 w1003083 l1003118; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003076 l1003081 w1003083 l1003118; omega
        have e7 : v 7 = 1 := by clear * - j0 j4 j5 j7 k4 p4 p5 p7 g5 g7 w1003056 l1003059 w1003075 w1003076 l1003080 l1003081 w1003083 l1003118; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003076 l1003081 w1003083 l1003118; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003076 l1003081; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003120 := L7 (-1) (s 0 - q) (by clear * - hs1003077; omega) (by clear * - hs1003077; omega)
      have l1003121 := L7 (-1) (s 0 - q - 1) (by clear * - hs1003077; omega) (by clear * - hs1003077; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w1003075 w1003076 l1003120 l1003121; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003075 w1003076 l1003120 l1003121; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g1 g3 w1002585 l1003038 w1003056 l1003059 w1003075 w1003076 l1003120 l1003121; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003075 w1003076 l1003120 l1003121; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003075 w1003076 l1003120 l1003121; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003075 w1003076 l1003120 l1003121; omega
      have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 k4 k6 p4 p5 p6 p7 g5 g7 w1003056 l1003059 w1003075 w1003076 l1003120 l1003121; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003075 w1003076 l1003120 l1003121; omega
      have e9 : v 9 = 1 := by clear * - j0 j4 j5 j9 k4 p4 p5 p9 p0 g5 g9 w1003049 l1003052 w1003056 l1003059 w1003075 w1003076 l1003120 l1003121; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003122 := L8 (-1) (s 0 - q) (by clear * - hs1003077; omega) (by clear * - m8 hs1003077; omega)
      have l1003123 := L7 (-1) (s 0 - q - 1) (by clear * - hs1003058 hs1003077; omega) (by clear * - hs1003077; omega)
      have A1003124 := loc2t (s 0 + q)
      have w1003125 := Wc (s 0) (s 0 + q) (by ring)
      have w1003126 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1003127 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003124 (by clear * - hA m4 m5 m6 hs1003058 hs1003065 hs1003077; omega) (by clear * - m0 m1 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j5 j6 k6 p1 p2 p5 p6 g1 g5 w1002586 l1003039 w1003126 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1003125 w1003126 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002586 l1003039 w1003126 hR; omega)
      clear A1003124
      rcases hs1003127 with hs1003127 | hs1003127
      ·
        have l1003128 := L5 (0) (s 0 + q) (by clear * - hs1003127; omega) (by clear * - hs1003127; omega)
        have l1003129 := L5 (0) (s 0 + q - 1) (by clear * - hs1003127; omega) (by clear * - hs1003127; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003125 w1003126 l1003128 l1003129; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003125 w1003126 l1003128 l1003129; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k1 k4 p1 p2 p3 p4 p5 g1 g3 g4 g5 w1002585 l1003038 w1003050 l1003053 w1003056 l1003059 w1003075 l1003122 w1003125 w1003126 l1003128 l1003129; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003125 w1003126 l1003128 l1003129; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003125 w1003126 l1003128 l1003129; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003125 w1003126 l1003128 l1003129; omega
        have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 k4 k6 p4 p5 p6 p7 g5 g7 w1003056 l1003059 w1003125 w1003126 l1003128 l1003129; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003125 w1003126 l1003128 l1003129; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003126 l1003129; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003130 := L6 (0) (s 0 + q) (by clear * - hs1003127; omega) (by clear * - m0 m1 hs1002587; omega)
        have l1003131 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1003127; omega) (by clear * - hs1003127; omega)
        have A1003132 := loc2t (s 1 + q)
        have w1003133 := Wc (s 1) (s 1 + q) (by ring)
        have w1003134 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs1003135 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 hs1002587 hs1003127; omega
        clear A1003132
        have l1003136 := L6 (0) (s 1 + q) (by clear * - hs1003135; omega) (by clear * - hs1003135; omega)
        have l1003137 := L6 (0) (s 1 + q - 1) (by clear * - hs1003135; omega) (by clear * - hs1003135; omega)
        have A1003138 := loc2t (s 6 + q)
        have w1003139 := Wc (s 6) (s 6 + q) (by ring)
        have w1003140 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        have hs1003141 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003138 (by clear * - m5 hs1003051; omega) (by clear * - hs1003058 hs1003077 hs1003135; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1003039 w1003139 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1003039 w1003139 hR; omega)
        clear A1003138
        have l1003142 := L8 (0) (s 6 + q) (by clear * - hs1003141; omega) (by clear * - hs1003141; omega)
        have l1003143 := L8 (0) (s 6 + q - 1) (by clear * - hs1003141; omega) (by clear * - hs1003141; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1002586 l1003039 w1003049 l1003052 w1003126 l1003131 w1003139 l1003142; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1003039 w1003125 l1003130; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k4 p1 p2 p3 p4 p5 g0 g1 g3 g5 w1002585 w1002586 l1003038 l1003039 w1003049 l1003052 w1003056 l1003059 w1003076 l1003123 w1003126 l1003131 w1003139 l1003142; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1002586 l1003039 w1003049 l1003052 w1003126 l1003131 w1003139 l1003142; omega
        have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 g1 g4 w1002586 l1003039 w1003049 l1003052 w1003126 l1003131 w1003139 l1003142; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1002586 l1003039 w1003049 l1003052 w1003126 l1003131 w1003139 l1003142; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j4 j5 j7 k4 p1 p2 p4 p5 p7 g1 g5 g7 w1002586 l1003039 w1003049 l1003052 w1003056 l1003059 w1003126 l1003131 w1003139 l1003142; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1002586 l1003039 w1003049 l1003052 w1003126 l1003131 w1003139 l1003142; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003126 l1003131; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003144 := L9 (-1) (s 0 - q) (by clear * - hs1003077; omega) (by clear * - hs1003077; omega)
      have l1003145 := L9 (-1) (s 0 - q - 1) (by clear * - hs1003077; omega) (by clear * - hs1003077; omega)
      have A1003146 := loc2t (s 0 + q)
      have w1003147 := Wc (s 0) (s 0 + q) (by ring)
      have w1003148 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1003149 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003146 (by clear * - hA hs1003051 hs1003077; omega) (by clear * - m0 m1 hs1002587; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002586 l1003039 w1003148 hR; omega)
      clear A1003146
      rcases hs1003149 with hs1003149 | hs1003149
      ·
        have l1003150 := L5 (0) (s 0 + q) (by clear * - hs1003149; omega) (by clear * - hs1003149; omega)
        have l1003151 := L5 (0) (s 0 + q - 1) (by clear * - hs1003149; omega) (by clear * - hs1003149; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1003075 l1003144; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1003075 l1003144; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k1 k4 p1 p2 p3 p4 p5 g1 g3 g4 g5 w1002585 l1003038 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003147 w1003148 l1003150 l1003151; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1003075 l1003144; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1003075 l1003144; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1003075 l1003144; omega
        have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 k4 k6 p4 p5 p6 p7 p0 g5 g7 w1003056 l1003059 w1003075 l1003144; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1003075 l1003144; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003148 l1003151; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003152 := L6 (0) (s 0 + q) (by clear * - hs1003149; omega) (by clear * - m0 m1 hs1002587; omega)
        have l1003153 := L5 (0) (s 0 + q - 1) (by clear * - hA hs1003051 hs1003077; omega) (by clear * - hs1003149; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1003075 l1003144; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1003075 l1003144; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 k4 k6 p1 p2 p3 p4 p5 p6 p0 g1 g3 g4 g5 g6 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003075 l1003144 w1003147 l1003152; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1003075 l1003144; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1003075 l1003144; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1003075 l1003144; omega
        have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 k4 k6 p4 p5 p6 p7 p0 g5 g7 w1003056 l1003059 w1003075 l1003144; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1003075 l1003144; omega
        have e9 : v 9 = 1 := by clear * - j6 j9 p6 p9 g6 g9 w1003049 l1003052 w1003075 l1003144 w1003147 l1003152; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
  ·
    have l1003154 := L8 (0) (s 4 + q) (by clear * - hs1003065; omega) (by clear * - hs1003065; omega)
    have l1003155 := L8 (0) (s 4 + q - 1) (by clear * - hs1003065; omega) (by clear * - hs1003065; omega)
    have A1003156 := loc2u (s 8 - q)
    have w1003157 := Wc (s 8 - q) (s 8) (by ring)
    have w1003158 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs1003159 : ((s 3 + 0 * K) < s 8 - q ∧ s 8 - q < (s 4 + 0 * K)) := by clear * - hs1003058 hs1003065; omega
    clear A1003156
    have l1003160 := L3 (0) (s 8 - q) (by clear * - hs1003058; omega) (by clear * - hs1003065; omega)
    have l1003161 := L3 (0) (s 8 - q - 1) (by clear * - hs1003058; omega) (by clear * - hs1003065; omega)
    have A1003162 := loc2u (s 9 - q)
    have w1003163 := Wc (s 9 - q) (s 9) (by ring)
    have w1003164 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs1003165 : ((s 5 + 0 * K) < s 9 - q ∧ s 9 - q < (s 6 + 0 * K)) ∨ s 9 - q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 9 - q ∧ s 9 - q < (s 8 + 0 * K)) := by have hR := rU_32_38 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003162 (by clear * - hs1003051; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1003039 w1003163 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1003039 w1003163 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j5 j6 k6 p1 p2 p6 p0 g1 g5 w1002586 l1003039 w1003050 l1003053 w1003163 hR; omega); (next => clear * - j0 j1 j5 j6 k6 p1 p2 p6 p0 g1 g5 w1002586 l1003039 w1003050 l1003053 w1003163 hR; omega)
    clear A1003162
    rcases hs1003165 with hs1003165 | hs1003165 | hs1003165
    ·
      have l1003166 := L5 (0) (s 9 - q) (by clear * - hs1003051; omega) (by clear * - hs1003165; omega)
      have l1003167 := L5 (0) (s 9 - q - 1) (by clear * - hs1003051; omega) (by clear * - hs1003165; omega)
      have A1003168 := loc2t (s 6 + q)
      have w1003169 := Wc (s 6) (s 6 + q) (by ring)
      have w1003170 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1003171 : s 6 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ s 6 + q = (s 1 + 1 * K) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003168 (by clear * - hs1003165; omega) (by clear * - hq1 m6 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1003039 w1003169 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p6 p0 g0 g1 w1003163 l1003166 w1003170 hR; omega)
      clear A1003168
      rcases hs1003171 with hs1003171 | hs1003171 | hs1003171
      ·
        have l1003172 := L0 (1) (s 6 + q) (by clear * - hs1003171; omega) (by clear * - m0 hs1003171; omega)
        have l1003173 := L9 (0) (s 6 + q - 1) (by clear * - hs1003165; omega) (by clear * - hs1003171; omega)
        have A1003174 := loc2t (s 0 + q)
        have w1003175 := Wc (s 0) (s 0 + q) (by ring)
        have w1003176 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
        have hs1003177 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_2_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003174 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1003171; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003176 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003176 hR; omega); (next => clear * - j0 j3 j4 p3 p4 p5 p0 g0 g3 g4 w1003049 w1003050 l1003052 l1003053 w1003163 l1003166 w1003175 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j5 j6 k6 p1 p2 p5 p6 g1 g5 w1002586 l1003039 w1003176 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1003175 w1003176 hR; omega); (next => clear * - hR; omega)
        clear A1003174
        rcases hs1003177 with hs1003177 | hs1003177 | hs1003177 | hs1003177 | hs1003177 | hs1003177
        ·
          have l1003178 := L0 (0) (s 0 + q) (by clear * - hs1003177; omega) (by clear * - hs1003177; omega)
          have l1003179 := L0 (0) (s 0 + q - 1) (by clear * - hs1003177; omega) (by clear * - hs1003177; omega)
          have e0 : v 0 = -1 := by clear * - j0 g0 w1003176 l1003179; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003176 l1003179; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 k6 p1 p2 p3 p4 p5 p6 p0 g0 g1 g3 g4 g5 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003166 w1003176 l1003179; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003176 l1003179; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003176 l1003179; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003176 l1003179; omega
          have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p4 p6 p7 g5 g7 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003176 l1003179; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003176 l1003179; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1003049 l1003052 w1003163 l1003166; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1003180 := L1 (0) (s 0 + q) (by clear * - hs1003177; omega) (by clear * - m1 hs1003177; omega)
          have l1003181 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs1003177; omega)
          have e0 : v 0 = -1 := by clear * - j0 g0 w1003176 l1003181; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003176 l1003181; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 k6 p1 p2 p3 p4 p5 p6 p0 g0 g1 g3 g4 g5 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003166 w1003176 l1003181; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003176 l1003181; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003176 l1003181; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003176 l1003181; omega
          have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p4 p6 p7 g5 g7 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003176 l1003181; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003176 l1003181; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1003049 l1003052 w1003163 l1003166; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1003182 := L3 (0) (s 0 + q) (by clear * - hs1003177; omega) (by clear * - hs1003058 hs1003065 hs1003177; omega)
          have l1003183 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1003177; omega) (by clear * - hs1003177; omega)
          have e0 : v 0 = -1 := by clear * - j0 j4 p4 p5 p0 g0 g4 w1003049 w1003050 l1003052 l1003053 w1003163 l1003166 w1003175 l1003182; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1003039 w1003169 l1003172; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w1002586 l1003039 w1003049 w1003050 l1003052 l1003053 w1003163 l1003166 w1003169 l1003172 w1003175 w1003176 l1003182 l1003183; omega
          have e3 : v 3 = -1 := by clear * - j3 p3 g3 w1002585 l1003038 w1003056 l1003059; omega
          have e4 : v 4 = -1 := by clear * - j4 p5 g4 w1003050 l1003053 w1003064 l1003155; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
          have e6 : v 6 = -1 := by clear * - j0 j4 k6 p4 p5 p0 g4 g6 w1003049 w1003050 l1003052 l1003053 w1003163 l1003166 w1003175 l1003182; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003056 l1003059 w1003169 l1003172 w1003175 l1003182; omega
          have e8 : v 8 = -1 := by clear * - j0 j4 k8 p4 p5 p0 g4 g8 w1003049 w1003050 l1003052 l1003053 w1003163 l1003166 w1003175 l1003182; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1003049 l1003052 w1003163 l1003166; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1003184 := L3 (0) (s 0 + q) (by clear * - hs1003177; omega) (by clear * - hs1003177; omega)
          have l1003185 := L3 (0) (s 0 + q - 1) (by clear * - hs1003177; omega) (by clear * - hs1003177; omega)
          have e0 : v 0 = -1 := by clear * - j0 g0 w1003175 w1003176 l1003184 l1003185; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003175 w1003176 l1003184 l1003185; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 k1 k3 p1 p2 p3 p4 p5 p0 g1 g3 g4 w1003049 w1003050 l1003052 l1003053 w1003163 l1003166 w1003175 l1003184; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003175 w1003176 l1003184 l1003185; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003175 w1003176 l1003184 l1003185; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003175 w1003176 l1003184 l1003185; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003056 l1003059 w1003169 l1003172 w1003175 l1003184; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003175 w1003176 l1003184 l1003185; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1003049 l1003052 w1003163 l1003166; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1003186 := L4 (0) (s 0 + q) (by clear * - hs1003177; omega) (by clear * - m4 hs1003177; omega)
          have l1003187 := L3 (0) (s 0 + q - 1) (by clear * - hs1003058 hs1003065 hs1003177; omega) (by clear * - hs1003177; omega)
          have A1003188 := loc2t (s 1 + q)
          have w1003189 := Wc (s 1) (s 1 + q) (by ring)
          have w1003190 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
          have hs1003191 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003188 (by clear * - m0 hs1003177; omega) (by clear * - m1 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003163 l1003166 w1003189 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003163 l1003166 w1003189 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
          clear A1003188
          rcases hs1003191 with hs1003191 | hs1003191 | hs1003191
          ·
            have l1003192 := L4 (0) (s 1 + q) (by clear * - hs1003191; omega) (by clear * - hs1003191; omega)
            have l1003193 := L4 (0) (s 1 + q - 1) (by clear * - hs1003191; omega) (by clear * - hs1003191; omega)
            have e0 : v 0 = -1 := by clear * - j0 j1 p1 p5 p0 g0 g1 w1003049 w1003050 l1003052 l1003053 w1003163 l1003166 w1003189 l1003192; omega
            have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1003039 w1003169 l1003172; omega
            have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p4 p5 g1 g3 w1003050 l1003053 w1003064 l1003155 w1003176 l1003187 w1003189 l1003192; omega
            have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p5 p0 g1 g3 w1003049 w1003050 l1003052 l1003053 w1003163 l1003166 w1003189 l1003192; omega
            have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p5 p0 g1 g4 w1003049 w1003050 l1003052 l1003053 w1003163 l1003166 w1003189 l1003192; omega
            have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
            have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p5 p0 g1 g6 w1003049 w1003050 l1003052 l1003053 w1003163 l1003166 w1003189 l1003192; omega
            have e7 : v 7 = 1 := by clear * - j1 j7 p1 p4 p5 p7 g1 g7 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003169 l1003172 w1003189 l1003192; omega
            have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p5 p0 g1 g8 w1003049 w1003050 l1003052 l1003053 w1003163 l1003166 w1003189 l1003192; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1003049 l1003052 w1003163 l1003166; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
          ·
            have l1003194 := L6 (0) (s 1 + q) (by clear * - hs1003191; omega) (by clear * - m1 hs1002587; omega)
            have l1003195 := L5 (0) (s 1 + q - 1) (by clear * - hs1003165 hs1003191; omega) (by clear * - hs1003191; omega)
            have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1003163 l1003166 w1003190 l1003195; omega
            have e1 : v 1 = -1 := by clear * - j0 k1 p1 p0 g1 w1003163 l1003166 w1003190 l1003195; omega
            have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j5 k1 p1 p2 p3 p4 g1 g3 g5 w1002585 l1003038 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003176 l1003187 w1003190 l1003195; omega
            have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w1003163 l1003166 w1003190 l1003195; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 p1 p0 g4 w1003163 l1003166 w1003190 l1003195; omega
            have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
            have e6 : v 6 = -1 := by clear * - j0 k6 p1 p0 g6 w1003163 l1003166 w1003190 l1003195; omega
            have e7 : v 7 = 1 := by clear * - j5 j7 p1 p4 p7 g5 g7 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003169 l1003172 w1003190 l1003195; omega
            have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1003163 l1003166 w1003190 l1003195; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1003049 l1003052 w1003163 l1003166; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
          ·
            have l1003196 := L6 (0) (s 1 + q) (by clear * - hs1003191; omega) (by clear * - hs1003191; omega)
            have l1003197 := L6 (0) (s 1 + q - 1) (by clear * - hs1003191; omega) (by clear * - hs1003191; omega)
            have A1003198 := loc2t (s 7 + q)
            have w1003199 := Wc (s 7) (s 7 + q) (by ring)
            have w1003200 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
            have hs1003201 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003198 (by clear * - m6 hs1003171; omega) (by clear * - hq1 hs1002587; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j3 p1 p3 g0 g1 g3 w1002585 l1003038 w1003176 l1003187 w1003199 hR; omega); (next => clear * - j0 j1 j3 p1 p3 g0 g1 g3 w1002585 l1003038 w1003176 l1003187 w1003199 hR; omega)
            clear A1003198
            have l1003202 := L0 (1) (s 7 + q) (by clear * - hs1003201; omega) (by clear * - hs1003201; omega)
            have l1003203 := L0 (1) (s 7 + q - 1) (by clear * - hs1003201; omega) (by clear * - hs1003201; omega)
            have e0 : v 0 = -1 := by clear * - j0 j3 p3 g0 g3 w1002585 l1003038 w1003176 l1003187 w1003199 l1003202; omega
            have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1003039 w1003169 l1003172; omega
            have e2 : v 2 = 2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 g1 g3 g4 w1002585 w1002586 l1003038 l1003039 w1003169 l1003172 w1003175 l1003186 w1003199 l1003202; omega
            have e3 : v 3 = -1 := by clear * - j3 p3 g3 w1002585 l1003038 w1003056 l1003059; omega
            have e4 : v 4 = -1 := by clear * - j0 j3 k4 p3 g3 g4 w1002585 l1003038 w1003176 l1003187 w1003199 l1003202; omega
            have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
            have e6 : v 6 = -1 := by clear * - j0 j3 k6 p3 g3 g6 w1002585 l1003038 w1003176 l1003187 w1003199 l1003202; omega
            have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003169 l1003172 w1003199 l1003202; omega
            have e8 : v 8 = -1 := by clear * - j0 j3 k8 p3 g3 g8 w1002585 l1003038 w1003176 l1003187 w1003199 l1003202; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1003049 l1003052 w1003163 l1003166; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1003204 := L5 (0) (s 0 + q) (by clear * - hs1003177; omega) (by clear * - hs1003177; omega)
          have l1003205 := L5 (0) (s 0 + q - 1) (by clear * - hs1003177; omega) (by clear * - hs1003177; omega)
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1003163 l1003166 w1003175 l1003204; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1003163 l1003166 w1003175 l1003204; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k1 p1 p2 p3 p4 p5 p0 g1 g3 g4 g5 w1002585 l1003038 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003166 w1003175 l1003204; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1003163 l1003166 w1003175 l1003204; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1003163 l1003166 w1003175 l1003204; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1003163 l1003166 w1003175 l1003204; omega
          have e7 : v 7 = 1 := by clear * - j5 j7 p4 p7 g5 g7 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003169 l1003172 w1003175 l1003204; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1003163 l1003166 w1003175 l1003204; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1003049 l1003052 w1003163 l1003166; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003206 := L0 (1) (s 6 + q) (by clear * - hs1003171; omega) (by clear * - hs1003171; omega)
        have l1003207 := L0 (1) (s 6 + q - 1) (by clear * - hs1003171; omega) (by clear * - hs1003171; omega)
        have e0 : v 0 = -1 := by clear * - j0 p6 p0 g0 w1003163 l1003166 w1003170 l1003207; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p6 p0 g1 w1003163 l1003166 w1003170 l1003207; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k1 p1 p2 p3 p4 p5 p6 p0 g1 g3 g4 g5 w1002585 l1003038 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003166 w1003170 l1003207; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p6 p0 g3 w1003163 l1003166 w1003170 l1003207; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p6 p0 g4 w1003163 l1003166 w1003170 l1003207; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p6 p0 g6 w1003163 l1003166 w1003170 l1003207; omega
        have e7 : v 7 = 1 := by clear * - j5 j7 p4 p6 p7 g5 g7 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003169 w1003170 l1003206 l1003207; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p6 p0 g8 w1003163 l1003166 w1003170 l1003207; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1003049 l1003052 w1003163 l1003166; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003208 := L1 (1) (s 6 + q) (by clear * - hs1003171; omega) (by clear * - hq1 m6 hs1002587; omega)
        have l1003209 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs1003171; omega) (by clear * - hs1003171; omega)
        have e0 : v 0 = -1 := by clear * - j0 p6 p0 g0 w1003163 l1003166 w1003170 l1003209; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p6 p0 g1 w1003163 l1003166 w1003170 l1003209; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k1 p1 p2 p3 p4 p5 p6 p0 g1 g3 g4 g5 w1002585 l1003038 w1003049 w1003050 l1003052 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003166 w1003170 l1003209; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p6 p0 g3 w1003163 l1003166 w1003170 l1003209; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p6 p0 g4 w1003163 l1003166 w1003170 l1003209; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p6 p0 g6 w1003163 l1003166 w1003170 l1003209; omega
        have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p4 p6 p7 p0 g5 g7 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003166 w1003170 l1003209; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p6 p0 g8 w1003163 l1003166 w1003170 l1003209; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 g9 w1003049 l1003052 w1003163 l1003166; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003210 := L7 (0) (s 9 - q) (by clear * - hs1003165; omega) (by clear * - hs1003058 hs1003165; omega)
      have l1003211 := L6 (0) (s 9 - q - 1) (by clear * - m6 hs1003165; omega) (by clear * - hs1003165; omega)
      have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p4 p9 p0 g0 g1 w1002586 l1003039 w1003056 l1003059 w1003064 l1003155 w1003163 w1003164 l1003210 l1003211; omega
      have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 p4 p9 p0 g1 w1002586 l1003039 w1003056 l1003059 w1003064 l1003155 w1003163 w1003164 l1003210 l1003211; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p4 p9 p0 g0 g1 g3 w1002585 w1002586 l1003038 l1003039 w1003056 l1003059 w1003064 l1003155 w1003163 w1003164 l1003210 l1003211; omega
      have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p4 p9 p0 g1 g3 w1002586 l1003039 w1003056 l1003059 w1003064 l1003155 w1003163 w1003164 l1003210 l1003211; omega
      have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 p4 p9 p0 g1 g4 w1002586 l1003039 w1003056 l1003059 w1003064 l1003155 w1003163 w1003164 l1003210 l1003211; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
      have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p4 p9 p0 g1 g6 w1002586 l1003039 w1003056 l1003059 w1003064 l1003155 w1003163 w1003164 l1003210 l1003211; omega
      have e7 : v 7 = 1 := by clear * - j7 p4 p7 p9 g7 w1003056 l1003059 w1003064 l1003155 w1003164 l1003211; omega
      have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p4 p9 p0 g1 g8 w1002586 l1003039 w1003056 l1003059 w1003064 l1003155 w1003163 w1003164 l1003210 l1003211; omega
      have e9 : v 9 = 1 := by clear * - j9 p4 p9 g9 w1003056 l1003059 w1003064 l1003155 w1003163 l1003210; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003212 := L7 (0) (s 9 - q) (by clear * - hs1003165; omega) (by clear * - hs1003165; omega)
      have l1003213 := L7 (0) (s 9 - q - 1) (by clear * - hs1003165; omega) (by clear * - hs1003165; omega)
      have A1003214 := loc2t (s 1 + q)
      have w1003215 := Wc (s 1) (s 1 + q) (by ring)
      have w1003216 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1003217 : s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003214 (by clear * - hA m0 m9 hlast hs1002587 hs1003065 hs1003165; omega) (by clear * - m1 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p0 g0 g1 w1002585 l1003038 w1003163 l1003212 w1003215 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003056 l1003059 w1003163 l1003212 w1003215 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003056 l1003059 w1003163 l1003212 w1003215 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j4 j5 k4 p1 p4 p5 p0 g1 g5 w1003056 l1003059 w1003163 l1003212 w1003215 hR; omega); (next => clear * - j0 j1 j4 j5 k4 p1 p4 p5 p0 g1 g5 w1003056 l1003059 w1003163 l1003212 w1003215 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1003214
      rcases hs1003217 with hs1003217 | hs1003217 | hs1003217 | hs1003217
      ·
        have l1003218 := L4 (0) (s 1 + q) (by clear * - hs1003217; omega) (by clear * - m4 hs1003217; omega)
        have l1003219 := L3 (0) (s 1 + q - 1) (by clear * - hs1003058 hs1003065 hs1003217; omega) (by clear * - hs1003217; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1003056 l1003059 w1003163 l1003212 w1003216 l1003219; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p1 p0 g1 w1003056 l1003059 w1003163 l1003212 w1003216 l1003219; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p4 p5 p0 g0 g1 g3 w1002585 l1003038 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003215 l1003218; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w1003056 l1003059 w1003163 l1003212 w1003216 l1003219; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p1 p0 g4 w1003056 l1003059 w1003163 l1003212 w1003216 l1003219; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p1 p0 g6 w1003056 l1003059 w1003163 l1003212 w1003216 l1003219; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j5 j6 j7 k6 p1 p4 p5 p6 p7 p0 g1 g5 g7 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003215 l1003218; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1003056 l1003059 w1003163 l1003212 w1003216 l1003219; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 g9 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003220 := L4 (0) (s 1 + q) (by clear * - hs1003217; omega) (by clear * - hs1003217; omega)
        have l1003221 := L4 (0) (s 1 + q - 1) (by clear * - hs1003217; omega) (by clear * - hs1003217; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p4 p5 p0 g0 g1 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003215 l1003220; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p4 p5 p0 g1 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003215 l1003220; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p4 p5 p0 g0 g1 g3 w1002585 l1003038 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003215 l1003220; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p4 p5 p0 g1 g3 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003215 l1003220; omega
        have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p4 p5 p0 g1 g4 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003215 l1003220; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p4 p5 p0 g1 g6 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003215 l1003220; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j5 j6 j7 k6 p1 p4 p5 p6 p7 p0 g1 g5 g7 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003215 l1003220; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p4 p5 p0 g1 g8 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003215 l1003220; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 g9 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003222 := L6 (0) (s 1 + q) (by clear * - hs1003217; omega) (by clear * - m1 hs1002587; omega)
        have l1003223 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs1003217; omega) (by clear * - hs1003217; omega)
        have e0 : v 0 = -1 := by clear * - j0 j5 p1 p4 p0 g0 g5 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003216 l1003223; omega
        have e1 : v 1 = -1 := by clear * - j0 j5 k1 p1 p4 p0 g1 g5 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003216 l1003223; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j5 k1 p1 p2 p3 p4 p0 g1 g3 g5 w1002585 l1003038 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003216 l1003223; omega
        have e3 : v 3 = -1 := by clear * - j3 p3 g3 w1002585 l1003038 w1003056 l1003059; omega
        have e4 : v 4 = -1 := by clear * - j4 p5 g4 w1003050 l1003053 w1003064 l1003155; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 j5 k6 p1 p4 p0 g5 g6 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003216 l1003223; omega
        have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p1 p4 p6 p7 p0 g5 g7 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003216 l1003223; omega
        have e8 : v 8 = -1 := by clear * - j0 j5 k8 p1 p4 p0 g5 g8 w1003050 l1003053 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003216 l1003223; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 g9 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003224 := L6 (0) (s 1 + q) (by clear * - hs1003217; omega) (by clear * - hs1003217; omega)
        have l1003225 := L6 (0) (s 1 + q - 1) (by clear * - hs1003217; omega) (by clear * - hs1003217; omega)
        have A1003226 := loc2t (s 6 + q)
        have w1003227 := Wc (s 6) (s 6 + q) (by ring)
        have w1003228 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        have hs1003229 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by clear * - m4 m5 m6 hs1003065 hs1003165; omega
        clear A1003226
        have l1003230 := L8 (0) (s 6 + q) (by clear * - hs1003229; omega) (by clear * - hs1003229; omega)
        have l1003231 := L8 (0) (s 6 + q - 1) (by clear * - hs1003229; omega) (by clear * - hs1003229; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 p4 p0 g0 g1 w1002586 l1003039 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003227 l1003230; omega
        have e1 : v 1 = -1 := by clear * - j1 p2 g1 w1002586 l1003039 w1003216 l1003225; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p4 p0 g0 g1 g3 w1002585 w1002586 l1003038 l1003039 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003227 l1003230; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 p4 p0 g1 g3 w1002586 l1003039 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003227 l1003230; omega
        have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 p4 p0 g1 g4 w1002586 l1003039 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003227 l1003230; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 p4 p0 g1 g6 w1002586 l1003039 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003227 l1003230; omega
        have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1003056 l1003059 w1003064 l1003155 w1003227 l1003230; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 p4 p0 g1 g8 w1002586 l1003039 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212 w1003227 l1003230; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 g9 w1003056 l1003059 w1003064 l1003155 w1003163 l1003212; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38

theorem sub1003054 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1002587 : s 2 + q = (s 7 + 0 * K))
    (hs1003044 : s 7 - q = (s 2 + 0 * K))
    (hs1003051 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1002585 := Wc (s 2) (s 2 + q) (by ring)
  have w1002586 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1003038 := L7 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m7 hs1002587; omega)
  have l1003039 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1003042 := Wc (s 7 - q) (s 7) (by ring)
  have w1003043 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1003045 := L2 (0) (s 7 - q) (by clear * - hs1002587; omega) (by clear * - m2 hs1002587; omega)
  have l1003046 := L1 (0) (s 7 - q - 1) (by clear * - m1 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1003049 := Wc (s 5) (s 5 + q) (by ring)
  have w1003050 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1003052 := L8 (0) (s 5 + q) (by clear * - hs1003051; omega) (by clear * - hs1003051; omega)
  have l1003053 := L8 (0) (s 5 + q - 1) (by clear * - hs1003051; omega) (by clear * - hs1003051; omega)
  have A1003055 := loc2t (s 3 + q)
  have w1003056 := Wc (s 3) (s 3 + q) (by ring)
  have w1003057 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1003058 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003055 (by clear * - m2 hs1002587; omega) (by clear * - m3 m4 hs1003051; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p4 p5 g3 g4 w1003050 l1003053 w1003057 hR; omega)
  clear A1003055
  rcases hs1003058 with hs1003058 | hs1003058
  ·
    have l1003059 := L7 (0) (s 3 + q) (by clear * - hs1003058; omega) (by clear * - hs1003058; omega)
    have l1003060 := L7 (0) (s 3 + q - 1) (by clear * - hs1003058; omega) (by clear * - hs1003058; omega)
    exact sub1003061 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1002587 hs1003044 hs1003051 hs1003058
  ·
    have l1003232 := L8 (0) (s 3 + q) (by clear * - hs1003058; omega) (by clear * - m3 m4 hs1003051; omega)
    have l1003233 := L7 (0) (s 3 + q - 1) (by clear * - m2 hs1002587; omega) (by clear * - hs1003058; omega)
    have A1003234 := loc2t (s 4 + q)
    have w1003235 := Wc (s 4) (s 4 + q) (by ring)
    have w1003236 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1003237 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - m3 m4 hs1003051 hs1003058; omega
    clear A1003234
    have l1003238 := L8 (0) (s 4 + q) (by clear * - hs1003237; omega) (by clear * - hs1003237; omega)
    have l1003239 := L8 (0) (s 4 + q - 1) (by clear * - hs1003237; omega) (by clear * - hs1003237; omega)
    have A1003240 := loc2u (s 8 - q)
    have w1003241 := Wc (s 8 - q) (s 8) (by ring)
    have w1003242 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs1003243 : s 8 - q = (s 3 + 0 * K) := by clear * - hs1003058; omega
    clear A1003240
    have l1003244 := L3 (0) (s 8 - q) (by clear * - hs1003058; omega) (by clear * - hs1003237; omega)
    have l1003245 := L2 (0) (s 8 - q - 1) (by clear * - m7 hs1002587; omega) (by clear * - hs1003058; omega)
    have A1003246 := loc2u (s 0 - q)
    have w1003247 := Wc (s 0 - q) (s 0) (by ring)
    have w1003248 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1003249 : ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) ∨ ((s 7 - 1 * K) < s 0 - q ∧ s 0 - q < (s 8 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 9 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003246 (by clear * - m9 hlast hs1003051; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002586 l1003039 w1003248 hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002586 l1003039 w1003248 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j5 j6 k6 p1 p2 p6 g1 g5 w1002586 l1003039 w1003050 l1003053 w1003248 hR; omega); (next => clear * - j0 j1 j5 j6 k6 p1 p2 p6 g1 g5 w1002586 l1003039 w1003050 l1003053 w1003248 hR; omega); (next => clear * - hR; omega)
    clear A1003246
    rcases hs1003249 with hs1003249 | hs1003249 | hs1003249 | hs1003249 | hs1003249
    ·
      have l1003250 := L5 (-1) (s 0 - q) (by clear * - hs1003249; omega) (by clear * - hs1003249; omega)
      have l1003251 := L5 (-1) (s 0 - q - 1) (by clear * - hs1003249; omega) (by clear * - hs1003249; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w1003247 w1003248 l1003250 l1003251; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003247 w1003248 l1003250 l1003251; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 p1 p2 p3 p4 p5 g1 g3 g4 g5 w1003049 w1003050 l1003052 l1003053 w1003056 l1003232 w1003247 w1003248 l1003250 l1003251; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003247 w1003248 l1003250 l1003251; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003247 w1003248 l1003250 l1003251; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003247 w1003248 l1003250 l1003251; omega
      have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p6 p7 p8 g5 g7 w1003050 l1003053 w1003247 w1003248 l1003250 l1003251; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003247 w1003248 l1003250 l1003251; omega
      have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003248 l1003251; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003252 := L6 (-1) (s 0 - q) (by clear * - hs1003249; omega) (by clear * - m6 hs1003249; omega)
      have l1003253 := L5 (-1) (s 0 - q - 1) (by clear * - m9 hlast hs1003051; omega) (by clear * - hs1003249; omega)
      have A1003254 := loc2t (s 0 + q)
      have w1003255 := Wc (s 0) (s 0 + q) (by ring)
      have w1003256 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1003257 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_2_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003254 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1003249; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003256 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003256 hR; omega); (next => clear * - j0 j3 j4 p3 p4 p5 g0 g3 g4 w1003049 w1003050 l1003052 l1003053 w1003248 l1003253 w1003255 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j5 j6 k6 p1 p2 p5 p6 g1 g5 w1002586 l1003039 w1003256 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1003255 w1003256 hR; omega); (next => clear * - hR; omega)
      clear A1003254
      rcases hs1003257 with hs1003257 | hs1003257 | hs1003257 | hs1003257 | hs1003257 | hs1003257
      ·
        have l1003258 := L0 (0) (s 0 + q) (by clear * - hs1003257; omega) (by clear * - hs1003257; omega)
        have l1003259 := L0 (0) (s 0 + q - 1) (by clear * - hs1003257; omega) (by clear * - hs1003257; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003256 l1003259; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003256 l1003259; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k6 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 g6 w1002586 l1003039 w1003049 w1003050 l1003052 l1003053 w1003056 l1003232 w1003247 l1003252 w1003256 l1003259; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003256 l1003259; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003256 l1003259; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003256 l1003259; omega
        have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p6 p7 p8 g5 g7 w1003050 l1003053 w1003256 l1003259; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003256 l1003259; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003248 l1003253; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003260 := L1 (0) (s 0 + q) (by clear * - hs1003257; omega) (by clear * - m1 hs1003257; omega)
        have l1003261 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs1003257; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003256 l1003261; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003256 l1003261; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k6 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 g6 w1002586 l1003039 w1003049 w1003050 l1003052 l1003053 w1003056 l1003232 w1003247 l1003252 w1003256 l1003261; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003256 l1003261; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003256 l1003261; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003256 l1003261; omega
        have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p6 p7 p8 g5 g7 w1003050 l1003053 w1003256 l1003261; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003256 l1003261; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003248 l1003253; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003262 := L3 (0) (s 0 + q) (by clear * - hs1003257; omega) (by clear * - m3 hs1003257; omega)
        have l1003263 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1003257; omega) (by clear * - hs1003257; omega)
        have e0 : v 0 = -1 := by clear * - j0 j4 p4 p5 g0 g4 w1003049 w1003050 l1003052 l1003053 w1003248 l1003253 w1003255 l1003262; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1003039 w1003247 l1003252; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 g1 g3 g4 w1002586 l1003039 w1003049 w1003050 l1003052 l1003053 w1003247 w1003248 l1003252 l1003253 w1003255 l1003262; omega
        have e3 : v 3 = -1 := by clear * - j0 j4 k3 p4 p5 g3 g4 w1003049 w1003050 l1003052 l1003053 w1003248 l1003253 w1003255 l1003262; omega
        have e4 : v 4 = -1 := by clear * - j4 p4 p5 g4 w1003050 l1003053 w1003056 l1003232; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 j4 k6 p4 p5 g4 g6 w1003049 w1003050 l1003052 l1003053 w1003248 l1003253 w1003255 l1003262; omega
        have e7 : v 7 = 1 := by clear * - j0 j4 j7 j8 k8 p4 p5 p7 p8 g4 g7 w1003049 w1003050 l1003052 l1003053 w1003247 w1003248 l1003252 l1003253 w1003255 l1003262; omega
        have e8 : v 8 = -1 := by clear * - j0 j4 k8 p4 p5 g4 g8 w1003049 w1003050 l1003052 l1003053 w1003248 l1003253 w1003255 l1003262; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003248 l1003253; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003264 := L3 (0) (s 0 + q) (by clear * - hs1003257; omega) (by clear * - hs1003257; omega)
        have l1003265 := L3 (0) (s 0 + q - 1) (by clear * - hs1003257; omega) (by clear * - hs1003257; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003255 w1003256 l1003264 l1003265; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003255 w1003256 l1003264 l1003265; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 g1 g3 g4 w1002586 l1003039 w1003049 w1003050 l1003052 l1003053 w1003247 w1003248 l1003252 l1003253 w1003255 l1003264; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003255 w1003256 l1003264 l1003265; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003255 w1003256 l1003264 l1003265; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003255 w1003256 l1003264 l1003265; omega
        have e7 : v 7 = 1 := by clear * - j0 j4 j7 j8 k8 p4 p5 p7 p8 g4 g7 w1003049 w1003050 l1003052 l1003053 w1003247 w1003248 l1003252 l1003253 w1003255 l1003264; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003255 w1003256 l1003264 l1003265; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003248 l1003253; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003266 := L4 (0) (s 0 + q) (by clear * - hs1003257; omega) (by clear * - m4 hs1003257; omega)
        have l1003267 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1003257; omega) (by clear * - hs1003257; omega)
        have A1003268 := loc2t (s 1 + q)
        have w1003269 := Wc (s 1) (s 1 + q) (by ring)
        have w1003270 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs1003271 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003268 (by clear * - m0 hs1003257; omega) (by clear * - m1 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003248 l1003253 w1003269 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003248 l1003253 w1003269 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
        clear A1003268
        rcases hs1003271 with hs1003271 | hs1003271 | hs1003271
        ·
          have l1003272 := L4 (0) (s 1 + q) (by clear * - hs1003271; omega) (by clear * - hs1003271; omega)
          have l1003273 := L4 (0) (s 1 + q - 1) (by clear * - hs1003271; omega) (by clear * - hs1003271; omega)
          have e0 : v 0 = -1 := by clear * - j0 j1 p1 p5 g0 g1 w1003049 w1003050 l1003052 l1003053 w1003248 l1003253 w1003269 l1003272; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1003039 w1003247 l1003252; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j8 k8 p1 p2 p3 p5 p8 g0 g1 g3 w1002585 l1003038 w1003049 w1003050 l1003052 l1003053 w1003248 l1003253 w1003256 l1003267 w1003269 l1003272; omega
          have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p5 g1 g3 w1003049 w1003050 l1003052 l1003053 w1003248 l1003253 w1003269 l1003272; omega
          have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p5 g1 g4 w1003049 w1003050 l1003052 l1003053 w1003248 l1003253 w1003269 l1003272; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p5 g1 g6 w1003049 w1003050 l1003052 l1003053 w1003248 l1003253 w1003269 l1003272; omega
          have e7 : v 7 = 1 := by clear * - j0 j1 j7 j8 k8 p1 p5 p7 p8 g1 g7 w1003049 w1003050 l1003052 l1003053 w1003247 w1003248 l1003252 l1003253 w1003269 l1003272; omega
          have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p5 g1 g8 w1003049 w1003050 l1003052 l1003053 w1003248 l1003253 w1003269 l1003272; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003248 l1003253; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1003274 := L6 (0) (s 1 + q) (by clear * - hs1003271; omega) (by clear * - m1 hs1002587; omega)
          have l1003275 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs1003271; omega) (by clear * - hs1003271; omega)
          have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1003248 l1003253 w1003270 l1003275; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 p1 g1 w1003248 l1003253 w1003270 l1003275; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j5 k3 p1 p2 p3 g1 g3 g5 w1002586 l1003039 w1003050 l1003053 w1003056 l1003232 w1003247 l1003252 w1003256 l1003267 w1003270 l1003275; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w1003248 l1003253 w1003270 l1003275; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p1 g4 w1003248 l1003253 w1003270 l1003275; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w1003248 l1003253 w1003270 l1003275; omega
          have e7 : v 7 = 1 := by clear * - j0 j5 j7 j8 k8 p1 p7 p8 g5 g7 w1003050 l1003053 w1003247 w1003248 l1003252 l1003253 w1003270 l1003275; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1003248 l1003253 w1003270 l1003275; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003248 l1003253; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1003276 := L6 (0) (s 1 + q) (by clear * - hs1003271; omega) (by clear * - hs1003271; omega)
          have l1003277 := L6 (0) (s 1 + q - 1) (by clear * - hs1003271; omega) (by clear * - hs1003271; omega)
          have A1003278 := loc2t (s 6 + q)
          have w1003279 := Wc (s 6) (s 6 + q) (by ring)
          have w1003280 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
          have hs1003281 : s 6 + q = (s 0 + 1 * K) := by clear * - hs1003249; omega
          clear A1003278
          have l1003282 := L0 (1) (s 6 + q) (by clear * - hs1003249; omega) (by clear * - hq1 hs1003271; omega)
          have l1003283 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1003249; omega) (by clear * - hs1003249; omega)
          have A1003284 := loc2t (s 7 + q)
          have w1003285 := Wc (s 7) (s 7 + q) (by ring)
          have w1003286 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
          have hs1003287 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003284 (by clear * - m6 hs1003249; omega) (by clear * - hq1 hs1002587; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j3 p1 p3 g0 g1 g3 w1002585 l1003038 w1003256 l1003267 w1003285 hR; omega); (next => clear * - j0 j1 j3 p1 p3 g0 g1 g3 w1002585 l1003038 w1003256 l1003267 w1003285 hR; omega)
          clear A1003284
          have l1003288 := L0 (1) (s 7 + q) (by clear * - hs1003287; omega) (by clear * - hs1003287; omega)
          have l1003289 := L0 (1) (s 7 + q - 1) (by clear * - hs1003287; omega) (by clear * - hs1003287; omega)
          have e0 : v 0 = -1 := by clear * - j0 j3 p3 g0 g3 w1002585 l1003038 w1003256 l1003267 w1003285 l1003288; omega
          have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1003039 w1003247 l1003252; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 k1 p1 p2 p3 p4 p5 g1 g3 g4 w1002585 l1003038 w1003049 w1003050 l1003052 l1003053 w1003248 l1003253 w1003285 l1003288; omega
          have e3 : v 3 = -1 := by clear * - j0 j3 k3 p3 g3 w1002585 l1003038 w1003256 l1003267 w1003285 l1003288; omega
          have e4 : v 4 = -1 := by clear * - j0 j3 k4 p3 g3 g4 w1002585 l1003038 w1003256 l1003267 w1003285 l1003288; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
          have e6 : v 6 = -1 := by clear * - j0 j3 k6 p3 g3 g6 w1002585 l1003038 w1003256 l1003267 w1003285 l1003288; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003247 l1003252 w1003285 l1003288; omega
          have e8 : v 8 = -1 := by clear * - j0 j3 k8 p3 g3 g8 w1002585 l1003038 w1003256 l1003267 w1003285 l1003288; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003248 l1003253; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003290 := L5 (0) (s 0 + q) (by clear * - hs1003257; omega) (by clear * - hs1003257; omega)
        have l1003291 := L5 (0) (s 0 + q - 1) (by clear * - hs1003257; omega) (by clear * - hs1003257; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003248 l1003253 w1003255 l1003290; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003248 l1003253 w1003255 l1003290; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j8 k8 p1 p2 p3 p4 p5 p8 g1 g3 g4 g5 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003052 l1003053 w1003247 w1003248 l1003252 l1003253 w1003255 l1003290; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003248 l1003253 w1003255 l1003290; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003248 l1003253 w1003255 l1003290; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003248 l1003253 w1003255 l1003290; omega
        have e7 : v 7 = 1 := by clear * - j0 j5 j7 j8 k8 p7 p8 g5 g7 w1003050 l1003053 w1003247 w1003248 l1003252 l1003253 w1003255 l1003290; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003248 l1003253 w1003255 l1003290; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003248 l1003253; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003292 := L7 (-1) (s 0 - q) (by clear * - hs1003249; omega) (by clear * - hs1003249; omega)
      have l1003293 := L7 (-1) (s 0 - q - 1) (by clear * - hs1003249; omega) (by clear * - hs1003249; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w1003247 w1003248 l1003292 l1003293; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003247 w1003248 l1003292 l1003293; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j8 k1 k8 p1 p2 p3 p4 p5 p8 g1 g3 g4 w1002585 l1003038 w1003050 l1003053 w1003247 w1003248 l1003292 l1003293; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003247 w1003248 l1003292 l1003293; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003247 w1003248 l1003292 l1003293; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003247 w1003248 l1003292 l1003293; omega
      have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p6 p7 p8 g5 g7 w1003050 l1003053 w1003247 w1003248 l1003292 l1003293; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003247 w1003248 l1003292 l1003293; omega
      have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1003247 w1003248 l1003292 l1003293; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003294 := L8 (-1) (s 0 - q) (by clear * - hs1003249; omega) (by clear * - hs1003237 hs1003249; omega)
      have l1003295 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1003249; omega) (by clear * - hs1003249; omega)
      have A1003296 := loc2t (s 6 + q)
      have w1003297 := Wc (s 6) (s 6 + q) (by ring)
      have w1003298 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1003299 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003296 (by clear * - m4 m5 hs1003237; omega) (by clear * - m6 m7 hs1003249; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1003039 w1003297 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1003039 w1003297 hR; omega)
      clear A1003296
      have l1003300 := L8 (0) (s 6 + q) (by clear * - hs1003299; omega) (by clear * - hs1003299; omega)
      have l1003301 := L8 (0) (s 6 + q - 1) (by clear * - hs1003299; omega) (by clear * - hs1003299; omega)
      have A1003302 := loc2t (s 0 + q)
      have w1003303 := Wc (s 0) (s 0 + q) (by ring)
      have w1003304 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1003305 : ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003302 (by clear * - hA m9 hlast hs1003058 hs1003249 hs1003299; omega) (by clear * - m0 m1 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j4 p1 p2 p4 g0 g1 g4 w1002586 l1003039 w1003056 l1003232 w1003297 l1003300 w1003304 hR; omega); (next => clear * - j0 j1 j4 p1 p2 p4 g0 g1 g4 w1002586 l1003039 w1003056 l1003232 w1003297 l1003300 w1003304 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002586 l1003039 w1003304 hR; omega)
      clear A1003302
      rcases hs1003305 with hs1003305 | hs1003305 | hs1003305 | hs1003305
      ·
        have l1003306 := L3 (0) (s 0 + q) (by clear * - hs1003305; omega) (by clear * - hs1003305; omega)
        have l1003307 := L3 (0) (s 0 + q - 1) (by clear * - hs1003305; omega) (by clear * - hs1003305; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003303 w1003304 l1003306 l1003307; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003303 w1003304 l1003306 l1003307; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j8 k8 p1 p2 p3 p8 g0 g1 g3 w1002585 w1002586 l1003038 l1003039 w1003056 l1003232 w1003297 l1003300 w1003304 l1003307; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003303 w1003304 l1003306 l1003307; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003303 w1003304 l1003306 l1003307; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003303 w1003304 l1003306 l1003307; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j7 j8 k8 p1 p2 p7 p8 g1 g7 w1002586 l1003039 w1003056 l1003232 w1003297 l1003300 w1003304 l1003307; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003303 w1003304 l1003306 l1003307; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003056 l1003232 w1003304 l1003307; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003308 := L4 (0) (s 0 + q) (by clear * - hs1003305; omega) (by clear * - m4 hs1003305; omega)
        have l1003309 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1003305; omega) (by clear * - hs1003305; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1002586 l1003039 w1003056 l1003232 w1003297 l1003300 w1003304 l1003309; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 g1 w1002586 l1003039 w1003056 l1003232 w1003297 l1003300 w1003304 l1003309; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j8 k8 p1 p2 p3 p8 g0 g1 g3 w1002585 w1002586 l1003038 l1003039 w1003056 l1003232 w1003297 l1003300 w1003304 l1003309; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1002586 l1003039 w1003056 l1003232 w1003297 l1003300 w1003304 l1003309; omega
        have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 g1 g4 w1002586 l1003039 w1003056 l1003232 w1003297 l1003300 w1003304 l1003309; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1002586 l1003039 w1003056 l1003232 w1003297 l1003300 w1003304 l1003309; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j7 j8 k8 p1 p2 p7 p8 g1 g7 w1002586 l1003039 w1003056 l1003232 w1003297 l1003300 w1003304 l1003309; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1002586 l1003039 w1003056 l1003232 w1003297 l1003300 w1003304 l1003309; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003056 l1003232 w1003304 l1003309; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003310 := L5 (0) (s 0 + q) (by clear * - hs1003305; omega) (by clear * - hs1003305; omega)
        have l1003311 := L5 (0) (s 0 + q - 1) (by clear * - hs1003305; omega) (by clear * - hs1003305; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003303 w1003304 l1003310 l1003311; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003303 w1003304 l1003310 l1003311; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j8 k8 p1 p2 p3 p4 p5 p8 g1 g3 g4 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003052 l1003053 w1003297 l1003300 w1003304 l1003311; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003303 w1003304 l1003310 l1003311; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003303 w1003304 l1003310 l1003311; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003303 w1003304 l1003310 l1003311; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j7 j8 k8 p1 p2 p7 p8 g1 g7 w1002586 l1003039 w1003049 l1003052 w1003297 l1003300 w1003304 l1003311; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003303 w1003304 l1003310 l1003311; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003304 l1003311; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003312 := L6 (0) (s 0 + q) (by clear * - hs1003305; omega) (by clear * - m0 m1 hs1002587; omega)
        have l1003313 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1003305; omega) (by clear * - hs1003305; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p2 g0 g1 w1002586 l1003039 w1003049 l1003052 w1003297 l1003300 w1003304 l1003313; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p2 g1 w1002586 l1003039 w1003049 l1003052 w1003297 l1003300 w1003304 l1003313; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j8 k8 p1 p2 p3 p4 p5 p8 g1 g3 g4 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003052 l1003053 w1003297 l1003300 w1003304 l1003313; omega
        have e3 : v 3 = -1 := by clear * - j0 j1 k3 p1 p2 g1 g3 w1002586 l1003039 w1003049 l1003052 w1003297 l1003300 w1003304 l1003313; omega
        have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p2 g1 g4 w1002586 l1003039 w1003049 l1003052 w1003297 l1003300 w1003304 l1003313; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 k6 p1 p2 g1 g6 w1002586 l1003039 w1003049 l1003052 w1003297 l1003300 w1003304 l1003313; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j7 j8 k8 p1 p2 p7 p8 g1 g7 w1002586 l1003039 w1003049 l1003052 w1003297 l1003300 w1003304 l1003313; omega
        have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p2 g1 g8 w1002586 l1003039 w1003049 l1003052 w1003297 l1003300 w1003304 l1003313; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003304 l1003313; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003314 := L9 (-1) (s 0 - q) (by clear * - hs1003249; omega) (by clear * - hs1003249; omega)
      have l1003315 := L9 (-1) (s 0 - q - 1) (by clear * - hs1003249; omega) (by clear * - hs1003249; omega)
      have A1003316 := loc2t (s 0 + q)
      have w1003317 := Wc (s 0) (s 0 + q) (by ring)
      have w1003318 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1003319 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003316 (by clear * - hA hs1003051 hs1003249; omega) (by clear * - m0 m1 hs1002587; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002586 l1003039 w1003318 hR; omega)
      clear A1003316
      rcases hs1003319 with hs1003319 | hs1003319
      ·
        have l1003320 := L5 (0) (s 0 + q) (by clear * - hs1003319; omega) (by clear * - hs1003319; omega)
        have l1003321 := L5 (0) (s 0 + q - 1) (by clear * - hs1003319; omega) (by clear * - hs1003319; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1003247 l1003314; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1003247 l1003314; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k1 k3 p1 p2 p3 p4 p5 g1 g3 g4 g5 w1003049 w1003050 l1003052 l1003053 w1003056 l1003232 w1003317 w1003318 l1003320 l1003321; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1003247 l1003314; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1003247 l1003314; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1003247 l1003314; omega
        have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p6 p7 p8 p0 g5 g7 w1003050 l1003053 w1003247 l1003314; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1003247 l1003314; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1003049 l1003052 w1003318 l1003321; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003322 := L6 (0) (s 0 + q) (by clear * - hs1003319; omega) (by clear * - m0 m1 hs1002587; omega)
        have l1003323 := L5 (0) (s 0 + q - 1) (by clear * - hA hs1003051 hs1003249; omega) (by clear * - hs1003319; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1003247 l1003314; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1003247 l1003314; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k6 p1 p2 p3 p4 p5 p6 p0 g1 g3 g4 g5 g6 w1002586 l1003039 w1003049 w1003050 l1003052 l1003053 w1003056 l1003232 w1003247 l1003314 w1003317 l1003322; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1003247 l1003314; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1003247 l1003314; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003052 l1003053; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1003247 l1003314; omega
        have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p6 p7 p8 p0 g5 g7 w1003050 l1003053 w1003247 l1003314; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1003247 l1003314; omega
        have e9 : v 9 = 1 := by clear * - j6 j9 p6 p9 g6 g9 w1003049 l1003052 w1003247 l1003314 w1003317 l1003322; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38

theorem sub1003047 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1002587 : s 2 + q = (s 7 + 0 * K))
    (hs1003044 : s 7 - q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1002585 := Wc (s 2) (s 2 + q) (by ring)
  have w1002586 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1003038 := L7 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m7 hs1002587; omega)
  have l1003039 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1002587; omega) (by clear * - hs1002587; omega)
  have w1003042 := Wc (s 7 - q) (s 7) (by ring)
  have w1003043 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1003045 := L2 (0) (s 7 - q) (by clear * - hs1002587; omega) (by clear * - m2 hs1002587; omega)
  have l1003046 := L1 (0) (s 7 - q - 1) (by clear * - m1 hs1002587; omega) (by clear * - hs1002587; omega)
  have A1003048 := loc2t (s 5 + q)
  have w1003049 := Wc (s 5) (s 5 + q) (by ring)
  have w1003050 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs1003051 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003048 (by clear * - m2 m3 m4 hs1002587; omega) (by clear * - hq1 m5 m6 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002585 l1003038 w1003050 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002585 l1003038 w1003050 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j5 j6 k6 p1 p2 p6 p0 g1 g5 w1002586 l1003039 w1003050 hR; omega); (next => clear * - j0 j5 p0 g0 g5 w1003049 w1003050 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p1 g1 g5 w1003049 w1003050 hR; omega); (next => clear * - hR; omega)
  clear A1003048
  rcases hs1003051 with hs1003051 | hs1003051 | hs1003051 | hs1003051
  ·
    have l1003052 := L8 (0) (s 5 + q) (by clear * - hs1003051; omega) (by clear * - hs1003051; omega)
    have l1003053 := L8 (0) (s 5 + q - 1) (by clear * - hs1003051; omega) (by clear * - hs1003051; omega)
    exact sub1003054 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1002587 hs1003044 hs1003051
  ·
    have l1003324 := L9 (0) (s 5 + q) (by clear * - hs1003051; omega) (by clear * - m9 hlast hs1003051; omega)
    have l1003325 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs1003051; omega) (by clear * - hs1003051; omega)
    have A1003326 := loc2t (s 6 + q)
    have w1003327 := Wc (s 6) (s 6 + q) (by ring)
    have w1003328 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1003329 : s 6 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ s 6 + q = (s 1 + 1 * K) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003326 (by clear * - m5 hs1003051; omega) (by clear * - hq1 m6 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1003039 w1003327 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p6 p0 g0 g1 w1003049 l1003324 w1003328 hR; omega)
    clear A1003326
    rcases hs1003329 with hs1003329 | hs1003329 | hs1003329
    ·
      have l1003330 := L0 (1) (s 6 + q) (by clear * - hs1003329; omega) (by clear * - m0 hs1003329; omega)
      have l1003331 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1003329; omega) (by clear * - hs1003329; omega)
      have A1003332 := loc2t (s 7 + q)
      have w1003333 := Wc (s 7) (s 7 + q) (by ring)
      have w1003334 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1003335 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003332 (by clear * - m6 hs1003329; omega) (by clear * - hq1 hs1002587; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1003327 l1003330 w1003333 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1003327 l1003330 w1003333 hR; omega)
      clear A1003332
      have l1003336 := L0 (1) (s 7 + q) (by clear * - hs1003335; omega) (by clear * - hs1003335; omega)
      have l1003337 := L0 (1) (s 7 + q - 1) (by clear * - hs1003335; omega) (by clear * - hs1003335; omega)
      have A1003338 := loc2t (s 0 + q)
      have w1003339 := Wc (s 0) (s 0 + q) (by ring)
      have w1003340 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1003341 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_2_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003338 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1003329; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003340 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003340 hR; omega); (next => clear * - j0 j3 j4 j7 j8 k8 p3 p4 p5 p7 p8 g3 g4 g7 w1003050 l1003325 w1003327 l1003330 w1003339 w1003340 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 p3 p4 g0 g3 g4 w1002585 l1003038 w1003333 l1003336 w1003340 hR; omega); (next => clear * - j0 j3 j4 p3 p4 g0 g3 g4 w1002585 l1003038 w1003333 l1003336 w1003340 hR; omega); (next => clear * - hR; omega)
      clear A1003338
      rcases hs1003341 with hs1003341 | hs1003341 | hs1003341 | hs1003341 | hs1003341 | hs1003341
      ·
        have l1003342 := L0 (0) (s 0 + q) (by clear * - hs1003341; omega) (by clear * - hs1003341; omega)
        have l1003343 := L0 (0) (s 0 + q - 1) (by clear * - hs1003341; omega) (by clear * - hs1003341; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003340 l1003343; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003340 l1003343; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j7 j8 k8 p1 p2 p3 p4 p5 p7 p8 g1 g3 g4 g7 w1002585 w1002586 l1003038 l1003039 w1003050 l1003325 w1003327 l1003330 w1003333 l1003336 w1003340 l1003343; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003340 l1003343; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003340 l1003343; omega
        have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p6 p7 p8 g5 g7 w1003050 l1003325 w1003340 l1003343; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003340 l1003343; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003327 l1003330 w1003333 l1003336; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003340 l1003343; omega
        have e9 : v 9 = 1 := by clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1003327 l1003330 w1003340 l1003343; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003344 := L1 (0) (s 0 + q) (by clear * - hs1003341; omega) (by clear * - m1 hs1003341; omega)
        have l1003345 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs1003341; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003340 l1003345; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003340 l1003345; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j7 j8 k8 p1 p2 p3 p4 p5 p7 p8 g1 g3 g4 g7 w1002585 w1002586 l1003038 l1003039 w1003050 l1003325 w1003327 l1003330 w1003333 l1003336 w1003340 l1003345; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003340 l1003345; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003340 l1003345; omega
        have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p6 p7 p8 g5 g7 w1003050 l1003325 w1003340 l1003345; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003340 l1003345; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003327 l1003330 w1003333 l1003336; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003340 l1003345; omega
        have e9 : v 9 = 1 := by clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1003327 l1003330 w1003340 l1003345; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003346 := L3 (0) (s 0 + q) (by clear * - hs1003341; omega) (by clear * - m3 hs1003341; omega)
        have l1003347 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1003341; omega) (by clear * - hs1003341; omega)
        have A1003348 := loc2t (s 9 + q)
        have w1003349 := Wc (s 9) (s 9 + q) (by ring)
        have w1003350 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
        have hs1003351 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) ∨ s 9 + q = (s 2 + 1 * K) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003348 (by clear * - m7 m8 hs1003335; omega) (by clear * - m9 hlast hs1003341; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003349 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003349 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 p3 p4 p5 p9 g3 g4 w1003050 l1003325 w1003350 hR; omega)
        clear A1003348
        rcases hs1003351 with hs1003351 | hs1003351
        ·
          have l1003352 := L0 (1) (s 9 + q) (by clear * - hs1003351; omega) (by clear * - hs1003351; omega)
          have l1003353 := L0 (1) (s 9 + q - 1) (by clear * - hs1003351; omega) (by clear * - hs1003351; omega)
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1003349 l1003352; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1003349 l1003352; omega
          have e2 : v 2 = 2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 p5 p9 g1 g3 g4 w1002585 w1002586 l1003038 l1003039 w1003050 l1003325 w1003327 l1003330 w1003333 l1003336 w1003350 l1003353; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1003349 l1003352; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1003349 l1003352; omega
          have e5 : v 5 = 1 := by clear * - j0 j1 j5 j6 k6 p1 p2 p6 p9 p0 g1 g5 w1002586 l1003039 w1003050 l1003325 w1003349 w1003350 l1003352 l1003353; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1003349 l1003352; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003327 l1003330 w1003333 l1003336; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1003349 l1003352; omega
          have e9 : v 9 = 1 := by clear * - j9 g9 w1003349 w1003350 l1003352 l1003353; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1003354 := L2 (1) (s 9 + q) (by clear * - hs1003351; omega) (by clear * - m9 hlast hs1003341; omega)
          have l1003355 := L1 (1) (s 9 + q - 1) (by clear * - m1 hs1003351; omega) (by clear * - hs1003351; omega)
          have A1003356 := loc2t (s 1 + q)
          have w1003357 := Wc (s 1) (s 1 + q) (by ring)
          have w1003358 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
          have hs1003359 : s 1 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_11_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003356 (by clear * - hA hs1002587 hs1003051 hs1003335 hs1003351; omega) (by clear * - m1 hs1002587; omega); rcases hR with hR | hR | hR | hR; (next => clear * - j0 j1 p1 p0 g0 g1 w1003049 l1003324 w1003357 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003049 l1003324 w1003357 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
          clear A1003356
          rcases hs1003359 with hs1003359 | hs1003359
          ·
            have l1003360 := L6 (0) (s 1 + q) (by clear * - hs1003359; omega) (by clear * - m1 hs1002587; omega)
            have l1003361 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs1003359; omega) (by clear * - hs1003359; omega)
            have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1003049 l1003324 w1003358 l1003361; omega
            have e1 : v 1 = -1 := by clear * - j0 k1 p1 p0 g1 w1003049 l1003324 w1003358 l1003361; omega
            have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j7 j8 k8 p1 p2 p3 p4 p5 p7 p8 p0 g1 g3 g4 g7 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003324 l1003325 w1003327 l1003330 w1003333 l1003336 w1003358 l1003361; omega
            have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w1003049 l1003324 w1003358 l1003361; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 p1 p0 g4 w1003049 l1003324 w1003358 l1003361; omega
            have e5 : v 5 = 1 := by clear * - j0 j5 j7 j8 k8 p1 p7 p8 p0 g5 g7 w1003049 w1003050 l1003324 l1003325 w1003327 l1003330 w1003358 l1003361; omega
            have e6 : v 6 = -1 := by clear * - j0 k6 p1 p0 g6 w1003049 l1003324 w1003358 l1003361; omega
            have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003327 l1003330 w1003333 l1003336; omega
            have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1003049 l1003324 w1003358 l1003361; omega
            have e9 : v 9 = 1 := by clear * - j0 j7 j8 j9 k8 p1 p7 p8 p9 p0 g7 g9 w1003049 l1003324 w1003327 l1003330 w1003358 l1003361; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
          ·
            have l1003362 := L6 (0) (s 1 + q) (by clear * - hs1003359; omega) (by clear * - hs1003359; omega)
            have l1003363 := L6 (0) (s 1 + q - 1) (by clear * - hs1003359; omega) (by clear * - hs1003359; omega)
            have A1003364 := loc2u (s 0 - q)
            have w1003365 := Wc (s 0 - q) (s 0) (by ring)
            have w1003366 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
            have hs1003367 : s 0 - q = (s 6 - 1 * K) := by clear * - hs1003329; omega
            clear A1003364
            have l1003368 := L6 (-1) (s 0 - q) (by clear * - hs1003329; omega) (by clear * - hs1003335; omega)
            have l1003369 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1003329; omega) (by clear * - hs1003329; omega)
            have A1003370 := loc2u (s 2 - q)
            have w1003371 := Wc (s 2 - q) (s 2) (by ring)
            have w1003372 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
            have hs1003373 : s 2 - q = (s 9 - 1 * K) := by clear * - hs1003351; omega
            clear A1003370
            have l1003374 := L9 (-1) (s 2 - q) (by clear * - hs1003373; omega) (by clear * - m2 hs1003341; omega)
            have l1003375 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hs1003373; omega) (by clear * - hs1003351; omega)
            have A1003376 := loc2u (s 3 - q)
            have w1003377 := Wc (s 3 - q) (s 3) (by ring)
            have w1003378 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
            have hs1003379 : s 3 - q = (s 0 + 0 * K) := by clear * - hs1003341; omega
            clear A1003376
            have l1003380 := L0 (0) (s 3 - q) (by clear * - hs1003341; omega) (by clear * - m3 m4 m5 hs1003359; omega)
            have l1003381 := L9 (-1) (s 3 - q - 1) (by clear * - m2 hs1003373; omega) (by clear * - hs1003341; omega)
            have A1003382 := loc2u (s 4 - q)
            have w1003383 := Wc (s 4 - q) (s 4) (by ring)
            have w1003384 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
            have hs1003385 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by clear * - m3 m4 m5 hs1003341 hs1003359; omega
            clear A1003382
            have l1003386 := L0 (0) (s 4 - q) (by clear * - hs1003385; omega) (by clear * - hs1003385; omega)
            have l1003387 := L0 (0) (s 4 - q - 1) (by clear * - hs1003385; omega) (by clear * - hs1003385; omega)
            have A1003388 := loc2u (s 5 - q)
            have w1003389 := Wc (s 5 - q) (s 5) (by ring)
            have w1003390 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
            have hs1003391 : ((s 0 + 0 * K) < s 5 - q ∧ s 5 - q < (s 1 + 0 * K)) := by clear * - m3 m4 m5 hs1003341 hs1003359; omega
            clear A1003388
            have l1003392 := L0 (0) (s 5 - q) (by clear * - hs1003391; omega) (by clear * - hs1003391; omega)
            have l1003393 := L0 (0) (s 5 - q - 1) (by clear * - hs1003391; omega) (by clear * - hs1003391; omega)
            have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1003049 l1003324 w1003389 l1003392; omega
            have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1003049 l1003324 w1003389 l1003392; omega
            have e2 : v 2 = 2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 g1 g3 g4 w1002585 w1002586 l1003038 l1003039 w1003327 l1003330 w1003333 l1003336 w1003383 l1003386; omega
            have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1003049 l1003324 w1003389 l1003392; omega
            have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1003049 l1003324 w1003389 l1003392; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1003383 l1003386 w1003389 l1003392; omega
            have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1003049 l1003324 w1003389 l1003392; omega
            have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003327 l1003330 w1003333 l1003336; omega
            have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1003049 l1003324 w1003389 l1003392; omega
            have e9 : v 9 = 1 := by clear * - j0 j3 j4 j8 j9 k8 p3 p4 p8 p9 p0 g3 g4 g9 w1002585 l1003038 w1003049 l1003324 w1003383 l1003386 w1003389 l1003392; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003394 := L3 (0) (s 0 + q) (by clear * - hs1003341; omega) (by clear * - hs1003341; omega)
        have l1003395 := L3 (0) (s 0 + q - 1) (by clear * - hs1003341; omega) (by clear * - hs1003341; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1003339 w1003340 l1003394 l1003395; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003339 w1003340 l1003394 l1003395; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j6 j8 k6 k8 p1 p2 p3 p4 p5 p6 p8 p0 g1 g3 g4 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003324 l1003325 w1003333 l1003336 w1003340 l1003395; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003339 w1003340 l1003394 l1003395; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003339 w1003340 l1003394 l1003395; omega
        have e5 : v 5 = 1 := by clear * - j0 j1 j3 j4 j5 j6 k4 k6 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1002585 w1002586 l1003038 l1003039 w1003333 l1003336 w1003340 l1003395; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003339 w1003340 l1003394 l1003395; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003327 l1003330 w1003333 l1003336; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003339 w1003340 l1003394 l1003395; omega
        have e9 : v 9 = 1 := by clear * - j0 j3 j8 j9 k8 p3 p8 p9 p0 g3 g9 w1002585 l1003038 w1003333 l1003336 w1003340 l1003395; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003396 := L4 (0) (s 0 + q) (by clear * - hs1003341; omega) (by clear * - m4 hs1003341; omega)
        have l1003397 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1003341; omega) (by clear * - hs1003341; omega)
        have e0 : v 0 = -1 := by clear * - j0 j3 p3 g0 g3 w1002585 l1003038 w1003333 l1003336 w1003340 l1003397; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 p2 g1 w1002586 l1003039 w1003327 l1003330; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 g0 g1 g3 w1002585 w1002586 l1003038 l1003039 w1003327 l1003330 w1003333 l1003336 w1003340 l1003397; omega
        have e3 : v 3 = -1 := by clear * - j0 j3 k3 p3 g3 w1002585 l1003038 w1003333 l1003336 w1003340 l1003397; omega
        have e4 : v 4 = -1 := by clear * - j0 j3 k4 p3 g3 g4 w1002585 l1003038 w1003333 l1003336 w1003340 l1003397; omega
        have e5 : v 5 = 1 := by clear * - j0 j1 j3 j4 j5 j6 k4 k6 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1002585 w1002586 l1003038 l1003039 w1003333 l1003336 w1003340 l1003397; omega
        have e6 : v 6 = -1 := by clear * - j0 j3 k6 p3 g3 g6 w1002585 l1003038 w1003333 l1003336 w1003340 l1003397; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003327 l1003330 w1003333 l1003336; omega
        have e8 : v 8 = -1 := by clear * - j0 j3 k8 p3 g3 g8 w1002585 l1003038 w1003333 l1003336 w1003340 l1003397; omega
        have e9 : v 9 = 1 := by clear * - j0 j3 j8 j9 k8 p3 p8 p9 p0 g3 g9 w1002585 l1003038 w1003333 l1003336 w1003340 l1003397; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003398 := L5 (0) (s 0 + q) (by clear * - hs1003341; omega) (by clear * - hs1003341; omega)
        have l1003399 := L5 (0) (s 0 + q - 1) (by clear * - hs1003341; omega) (by clear * - hs1003341; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1003049 l1003324 w1003339 l1003398; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1003049 l1003324 w1003339 l1003398; omega
        have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j7 j8 k8 p1 p2 p3 p4 p5 p7 p8 p0 g1 g3 g4 g5 g7 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003324 l1003325 w1003327 l1003330 w1003339 l1003398; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1003049 l1003324 w1003339 l1003398; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1003049 l1003324 w1003339 l1003398; omega
        have e5 : v 5 = 1 := by clear * - j0 j5 j7 j8 k8 p7 p8 p0 g5 g7 w1003049 w1003050 l1003324 l1003325 w1003327 l1003330 w1003339 l1003398; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1003049 l1003324 w1003339 l1003398; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1003327 l1003330 w1003333 l1003336; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1003049 l1003324 w1003339 l1003398; omega
        have e9 : v 9 = 1 := by clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1003049 l1003324 w1003327 l1003330 w1003339 l1003398; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003400 := L0 (1) (s 6 + q) (by clear * - hs1003329; omega) (by clear * - hs1003329; omega)
      have l1003401 := L0 (1) (s 6 + q - 1) (by clear * - hs1003329; omega) (by clear * - hs1003329; omega)
      have e0 : v 0 = -1 := by clear * - j0 p6 p0 g0 w1003049 l1003324 w1003328 l1003401; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p6 p0 g1 w1003049 l1003324 w1003328 l1003401; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j7 j8 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g7 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003324 l1003325 w1003327 w1003328 l1003400 l1003401; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p6 p0 g3 w1003049 l1003324 w1003328 l1003401; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p6 p0 g4 w1003049 l1003324 w1003328 l1003401; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j7 j8 k8 p6 p7 p8 p0 g5 g7 w1003049 w1003050 l1003324 l1003325 w1003327 w1003328 l1003400 l1003401; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p6 p0 g6 w1003049 l1003324 w1003328 l1003401; omega
      have e7 : v 7 = 1 := by clear * - j0 j5 j7 j8 k8 p6 p7 p8 p0 g5 g7 w1003049 w1003050 l1003324 l1003325 w1003327 w1003328 l1003400 l1003401; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p6 p0 g8 w1003049 l1003324 w1003328 l1003401; omega
      have e9 : v 9 = 1 := by clear * - j0 j7 j8 j9 k8 p6 p7 p8 p9 p0 g7 g9 w1003049 l1003324 w1003327 w1003328 l1003400 l1003401; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003402 := L1 (1) (s 6 + q) (by clear * - hs1003329; omega) (by clear * - hq1 m6 hs1002587; omega)
      have l1003403 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs1003329; omega) (by clear * - hs1003329; omega)
      have e0 : v 0 = -1 := by clear * - j0 p6 p0 g0 w1003049 l1003324 w1003328 l1003403; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p6 p0 g1 w1003049 l1003324 w1003328 l1003403; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g7 w1002585 w1002586 l1003038 l1003039 w1003049 w1003050 l1003324 l1003325 w1003328 l1003403; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p6 p0 g3 w1003049 l1003324 w1003328 l1003403; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p6 p0 g4 w1003049 l1003324 w1003328 l1003403; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p6 p7 p8 p0 g5 g7 w1003049 w1003050 l1003324 l1003325 w1003328 l1003403; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p6 p0 g6 w1003049 l1003324 w1003328 l1003403; omega
      have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p6 p7 p8 p0 g5 g7 w1003049 w1003050 l1003324 l1003325 w1003328 l1003403; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p6 p0 g8 w1003049 l1003324 w1003328 l1003403; omega
      have e9 : v 9 = 1 := by clear * - j0 j6 j7 j8 j9 k6 k8 p6 p7 p8 p9 p0 g7 g9 w1003049 l1003324 w1003328 l1003403; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
  ·
    have l1003404 := L0 (1) (s 5 + q) (by clear * - hs1003051; omega) (by clear * - hs1003051; omega)
    have l1003405 := L0 (1) (s 5 + q - 1) (by clear * - hs1003051; omega) (by clear * - hs1003051; omega)
    have A1003406 := loc2t (s 7 + q)
    have w1003407 := Wc (s 7) (s 7 + q) (by ring)
    have w1003408 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1003409 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003406 (by clear * - m5 m6 hs1003051; omega) (by clear * - hq1 hs1002587; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w1002585 l1003038 w1003050 l1003405 w1003407 hR; omega); (next => clear * - j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w1002585 l1003038 w1003050 l1003405 w1003407 hR; omega)
    clear A1003406
    have l1003410 := L0 (1) (s 7 + q) (by clear * - hs1003409; omega) (by clear * - hs1003409; omega)
    have l1003411 := L0 (1) (s 7 + q - 1) (by clear * - hs1003409; omega) (by clear * - hs1003409; omega)
    have A1003412 := loc2t (s 0 + q)
    have w1003413 := Wc (s 0) (s 0 + q) (by ring)
    have w1003414 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1003415 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) := by have hR := rT_2_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003412 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1003051; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003414 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003414 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1003050 l1003405 w1003413 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 p3 p4 g0 g3 g4 w1002585 l1003038 w1003407 l1003410 w1003414 hR; omega)
    clear A1003412
    rcases hs1003415 with hs1003415 | hs1003415 | hs1003415 | hs1003415 | hs1003415
    ·
      have l1003416 := L0 (0) (s 0 + q) (by clear * - hs1003415; omega) (by clear * - hs1003415; omega)
      have l1003417 := L0 (0) (s 0 + q - 1) (by clear * - hs1003415; omega) (by clear * - hs1003415; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w1003414 l1003417; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003414 l1003417; omega
      have e2 : v 2 = 2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 p5 p7 g1 g3 g4 w1002585 w1002586 l1003038 l1003039 w1003050 l1003405 w1003407 w1003408 l1003410 l1003411; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003414 l1003417; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003414 l1003417; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003404 l1003405; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003414 l1003417; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w1003407 w1003408 l1003410 l1003411; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003414 l1003417; omega
      have e9 : v 9 = 1 := by clear * - j0 j3 j4 j8 j9 k8 p3 p4 p5 p8 p9 p0 g3 g4 g9 w1002585 l1003038 w1003050 l1003405 w1003414 l1003417; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003418 := L1 (0) (s 0 + q) (by clear * - hs1003415; omega) (by clear * - m1 hs1003415; omega)
      have l1003419 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs1003415; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w1003414 l1003419; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003414 l1003419; omega
      have e2 : v 2 = 2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 p5 p7 g1 g3 g4 w1002585 w1002586 l1003038 l1003039 w1003050 l1003405 w1003407 w1003408 l1003410 l1003411; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003414 l1003419; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003414 l1003419; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003404 l1003405; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003414 l1003419; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w1003407 w1003408 l1003410 l1003411; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003414 l1003419; omega
      have e9 : v 9 = 1 := by clear * - j0 j3 j4 j8 j9 k8 p3 p4 p5 p8 p9 p0 g3 g4 g9 w1002585 l1003038 w1003050 l1003405 w1003414 l1003419; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003420 := L3 (0) (s 0 + q) (by clear * - hs1003415; omega) (by clear * - m3 hs1003415; omega)
      have l1003421 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1003415; omega) (by clear * - hs1003415; omega)
      have A1003422 := loc2t (s 6 + q)
      have w1003423 := Wc (s 6) (s 6 + q) (by ring)
      have w1003424 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1003425 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m5 m6 hs1003051 hs1003409; omega
      clear A1003422
      have l1003426 := L0 (1) (s 6 + q) (by clear * - hs1003425; omega) (by clear * - hs1003425; omega)
      have l1003427 := L0 (1) (s 6 + q - 1) (by clear * - hs1003425; omega) (by clear * - hs1003425; omega)
      have A1003428 := loc2t (s 9 + q)
      have w1003429 := Wc (s 9) (s 9 + q) (by ring)
      have w1003430 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      have hs1003431 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) ∨ s 9 + q = (s 2 + 1 * K) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003428 (by clear * - m5 m6 m7 m8 hs1003051; omega) (by clear * - m9 hlast hs1003415; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003429 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003429 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j4 j8 p3 p4 p5 p8 p9 g3 g4 g8 w1003050 l1003405 w1003407 l1003410 w1003430 hR; omega)
      clear A1003428
      rcases hs1003431 with hs1003431 | hs1003431
      ·
        have l1003432 := L0 (1) (s 9 + q) (by clear * - hs1003431; omega) (by clear * - hs1003431; omega)
        have l1003433 := L0 (1) (s 9 + q - 1) (by clear * - hs1003431; omega) (by clear * - hs1003431; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1003429 l1003432; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1003429 l1003432; omega
        have e2 : v 2 = 2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 p5 p7 g1 g3 g4 w1002585 w1002586 l1003038 l1003039 w1003050 l1003405 w1003407 w1003408 l1003410 l1003411; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1003429 l1003432; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1003429 l1003432; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003404 l1003405; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1003429 l1003432; omega
        have e7 : v 7 = 1 := by clear * - j7 g7 w1003407 w1003408 l1003410 l1003411; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1003429 l1003432; omega
        have e9 : v 9 = 1 := by clear * - j9 g9 w1003429 w1003430 l1003432 l1003433; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
      ·
        have l1003434 := L2 (1) (s 9 + q) (by clear * - hs1003431; omega) (by clear * - m9 hlast hs1003415; omega)
        have l1003435 := L1 (1) (s 9 + q - 1) (by clear * - m1 hs1003431; omega) (by clear * - hs1003431; omega)
        have A1003436 := loc2u (s 0 - q)
        have w1003437 := Wc (s 0 - q) (s 0) (by ring)
        have w1003438 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
        have hs1003439 : ((s 3 - 1 * K) < s 0 - q ∧ s 0 - q < (s 4 - 1 * K)) ∨ s 0 - q = (s 4 - 1 * K) := by have hR := rU_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003436 (by clear * - hq1 hs1003415; omega) (by clear * - hs1003051; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 p3 p4 g0 g3 g4 w1002585 l1003038 w1003407 l1003410 w1003438 hR; omega)
        clear A1003436
        rcases hs1003439 with hs1003439 | hs1003439
        ·
          have l1003440 := L3 (-1) (s 0 - q) (by clear * - hs1003439; omega) (by clear * - hs1003439; omega)
          have l1003441 := L3 (-1) (s 0 - q - 1) (by clear * - hs1003439; omega) (by clear * - hs1003439; omega)
          have e0 : v 0 = -1 := by clear * - j0 g0 w1003413 l1003420 w1003438 l1003441; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003413 l1003420 w1003438 l1003441; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p7 g0 g1 g3 w1002585 w1002586 l1003038 l1003039 w1003407 w1003408 l1003410 l1003411 w1003438 l1003441; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003413 l1003420 w1003438 l1003441; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003413 l1003420 w1003438 l1003441; omega
          have e5 : v 5 = 1 := by clear * - j0 j4 j5 k4 p4 p5 g5 w1003049 l1003404 w1003438 l1003441; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003413 l1003420 w1003438 l1003441; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1003407 w1003408 l1003410 l1003411; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003413 l1003420 w1003438 l1003441; omega
          have e9 : v 9 = 1 := by clear * - j0 j3 j8 j9 k8 p3 p8 p9 p0 g3 g9 w1002585 l1003038 w1003407 l1003410 w1003438 l1003441; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
        ·
          have l1003442 := L4 (-1) (s 0 - q) (by clear * - hs1003439; omega) (by clear * - hs1003051; omega)
          have l1003443 := L3 (-1) (s 0 - q - 1) (by clear * - hq1 hs1003415; omega) (by clear * - hs1003439; omega)
          have e0 : v 0 = -1 := by clear * - j0 g0 w1003413 l1003420 w1003438 l1003443; omega
          have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003413 l1003420 w1003438 l1003443; omega
          have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p7 g0 g1 g3 w1002585 w1002586 l1003038 l1003039 w1003407 w1003408 l1003410 l1003411 w1003438 l1003443; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003413 l1003420 w1003438 l1003443; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003413 l1003420 w1003438 l1003443; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003404 l1003405; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003413 l1003420 w1003438 l1003443; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1003407 w1003408 l1003410 l1003411; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003413 l1003420 w1003438 l1003443; omega
          have e9 : v 9 = 1 := by clear * - j0 j3 j8 j9 k8 p3 p8 p9 p0 g3 g9 w1002585 l1003038 w1003407 l1003410 w1003438 l1003443; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003444 := L3 (0) (s 0 + q) (by clear * - hs1003415; omega) (by clear * - hs1003415; omega)
      have l1003445 := L3 (0) (s 0 + q - 1) (by clear * - hs1003415; omega) (by clear * - hs1003415; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w1003413 w1003414 l1003444 l1003445; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1003413 w1003414 l1003444 l1003445; omega
      have e2 : v 2 = 2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 p5 p7 g1 g3 g4 w1002585 w1002586 l1003038 l1003039 w1003050 l1003405 w1003407 w1003408 l1003410 l1003411; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1003413 w1003414 l1003444 l1003445; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w1003413 w1003414 l1003444 l1003445; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w1003049 w1003050 l1003404 l1003405; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1003413 w1003414 l1003444 l1003445; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w1003407 w1003408 l1003410 l1003411; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1003413 w1003414 l1003444 l1003445; omega
      have e9 : v 9 = 1 := by clear * - j0 j3 j8 j9 k8 p3 p8 p9 p0 g3 g9 w1002585 l1003038 w1003407 l1003410 w1003414 l1003445; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003446 := L4 (0) (s 0 + q) (by clear * - hs1003415; omega) (by clear * - hq1 hs1003051; omega)
      have l1003447 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1003415; omega) (by clear * - hs1003415; omega)
      have e0 : v 0 = -1 := by clear * - j0 j3 p3 g0 g3 w1002585 l1003038 w1003407 l1003410 w1003414 l1003447; omega
      have e1 : v 1 = -1 := by clear * - j1 p1 p2 p7 g1 w1002586 l1003039 w1003408 l1003411; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p7 g0 g1 g3 w1002585 w1002586 l1003038 l1003039 w1003407 w1003408 l1003410 l1003411 w1003414 l1003447; omega
      have e3 : v 3 = -1 := by clear * - j0 j3 k3 p3 g3 w1002585 l1003038 w1003407 l1003410 w1003414 l1003447; omega
      have e4 : v 4 = -1 := by clear * - j0 j3 k4 p3 g3 g4 w1002585 l1003038 w1003407 l1003410 w1003414 l1003447; omega
      have e5 : v 5 = 1 := by clear * - j0 j4 j5 k4 p4 p5 g5 w1003049 l1003404 w1003414 l1003447; omega
      have e6 : v 6 = -1 := by clear * - j0 j3 k6 p3 g3 g6 w1002585 l1003038 w1003407 l1003410 w1003414 l1003447; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w1003407 w1003408 l1003410 l1003411; omega
      have e8 : v 8 = -1 := by clear * - j0 j3 k8 p3 g3 g8 w1002585 l1003038 w1003407 l1003410 w1003414 l1003447; omega
      have e9 : v 9 = 1 := by clear * - j0 j3 j8 j9 k8 p3 p8 p9 p0 g3 g9 w1002585 l1003038 w1003407 l1003410 w1003414 l1003447; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
  ·
    have l1003448 := L1 (1) (s 5 + q) (by clear * - hs1003051; omega) (by clear * - hs1003051; omega)
    have l1003449 := L1 (1) (s 5 + q - 1) (by clear * - hs1003051; omega) (by clear * - hs1003051; omega)
    have A1003450 := loc2t (s 6 + q)
    have w1003451 := Wc (s 6) (s 6 + q) (by ring)
    have w1003452 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1003453 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - hq1 m5 m6 hs1002587 hs1003051; omega
    clear A1003450
    have l1003454 := L1 (1) (s 6 + q) (by clear * - hs1003453; omega) (by clear * - hs1003453; omega)
    have l1003455 := L1 (1) (s 6 + q - 1) (by clear * - hs1003453; omega) (by clear * - hs1003453; omega)
    have A1003456 := loc2t (s 7 + q)
    have w1003457 := Wc (s 7) (s 7 + q) (by ring)
    have w1003458 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1003459 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - hq1 m5 m6 hs1002587 hs1003051; omega
    clear A1003456
    have l1003460 := L1 (1) (s 7 + q) (by clear * - hs1003459; omega) (by clear * - hs1003459; omega)
    have l1003461 := L1 (1) (s 7 + q - 1) (by clear * - hs1003459; omega) (by clear * - hs1003459; omega)
    have A1003462 := loc2t (s 9 + q)
    have w1003463 := Wc (s 9) (s 9 + q) (by ring)
    have w1003464 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1003465 : s 9 + q = (s 2 + 1 * K) := by have hR := rT_24_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003462 (by clear * - m5 m6 m7 m8 hs1003051; omega) (by clear * - hq1 m0 m9 hlast hs1003051; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p0 g0 g1 w1003463 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j8 p1 p8 p9 p0 g0 g1 g8 w1003457 l1003460 w1003463 w1003464 hR; omega); (next => clear * - j0 j1 j3 p1 p3 p0 g0 g1 g3 w1002585 l1003038 w1003457 l1003460 w1003463 hR; omega); (next => clear * - j0 j1 j3 p1 p3 p0 g0 g1 g3 w1002585 l1003038 w1003457 l1003460 w1003463 hR; omega); (next => clear * - j0 j1 p1 p5 p0 g0 g1 w1003050 l1003449 w1003463 hR; omega); (next => clear * - j0 j1 p1 p5 p0 g0 g1 w1003050 l1003449 w1003463 hR; omega)
    clear A1003462
    have l1003466 := L2 (1) (s 9 + q) (by clear * - hs1003465; omega) (by clear * - m2 hs1003465; omega)
    have l1003467 := L1 (1) (s 9 + q - 1) (by clear * - m5 m6 m7 m8 hs1003051; omega) (by clear * - hs1003465; omega)
    have A1003468 := loc2t (s 8 + q)
    have w1003469 := Wc (s 8) (s 8 + q) (by ring)
    have w1003470 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1003471 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m5 m6 m7 m8 hs1003051 hs1003465; omega
    clear A1003468
    have l1003472 := L1 (1) (s 8 + q) (by clear * - hs1003471; omega) (by clear * - hs1003471; omega)
    have l1003473 := L1 (1) (s 8 + q - 1) (by clear * - hs1003471; omega) (by clear * - hs1003471; omega)
    have A1003474 := loc2u (s 2 - q)
    have w1003475 := Wc (s 2 - q) (s 2) (by ring)
    have w1003476 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1003477 : s 2 - q = (s 9 - 1 * K) := by clear * - hs1003465; omega
    clear A1003474
    have l1003478 := L9 (-1) (s 2 - q) (by clear * - hs1003465; omega) (by clear * - m9 hlast hs1003465; omega)
    have l1003479 := L8 (-1) (s 2 - q - 1) (by clear * - hs1003471; omega) (by clear * - hs1003465; omega)
    have A1003480 := loc2u (s 5 - q)
    have w1003481 := Wc (s 5 - q) (s 5) (by ring)
    have w1003482 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs1003483 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - hq1 m5 m6 hs1002587 hs1003051; omega
    clear A1003480
    have l1003484 := L1 (0) (s 5 - q) (by clear * - hs1003483; omega) (by clear * - hs1003483; omega)
    have l1003485 := L1 (0) (s 5 - q - 1) (by clear * - hs1003483; omega) (by clear * - hs1003483; omega)
    have A1003486 := loc2u (s 6 - q)
    have w1003487 := Wc (s 6 - q) (s 6) (by ring)
    have w1003488 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1003489 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by clear * - hq1 m5 m6 hs1002587 hs1003051; omega
    clear A1003486
    have l1003490 := L1 (0) (s 6 - q) (by clear * - hs1003489; omega) (by clear * - hs1003489; omega)
    have l1003491 := L1 (0) (s 6 - q - 1) (by clear * - hs1003489; omega) (by clear * - hs1003489; omega)
    have A1003492 := loc2u (s 9 - q)
    have w1003493 := Wc (s 9 - q) (s 9) (by ring)
    have w1003494 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    exfalso; (have hR := rU_26_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003492 (by clear * - hq1 hs1003465; omega) (by clear * - m0 m9 hlast hs1003051; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j8 p1 p8 p9 p0 g0 g1 g8 w1003457 l1003460 w1003463 l1003466 w1003494 hR; omega); (next => clear * - j0 j1 j3 p1 p3 p0 g0 g1 g3 w1002585 l1003038 w1003457 l1003460 w1003493 hR; omega); (next => clear * - j0 j1 j3 p1 p3 p0 g0 g1 g3 w1002585 l1003038 w1003457 l1003460 w1003493 hR; omega); (next => clear * - j0 j1 p1 p5 p0 g0 g1 w1003050 l1003449 w1003493 hR; omega); (next => clear * - j0 j1 p1 p5 p0 g0 g1 w1003050 l1003449 w1003493 hR; omega))

theorem sub1003040 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1002587 : s 2 + q = (s 7 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1002585 := Wc (s 2) (s 2 + q) (by ring)
  have w1002586 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1003038 := L7 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m7 hs1002587; omega)
  have l1003039 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1002587; omega) (by clear * - hs1002587; omega)
  have A1003041 := loc2u (s 7 - q)
  have w1003042 := Wc (s 7 - q) (s 7) (by ring)
  have w1003043 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have hs1003044 : s 7 - q = (s 2 + 0 * K) := by clear * - hs1002587; omega
  clear A1003041
  have l1003045 := L2 (0) (s 7 - q) (by clear * - hs1002587; omega) (by clear * - m2 hs1002587; omega)
  have l1003046 := L1 (0) (s 7 - q - 1) (by clear * - m1 hs1002587; omega) (by clear * - hs1002587; omega)
  exact sub1003047 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1002587 hs1003044

theorem sub1002583 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1002584 := loc2t (s 2 + q)
  have w1002585 := Wc (s 2) (s 2 + q) (by ring)
  have w1002586 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1002587 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) ∨ s 2 + q = (s 9 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by have hR := rT_6_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002584 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 g2 w1002586 hR; omega); (next => clear * - j2 g2 w1002586 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j4 p4 g2 g4 w1002585 w1002586 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1002585 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j6 p6 g2 g6 w1002585 w1002586 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j8 p8 g2 g8 w1002585 w1002586 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 p2 g2 w1002585 hR; omega); (next => clear * - j2 p2 g2 w1002585 hR; omega)
  clear A1002584
  rcases hs1002587 with hs1002587 | hs1002587 | hs1002587 | hs1002587 | hs1002587 | hs1002587 | hs1002587 | hs1002587 | hs1002587
  ·
    have l1002588 := L3 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - hs1002587; omega)
    have l1002589 := L3 (0) (s 2 + q - 1) (by clear * - hs1002587; omega) (by clear * - hs1002587; omega)
    have A1002590 := loc2u (s 5 - q)
    have w1002591 := Wc (s 5 - q) (s 5) (by ring)
    have w1002592 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs1002593 : ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by have hR := rU_26_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002590 (by clear * - m4 hs1002587; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j4 p4 p5 g2 g4 w1002586 l1002589 w1002592 hR; omega); (next => clear * - j2 j4 p4 p5 g2 g4 w1002586 l1002589 w1002592 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 p5 g5 w1002591 hR; omega); (next => clear * - j5 p5 g5 w1002591 hR; omega)
    clear A1002590
    have l1002594 := L3 (0) (s 5 - q) (by clear * - hs1002593; omega) (by clear * - hs1002593; omega)
    have l1002595 := L3 (0) (s 5 - q - 1) (by clear * - hs1002593; omega) (by clear * - hs1002593; omega)
    have A1002596 := loc2u (s 9 - q)
    have w1002597 := Wc (s 9 - q) (s 9) (by ring)
    have w1002598 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs1002599 : ((s 7 + 0 * K) < s 9 - q ∧ s 9 - q < (s 8 + 0 * K)) := by have hR := rU_28_38 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002596 (by clear * - m5 m6 m7 m8 hs1002593; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002589 w1002597 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002589 w1002592 l1002595 w1002597 hR; omega); (next => clear * - j0 j1 p1 p2 p5 p0 g0 g1 w1002586 l1002589 w1002592 l1002595 w1002597 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002589 w1002591 l1002594 w1002597 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002589 w1002591 l1002594 w1002597 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 p0 g0 g1 g6 w1002586 l1002589 w1002591 l1002594 w1002597 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 p0 g0 g1 g6 w1002586 l1002589 w1002591 l1002594 w1002597 hR; omega); (next => clear * - j0 j1 j6 j8 k8 p1 p2 p6 p8 p9 p0 g1 g6 w1002586 l1002589 w1002591 l1002594 w1002597 w1002598 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1002597 hR; omega); (next => clear * - j9 p9 g9 w1002597 hR; omega)
    clear A1002596
    have l1002600 := L7 (0) (s 9 - q) (by clear * - hs1002599; omega) (by clear * - hs1002599; omega)
    have l1002601 := L7 (0) (s 9 - q - 1) (by clear * - hs1002599; omega) (by clear * - hs1002599; omega)
    have A1002602 := loc2t (s 0 + q)
    have w1002603 := Wc (s 0) (s 0 + q) (by ring)
    have w1002604 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002602 (by clear * - hA m4 m5 m6 m9 hlast hs1002593 hs1002599; omega) (by clear * - m0 m1 hs1002587; omega); clear * - j0 j1 p1 p2 g0 g1 w1002586 l1002589 w1002604 hR; omega)
  ·
    have l1002605 := L5 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m5 hs1002587; omega)
    have l1002606 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs1002587; omega) (by clear * - hs1002587; omega)
    exact sub1002607 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1002587
  ·
    have l1002945 := L5 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - hs1002587; omega)
    have l1002946 := L5 (0) (s 2 + q - 1) (by clear * - hs1002587; omega) (by clear * - hs1002587; omega)
    have A1002947 := loc2u (s 9 - q)
    have w1002948 := Wc (s 9 - q) (s 9) (by ring)
    have w1002949 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs1002950 : ((s 2 + 0 * K) < s 9 - q ∧ s 9 - q < (s 3 + 0 * K)) ∨ ((s 7 + 0 * K) < s 9 - q ∧ s 9 - q < (s 8 + 0 * K)) := by have hR := rU_26_38 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002947 (by clear * - m6 m7 m8 hs1002587; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1002585 w1002586 l1002945 l1002946 w1002948 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1002585 w1002586 l1002945 l1002946 w1002948 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p0 g0 g1 g3 g4 w1002585 w1002586 l1002945 l1002946 w1002948 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p0 g0 g1 g3 g4 w1002585 w1002586 l1002945 l1002946 w1002948 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002946 w1002948 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002946 w1002948 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 p0 g0 g1 g6 w1002586 l1002946 w1002948 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 p0 g0 g1 g6 w1002586 l1002946 w1002948 hR; omega); (next => clear * - j0 j1 j6 j8 k8 p1 p2 p6 p8 p9 p0 g1 g6 w1002586 l1002946 w1002948 w1002949 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1002948 hR; omega); (next => clear * - j9 p9 g9 w1002948 hR; omega)
    clear A1002947
    rcases hs1002950 with hs1002950 | hs1002950
    ·
      have l1002951 := L2 (0) (s 9 - q) (by clear * - hs1002950; omega) (by clear * - hs1002950; omega)
      have l1002952 := L2 (0) (s 9 - q - 1) (by clear * - hs1002950; omega) (by clear * - hs1002950; omega)
      have A1002953 := loc2t (s 5 + q)
      have w1002954 := Wc (s 5) (s 5 + q) (by ring)
      have w1002955 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1002956 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002953 (by clear * - m3 m4 hs1002950; omega) (by clear * - hq1 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002946 w1002954 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w1002585 w1002586 l1002945 l1002946 w1002955 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w1002585 w1002586 l1002945 l1002946 w1002955 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w1002585 w1002586 l1002945 l1002946 w1002955 hR; omega); (next => clear * - hR; omega)
      clear A1002953
      have l1002957 := L1 (1) (s 5 + q) (by clear * - hs1002956; omega) (by clear * - hs1002956; omega)
      have l1002958 := L1 (1) (s 5 + q - 1) (by clear * - hs1002956; omega) (by clear * - hs1002956; omega)
      have A1002959 := loc2t (s 6 + q)
      have w1002960 := Wc (s 6) (s 6 + q) (by ring)
      have w1002961 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1002962 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002959 (by clear * - hs1002587 hs1002956; omega) (by clear * - hq1 m6 m7 m8 hs1002950; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 p0 g0 g1 g6 w1002586 l1002946 w1002948 l1002951 w1002960 hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 p0 g0 g1 g6 w1002586 l1002946 w1002948 l1002951 w1002960 hR; omega)
      clear A1002959
      have l1002963 := L1 (1) (s 6 + q) (by clear * - hs1002962; omega) (by clear * - hs1002962; omega)
      have l1002964 := L1 (1) (s 6 + q - 1) (by clear * - hs1002962; omega) (by clear * - hs1002962; omega)
      have A1002965 := loc2t (s 7 + q)
      have w1002966 := Wc (s 7) (s 7 + q) (by ring)
      have w1002967 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1002968 : s 7 + q = (s 2 + 1 * K) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002965 (by clear * - m6 hs1002587 hs1002956; omega) (by clear * - m7 m8 hs1002587 hs1002950 hs1002962; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j8 p1 p8 p9 p0 g0 g1 g8 w1002948 w1002949 l1002951 l1002952 w1002966 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j6 p1 p2 p6 p7 p0 g0 g1 g6 w1002586 l1002946 w1002948 l1002951 w1002967 hR; omega)
      clear A1002965
      have l1002969 := L2 (1) (s 7 + q) (by clear * - hs1002968; omega) (by clear * - m7 m8 hs1002587 hs1002950 hs1002962; omega)
      have l1002970 := L1 (1) (s 7 + q - 1) (by clear * - m6 hs1002587 hs1002956; omega) (by clear * - hs1002968; omega)
      have A1002971 := loc2t (s 8 + q)
      have w1002972 := Wc (s 8) (s 8 + q) (by ring)
      have w1002973 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1002974 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 hs1002587 hs1002950 hs1002962 hs1002968; omega
      clear A1002971
      have l1002975 := L2 (1) (s 8 + q) (by clear * - hs1002974; omega) (by clear * - hs1002974; omega)
      have l1002976 := L2 (1) (s 8 + q - 1) (by clear * - hs1002974; omega) (by clear * - hs1002974; omega)
      have A1002977 := loc2t (s 9 + q)
      have w1002978 := Wc (s 9) (s 9 + q) (by ring)
      have w1002979 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      have hs1002980 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by clear * - m7 m8 hs1002587 hs1002950 hs1002962 hs1002968; omega
      clear A1002977
      have l1002981 := L2 (1) (s 9 + q) (by clear * - hs1002980; omega) (by clear * - hs1002980; omega)
      have l1002982 := L2 (1) (s 9 + q - 1) (by clear * - hs1002980; omega) (by clear * - hs1002980; omega)
      have A1002983 := loc2u (s 2 - q)
      have w1002984 := Wc (s 2 - q) (s 2) (by ring)
      have w1002985 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs1002986 : s 2 - q = (s 7 - 1 * K) := by clear * - hs1002968; omega
      clear A1002983
      have l1002987 := L7 (-1) (s 2 - q) (by clear * - hs1002968; omega) (by clear * - hs1002974; omega)
      have l1002988 := L6 (-1) (s 2 - q - 1) (by clear * - hs1002962; omega) (by clear * - hs1002986; omega)
      have A1002989 := loc2u (s 5 - q)
      have w1002990 := Wc (s 5 - q) (s 5) (by ring)
      have w1002991 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs1002992 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - hs1002587 hs1002956 hs1002962; omega
      clear A1002989
      have l1002993 := L1 (0) (s 5 - q) (by clear * - hs1002992; omega) (by clear * - hs1002587; omega)
      have l1002994 := L1 (0) (s 5 - q - 1) (by clear * - hs1002992; omega) (by clear * - hs1002587; omega)
      have A1002995 := loc2u (s 6 - q)
      have w1002996 := Wc (s 6 - q) (s 6) (by ring)
      have w1002997 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      exfalso; (have hR := rU_26_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1002995 (by clear * - hs1002587; omega) (by clear * - m6 m7 m8 hs1002950; omega); clear * - j0 j1 j6 p1 p2 p6 p0 g0 g1 g6 w1002586 l1002946 w1002948 l1002951 w1002996 hR; omega)
    ·
      have l1002998 := L7 (0) (s 9 - q) (by clear * - hs1002950; omega) (by clear * - hs1002950; omega)
      have l1002999 := L7 (0) (s 9 - q - 1) (by clear * - hs1002950; omega) (by clear * - hs1002950; omega)
      have A1003000 := loc2t (s 5 + q)
      have w1003001 := Wc (s 5) (s 5 + q) (by ring)
      have w1003002 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1003003 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) := by have hR := rT_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003000 (by clear * - hq1 hq2; omega) (by clear * - m5 m6 hs1002950; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002585 l1002945 w1003002 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002585 l1002945 w1003002 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002946 w1002948 l1002998 w1003001 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1002946 w1002948 l1002998 w1003001 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w1002585 w1002586 l1002945 l1002946 w1002948 l1002998 w1003002 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p9 p0 g0 g1 g3 g4 w1002585 w1002586 l1002945 l1002946 w1002948 w1002949 l1002998 l1002999 w1003002 hR; omega)
      clear A1003000
      have l1003004 := L6 (0) (s 5 + q) (by clear * - hs1003003; omega) (by clear * - hs1003003; omega)
      have l1003005 := L6 (0) (s 5 + q - 1) (by clear * - hs1003003; omega) (by clear * - hs1003003; omega)
      have A1003006 := loc2t (s 0 + q)
      have w1003007 := Wc (s 0) (s 0 + q) (by ring)
      have w1003008 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003006 (by clear * - hA m0 m1 m2 m3 m4 m9 hlast hs1002950 hs1003003; omega) (by clear * - m0 m1 hs1002587; omega); clear * - j0 j1 p1 p2 g0 g1 w1002586 l1002946 w1003008 hR; omega)
  ·
    have l1003009 := L6 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - hs1002587; omega)
    have l1003010 := L6 (0) (s 2 + q - 1) (by clear * - hs1002587; omega) (by clear * - hs1002587; omega)
    have A1003011 := loc2t (s 5 + q)
    have w1003012 := Wc (s 5) (s 5 + q) (by ring)
    have w1003013 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1003014 : s 5 + q = (s 9 + 0 * K) := by have hR := rT_14_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003011 (by clear * - m2 m3 m4 hs1002587; omega) (by clear * - hq1 m5 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002585 l1003009 w1003013 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002585 l1003009 w1003013 hR; omega); (next => clear * - j3 j4 j6 p3 p4 p5 p6 g3 g4 g6 w1002585 l1003009 w1003012 w1003013 hR; omega); (next => clear * - j3 j4 j7 p3 p4 p5 p7 g3 g4 g7 w1002585 l1003009 w1003013 hR; omega); (next => clear * - j3 j4 j6 p3 p4 p5 p6 g3 g4 g6 w1002585 l1003009 w1003012 w1003013 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w1002585 w1002586 l1003009 l1003010 w1003013 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w1002585 w1002586 l1003009 l1003010 w1003013 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w1002585 w1002586 l1003009 l1003010 w1003013 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w1002585 w1002586 l1003009 l1003010 w1003013 hR; omega); (next => clear * - j2 j6 p2 p6 g2 g6 w1002585 l1003009 w1003012 hR; omega)
    clear A1003011
    have l1003015 := L9 (0) (s 5 + q) (by clear * - hs1003014; omega) (by clear * - m9 hlast hs1003014; omega)
    have l1003016 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs1003014; omega) (by clear * - hs1003014; omega)
    have A1003017 := loc2t (s 0 + q)
    have w1003018 := Wc (s 0) (s 0 + q) (by ring)
    have w1003019 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1003020 : s 0 + q = (s 6 + 0 * K) := by have hR := rT_2_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003017 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j7 j8 k8 p3 p4 p5 p7 p8 g3 g4 g7 w1002585 l1003009 w1003013 l1003016 w1003019 hR; omega); (next => clear * - j0 j3 j4 j7 j8 k8 p3 p4 p5 p7 p8 g3 g4 g7 w1002585 l1003009 w1003013 l1003016 w1003019 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003019 hR; omega); (next => clear * - j0 j1 p1 g0 g1 w1003019 hR; omega); (next => clear * - j0 j3 j4 j7 j8 k8 p3 p4 p5 p7 p8 g3 g4 g7 w1002585 l1003009 w1003013 l1003016 w1003018 w1003019 hR; omega); (next => clear * - j0 j1 j3 j4 j7 j8 k8 p1 p2 p3 p4 p5 p7 p8 g1 g3 g4 g7 w1002585 w1002586 l1003009 l1003010 w1003013 l1003016 w1003019 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w1002585 w1002586 l1003009 l1003010 w1003019 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 g0 g1 g3 w1002585 w1002586 l1003009 l1003010 w1003019 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 g1 g3 g4 w1002585 w1002586 l1003009 l1003010 w1003018 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 g0 g1 g3 g4 w1002585 w1002586 l1003009 l1003010 w1003019 hR; omega); (next => clear * - j0 j3 j4 j7 j8 k8 p3 p4 p5 p7 p8 p0 g3 g4 g7 w1002585 l1003009 w1003012 w1003013 l1003015 l1003016 w1003018 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p2 g0 g1 w1002586 l1003010 w1003019 hR; omega)
    clear A1003017
    have l1003021 := L6 (0) (s 0 + q) (by clear * - hs1003020; omega) (by clear * - m0 m1 hs1002587; omega)
    have l1003022 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1003020; omega) (by clear * - hs1003020; omega)
    have A1003023 := loc2t (s 1 + q)
    have w1003024 := Wc (s 1) (s 1 + q) (by ring)
    have w1003025 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1003026 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 hs1002587 hs1003020; omega
    clear A1003023
    have l1003027 := L6 (0) (s 1 + q) (by clear * - hs1003026; omega) (by clear * - hs1003026; omega)
    have l1003028 := L6 (0) (s 1 + q - 1) (by clear * - hs1003026; omega) (by clear * - hs1003026; omega)
    have A1003029 := loc2t (s 4 + q)
    have w1003030 := Wc (s 4) (s 4 + q) (by ring)
    have w1003031 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1003032 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003029 (by clear * - m1 m2 m3 hs1003026; omega) (by clear * - m4 hs1003014; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w1002585 l1003009 w1003030 hR; omega); (next => clear * - j4 j7 p7 g4 g7 w1003030 w1003031 hR; omega); (next => clear * - j3 j4 j7 p3 p4 p7 g3 g4 g7 w1002585 l1003009 w1003030 hR; omega); (next => clear * - j3 j7 p3 p4 p7 g3 g7 w1002585 l1003009 w1003031 hR; omega); (next => clear * - hR; omega)
    clear A1003029
    have l1003033 := L8 (0) (s 4 + q) (by clear * - hs1003032; omega) (by clear * - hs1003032; omega)
    have l1003034 := L8 (0) (s 4 + q - 1) (by clear * - hs1003032; omega) (by clear * - hs1003032; omega)
    have A1003035 := loc2t (s 6 + q)
    have w1003036 := Wc (s 6) (s 6 + q) (by ring)
    have w1003037 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003035 (by clear * - m5 hs1003014; omega) (by clear * - hq1 hs1003020; omega); clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1003010 w1003036 hR; omega)
  ·
    have l1003038 := L7 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m7 hs1002587; omega)
    have l1003039 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1002587; omega) (by clear * - hs1002587; omega)
    exact sub1003040 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1002587
  ·
    have l1003495 := L7 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - hs1002587; omega)
    have l1003496 := L7 (0) (s 2 + q - 1) (by clear * - hs1002587; omega) (by clear * - hs1002587; omega)
    have A1003497 := loc2t (s 9 + q)
    have w1003498 := Wc (s 9) (s 9 + q) (by ring)
    have w1003499 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1003500 : s 9 + q = (s 2 + 1 * K) := by have hR := rT_20_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003497 (by clear * - hq1 hq2; omega) (by clear * - m0 m1 m9 hlast hs1002587; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j8 p1 p2 p8 p9 p0 g0 g1 g8 w1002586 l1003496 w1003499 hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p9 p0 g0 g1 g8 w1002586 l1003496 w1003499 hR; omega); (next => clear * - j1 j8 p1 p2 p8 p9 g1 g8 w1002586 l1003496 w1003499 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003498 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003498 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j8 p1 p2 p8 p9 p0 g0 g1 g8 w1002586 l1003496 w1003498 w1003499 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1002585 w1002586 l1003495 l1003496 w1003498 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1002585 w1002586 l1003495 l1003496 w1003498 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p0 g0 g1 g3 g4 w1002585 w1002586 l1003495 l1003496 w1003498 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p0 g0 g1 g3 g4 w1002585 w1002586 l1003495 l1003496 w1003498 hR; omega); (next => clear * - j0 j1 j6 j7 k6 p1 p2 p6 p7 p0 g1 g7 w1002586 l1003496 w1003498 hR; omega); (next => clear * - j0 j1 j6 j7 k6 p1 p2 p6 p7 p0 g1 g7 w1002586 l1003496 w1003498 hR; omega); (next => clear * - j0 j1 j7 p1 p2 p7 p0 g0 g1 g7 w1002586 l1003496 w1003498 hR; omega); (next => clear * - j0 j1 j7 p1 p2 p7 p0 g0 g1 g7 w1002586 l1003496 w1003498 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1003496 w1003498 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1003496 w1003498 hR; omega)
    clear A1003497
    have l1003501 := L2 (1) (s 9 + q) (by clear * - hs1003500; omega) (by clear * - m2 hs1003500; omega)
    have l1003502 := L1 (1) (s 9 + q - 1) (by clear * - m1 hs1003500; omega) (by clear * - hs1003500; omega)
    have A1003503 := loc2u (s 2 - q)
    have w1003504 := Wc (s 2 - q) (s 2) (by ring)
    have w1003505 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1003506 : s 2 - q = (s 9 - 1 * K) := by clear * - hs1003500; omega
    clear A1003503
    have l1003507 := L9 (-1) (s 2 - q) (by clear * - hs1003506; omega) (by clear * - m9 hlast hs1003500; omega)
    have l1003508 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hs1003500; omega) (by clear * - hs1003500; omega)
    have A1003509 := loc2u (s 5 - q)
    have w1003510 := Wc (s 5 - q) (s 5) (by ring)
    have w1003511 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs1003512 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by have hR := rU_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003509 (by clear * - m2 m3 m4 hs1003500; omega) (by clear * - m5 m6 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w1002585 w1002586 l1003495 l1003496 w1003511 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w1002585 w1002586 l1003495 l1003496 w1003511 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w1002585 w1002586 l1003495 l1003496 w1003511 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w1002585 w1002586 l1003495 l1003496 w1003511 hR; omega); (next => clear * - hR; omega)
    clear A1003509
    have l1003513 := L1 (0) (s 5 - q) (by clear * - hs1003512; omega) (by clear * - hs1003512; omega)
    have l1003514 := L1 (0) (s 5 - q - 1) (by clear * - hs1003512; omega) (by clear * - hs1003512; omega)
    have A1003515 := loc2u (s 6 - q)
    have w1003516 := Wc (s 6 - q) (s 6) (by ring)
    have w1003517 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1003518 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by clear * - m5 m6 hs1002587 hs1003512; omega
    clear A1003515
    have l1003519 := L1 (0) (s 6 - q) (by clear * - hs1003518; omega) (by clear * - hs1003518; omega)
    have l1003520 := L1 (0) (s 6 - q - 1) (by clear * - hs1003518; omega) (by clear * - hs1003518; omega)
    have A1003521 := loc2u (s 7 - q)
    have w1003522 := Wc (s 7 - q) (s 7) (by ring)
    have w1003523 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    have hs1003524 : ((s 1 + 0 * K) < s 7 - q ∧ s 7 - q < (s 2 + 0 * K)) := by clear * - m5 m6 hs1002587 hs1003512; omega
    clear A1003521
    have l1003525 := L1 (0) (s 7 - q) (by clear * - hs1003524; omega) (by clear * - hs1002587; omega)
    have l1003526 := L1 (0) (s 7 - q - 1) (by clear * - hs1003524; omega) (by clear * - hs1002587; omega)
    have A1003527 := loc2u (s 9 - q)
    have w1003528 := Wc (s 9 - q) (s 9) (by ring)
    have w1003529 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    exfalso; (have hR := rU_26_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003527 (by clear * - m8 hs1002587; omega) (by clear * - hq2 hs1002587 hs1003500; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j8 p1 p2 p8 p9 p0 g0 g1 g8 w1002586 l1003496 w1003498 l1003501 w1003529 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1002585 w1002586 l1003495 l1003496 w1003528 hR; omega); (next => clear * - j0 j1 j3 p1 p2 p3 p0 g0 g1 g3 w1002585 w1002586 l1003495 l1003496 w1003528 hR; omega); (next => clear * - j0 j1 p1 p5 p0 g0 g1 w1003511 l1003514 w1003528 hR; omega); (next => clear * - j0 j1 p1 p5 p0 g0 g1 w1003511 l1003514 w1003528 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003510 l1003513 w1003528 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003510 l1003513 w1003528 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003516 l1003519 w1003528 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003516 l1003519 w1003528 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1003496 w1003528 hR; omega); (next => clear * - j0 j1 p1 p2 p0 g0 g1 w1002586 l1003496 w1003528 hR; omega))
  ·
    have l1003530 := L8 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - hs1002587; omega)
    have l1003531 := L8 (0) (s 2 + q - 1) (by clear * - hs1002587; omega) (by clear * - hs1002587; omega)
    have A1003532 := loc2t (s 5 + q)
    have w1003533 := Wc (s 5) (s 5 + q) (by ring)
    have w1003534 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1003535 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003532 (by clear * - m2 m3 m4 hs1002587; omega) (by clear * - hq1 m5 m6 m7 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002585 l1003530 w1003534 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002585 l1003530 w1003534 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w1002585 w1002586 l1003530 l1003531 w1003534 hR; omega); (next => clear * - j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w1002585 w1002586 l1003530 l1003531 w1003534 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w1002585 w1002586 l1003530 l1003531 w1003534 hR; omega); (next => clear * - j1 j3 j4 p1 p2 p3 p4 p5 g1 g3 g4 w1002585 w1002586 l1003530 l1003531 w1003534 hR; omega); (next => clear * - hR; omega)
    clear A1003532
    have l1003536 := L1 (1) (s 5 + q) (by clear * - hs1003535; omega) (by clear * - hs1003535; omega)
    have l1003537 := L1 (1) (s 5 + q - 1) (by clear * - hs1003535; omega) (by clear * - hs1003535; omega)
    have A1003538 := loc2t (s 6 + q)
    have w1003539 := Wc (s 6) (s 6 + q) (by ring)
    have w1003540 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1003541 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - hq1 m5 m6 m7 hs1002587 hs1003535; omega
    clear A1003538
    have l1003542 := L1 (1) (s 6 + q) (by clear * - hs1003541; omega) (by clear * - hs1003541; omega)
    have l1003543 := L1 (1) (s 6 + q - 1) (by clear * - hs1003541; omega) (by clear * - hs1003541; omega)
    have A1003544 := loc2t (s 7 + q)
    have w1003545 := Wc (s 7) (s 7 + q) (by ring)
    have w1003546 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003544 (by clear * - m5 m6 hs1003535; omega) (by clear * - hq1 m7 hs1002587; omega); clear * - j2 j8 p2 p8 g2 g8 w1002585 l1003530 w1003545 hR; omega)
  ·
    have l1003547 := L9 (0) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - m9 hlast hs1002587; omega)
    have l1003548 := L8 (0) (s 2 + q - 1) (by clear * - m8 hs1002587; omega) (by clear * - hs1002587; omega)
    have A1003549 := loc2t (s 9 + q)
    have w1003550 := Wc (s 9) (s 9 + q) (by ring)
    have w1003551 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1003552 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003549 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1002587; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 p1 p2 p9 p0 g0 g1 w1002586 l1003548 w1003551 hR; omega); (next => clear * - j0 j1 p1 p2 p9 p0 g0 g1 w1002586 l1003548 w1003551 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003550 hR; omega); (next => clear * - j0 j1 p1 p0 g0 g1 w1003550 hR; omega)
    clear A1003549
    have l1003553 := L0 (1) (s 9 + q) (by clear * - hs1003552; omega) (by clear * - hs1003552; omega)
    have l1003554 := L0 (1) (s 9 + q - 1) (by clear * - hs1003552; omega) (by clear * - hs1003552; omega)
    have A1003555 := loc2t (s 4 + q)
    have w1003556 := Wc (s 4) (s 4 + q) (by ring)
    have w1003557 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1003558 : s 4 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003555 (by clear * - m2 m3 hs1002587; omega) (by clear * - m4 m5 m6 m7 m8 hs1003552; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 g3 g4 w1002585 l1003547 w1003556 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A1003555
    rcases hs1003558 with hs1003558 | hs1003558
    ·
      have l1003559 := L0 (1) (s 4 + q) (by clear * - hs1003558; omega) (by clear * - m4 m5 m6 m7 m8 hs1003552; omega)
      have l1003560 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs1003558; omega) (by clear * - hs1003558; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1003550 l1003553; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1003550 l1003553; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w1002586 l1003548 w1003550 l1003553 w1003557 l1003560; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1003550 l1003553; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1003550 l1003553; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j5 j6 j7 j8 k6 k8 p1 p2 p5 p6 p7 p8 p0 g1 g5 g7 w1002586 l1003548 w1003550 l1003553 w1003556 l1003559; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1003550 l1003553; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j5 j6 j7 j8 k6 k8 p1 p2 p5 p6 p7 p8 p0 g1 g5 g7 w1002586 l1003548 w1003550 l1003553 w1003556 l1003559; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1003550 l1003553; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1003550 w1003551 l1003553 l1003554; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
    ·
      have l1003561 := L0 (1) (s 4 + q) (by clear * - hs1003558; omega) (by clear * - hs1003558; omega)
      have l1003562 := L0 (1) (s 4 + q - 1) (by clear * - hs1003558; omega) (by clear * - hs1003558; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1003550 l1003553; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1003550 l1003553; omega
      have e2 : v 2 = 2 := by clear * - j0 j1 j2 j3 j4 k1 p1 p2 p3 p4 p0 g1 g3 g4 w1002585 l1003547 w1003550 l1003553 w1003556 l1003561; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1003550 l1003553; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w1003550 l1003553; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j5 j6 j7 j8 k6 k8 p1 p2 p5 p6 p7 p8 p0 g1 g5 g7 w1002586 l1003548 w1003550 l1003553 w1003556 l1003561; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1003550 l1003553; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j5 j6 j7 j8 k6 k8 p1 p2 p5 p6 p7 p8 p0 g1 g5 g7 w1002586 l1003548 w1003550 l1003553 w1003556 l1003561; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1003550 l1003553; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1003550 w1003551 l1003553 l1003554; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T38
  ·
    have l1003563 := L0 (1) (s 2 + q) (by clear * - hs1002587; omega) (by clear * - hs1002587; omega)
    have l1003564 := L0 (1) (s 2 + q - 1) (by clear * - hs1002587; omega) (by clear * - hs1002587; omega)
    have A1003565 := loc2t (s 5 + q)
    have w1003566 := Wc (s 5) (s 5 + q) (by ring)
    have w1003567 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1003568 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003565 (by clear * - m2 m3 m4 hs1002587; omega) (by clear * - hq1 m5 m6 m7 m8 m9 hlast hs1002587; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002585 l1003563 w1003567 hR; omega); (next => clear * - j3 j4 p3 p4 p5 g3 g4 w1002585 l1003563 w1003567 hR; omega); (next => clear * - hR; omega)
    clear A1003565
    have l1003569 := L1 (1) (s 5 + q) (by clear * - hs1003568; omega) (by clear * - hs1003568; omega)
    have l1003570 := L1 (1) (s 5 + q - 1) (by clear * - hs1003568; omega) (by clear * - hs1003568; omega)
    have A1003571 := loc2t (s 0 + q)
    have w1003572 := Wc (s 0) (s 0 + q) (by ring)
    have w1003573 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_4_4 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1003571 (by clear * - m5 m6 m7 m8 m9 hlast hs1003568; omega) (by clear * - hq1 hs1002587; omega); clear * - j0 j1 p1 g0 g1 w1003573 hR; omega)

end J10CycleWords
