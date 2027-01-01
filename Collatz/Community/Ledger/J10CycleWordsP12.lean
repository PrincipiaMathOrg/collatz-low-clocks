import Collatz.Community.Ledger.J10CycleWordsLoc3

/-!
# `J = 10` cycle words: generated case analysis, part 12

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+--+---++, -+--+--+--, -+--+--+-+, -+--+--++-, -+--+--+++, -+--+-+--- of the labels `(v 0, …, v 9)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J10CycleWords

set_option maxHeartbeats 4000000

theorem sub3004620 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3004621 := loc2t (s 8 + q)
  have w3004622 := Wc (s 8) (s 8 + q) (by ring)
  have w3004623 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs3004624 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) ∨ s 8 + q = (s 4 + 1 * K) ∨ ((s 6 + 1 * K) < s 8 + q ∧ s 8 + q < (s 7 + 1 * K)) := by have hR := rT_18_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004621 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j8 g8 w3004623 hR; omega); (next => clear * - j8 g8 w3004623 hR; omega); (next => clear * - j9 p9 g9 w3004622 hR; omega); (next => clear * - j0 j8 p0 g0 g8 w3004622 w3004623 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j8 p2 g2 g8 w3004622 w3004623 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p3 g3 g8 w3004622 w3004623 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004623 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004623 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3004623 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3004623 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 p8 g8 w3004622 hR; omega); (next => clear * - j8 p8 g8 w3004622 hR; omega)
  clear A3004621
  rcases hs3004624 with hs3004624 | hs3004624 | hs3004624 | hs3004624 | hs3004624 | hs3004624 | hs3004624
  ·
    have l3004625 := L0 (1) (s 8 + q) (by clear * - hs3004624; omega) (by clear * - hs3004624; omega)
    have l3004626 := L0 (1) (s 8 + q - 1) (by clear * - hs3004624; omega) (by clear * - hs3004624; omega)
    have A3004627 := loc2u (s 1 - q)
    have w3004628 := Wc (s 1 - q) (s 1) (by ring)
    have w3004629 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3004630 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)) ∨ s 1 - q = (s 9 - 1 * K) := by have hR := rU_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004627 (by clear * - hs3004624; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p1 p9 g8 g9 w3004623 l3004626 w3004629 hR; omega); (next => clear * - j1 p1 g1 w3004628 hR; omega); (next => clear * - j1 p1 g1 w3004628 hR; omega)
    clear A3004627
    rcases hs3004630 with hs3004630 | hs3004630
    ·
      have l3004631 := L8 (-1) (s 1 - q) (by clear * - hs3004624; omega) (by clear * - hs3004630; omega)
      have l3004632 := L8 (-1) (s 1 - q - 1) (by clear * - hs3004624; omega) (by clear * - hs3004630; omega)
      have A3004633 := loc2t (s 4 + q)
      have w3004634 := Wc (s 4) (s 4 + q) (by ring)
      have w3004635 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_10_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004633 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 m6 m7 hs3004624; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w3004635 hR; omega); (next => clear * - j4 g4 w3004635 hR; omega); (next => clear * - j2 j3 j6 j7 p2 p3 p4 p6 p7 p8 g2 g3 g6 g7 w3004622 w3004623 l3004625 l3004626 w3004628 l3004631 w3004635 hR; omega); (next => clear * - j4 j6 p6 g4 g6 w3004634 w3004635 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3004634 hR; omega); (next => clear * - j2 j3 j7 p2 p3 p4 p7 p8 g2 g3 g7 w3004622 w3004623 l3004625 l3004626 w3004628 l3004631 w3004635 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3004634 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004622 w3004623 l3004625 l3004626 w3004634 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004628 l3004631 w3004635 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004628 l3004631 w3004635 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w3004622 l3004625 w3004628 l3004631 w3004635 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w3004622 l3004625 w3004628 l3004631 w3004635 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004623 l3004626 w3004634 hR; omega))
    ·
      have l3004636 := L9 (-1) (s 1 - q) (by clear * - hs3004630; omega) (by clear * - m9 hlast hs3004630; omega)
      have l3004637 := L8 (-1) (s 1 - q - 1) (by clear * - hs3004624; omega) (by clear * - hs3004630; omega)
      have A3004638 := loc2t (s 9 + q)
      have w3004639 := Wc (s 9) (s 9 + q) (by ring)
      have w3004640 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      have hs3004641 : s 9 + q = (s 1 + 1 * K) := by clear * - hs3004630; omega
      clear A3004638
      have l3004642 := L1 (1) (s 9 + q) (by clear * - hs3004630; omega) (by clear * - m1 hs3004630; omega)
      have l3004643 := L0 (1) (s 9 + q - 1) (by clear * - m8 hs3004624; omega) (by clear * - hs3004641; omega)
      have A3004644 := loc2t (s 4 + q)
      have w3004645 := Wc (s 4) (s 4 + q) (by ring)
      have w3004646 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3004647 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 9 + 0 * K) := by have hR := rT_10_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004644 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 m6 m7 hs3004624; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w3004646 hR; omega); (next => clear * - j4 g4 w3004646 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j6 p6 g4 g6 w3004645 w3004646 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3004645 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3004645 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3004645 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004622 w3004623 l3004625 l3004626 w3004645 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004622 w3004623 l3004625 l3004626 w3004645 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004628 l3004636 w3004646 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004628 l3004636 w3004646 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004623 l3004626 w3004645 hR; omega)
      clear A3004644
      rcases hs3004647 with hs3004647 | hs3004647
      ·
        have l3004648 := L5 (0) (s 4 + q) (by clear * - hs3004647; omega) (by clear * - hs3004647; omega)
        have l3004649 := L5 (0) (s 4 + q - 1) (by clear * - hs3004647; omega) (by clear * - hs3004647; omega)
        have A3004650 := loc2t (s 0 + q)
        have w3004651 := Wc (s 0) (s 0 + q) (by ring)
        have w3004652 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
        exfalso; (have hR := rT_4_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004650 (by clear * - m9 hlast hs3004641; omega) (by clear * - m0 m1 m2 m3 hs3004647; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w3004651 hR; omega); (next => clear * - j3 j6 j7 p3 p4 p6 p7 p8 g3 g6 g7 w3004623 l3004626 w3004646 l3004649 w3004651 hR; omega); (next => clear * - j3 j6 j7 p3 p4 p6 p7 p8 g3 g6 g7 w3004623 l3004626 w3004646 l3004649 w3004651 hR; omega); (next => clear * - j6 j7 p4 p6 p7 p8 g6 g7 w3004623 l3004626 w3004646 l3004649 w3004651 hR; omega); (next => clear * - j2 j3 p2 p3 p0 g2 g3 w3004628 l3004636 w3004652 hR; omega); (next => clear * - j2 j3 p2 p3 p0 g2 g3 w3004628 l3004636 w3004652 hR; omega); (next => clear * - j2 j3 j6 j7 p2 p3 p4 p6 p7 p8 p0 g2 g3 g6 g7 w3004623 l3004626 w3004628 l3004636 w3004646 l3004649 w3004651 w3004652 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3004623 l3004626 w3004651 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p0 g2 g3 w3004628 l3004636 w3004646 l3004649 w3004652 hR; omega))
      ·
        have l3004653 := L9 (0) (s 4 + q) (by clear * - hs3004647; omega) (by clear * - m9 hlast hs3004647; omega)
        have l3004654 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs3004647; omega) (by clear * - hs3004647; omega)
        have A3004655 := loc2t (s 1 + q)
        have w3004656 := Wc (s 1) (s 1 + q) (by ring)
        have w3004657 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        exfalso; (have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004655 (by clear * - hA m4 m5 m6 m7 hs3004624 hs3004630 hs3004647; omega) (by clear * - hq1 hs3004630; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 p1 p5 p6 p7 p8 g5 g6 g7 w3004623 l3004626 w3004657 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w3004656 w3004657 hR; omega); (next => clear * - j6 j7 p1 p6 p7 p8 g6 g7 w3004623 l3004626 w3004657 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w3004656 w3004657 hR; omega); (next => clear * - j2 j3 j8 p1 p2 p3 p4 g2 g3 g8 w3004623 l3004626 w3004646 l3004654 w3004656 w3004657 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3004628 l3004636 w3004645 l3004653 w3004656 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3004628 l3004636 w3004645 l3004653 w3004656 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004646 l3004654 w3004656 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004646 l3004654 w3004656 hR; omega))
  ·
    have l3004658 := L1 (1) (s 8 + q) (by clear * - hs3004624; omega) (by clear * - m1 hs3004624; omega)
    have l3004659 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs3004624; omega) (by clear * - hs3004624; omega)
    have A3004660 := loc2u (s 1 - q)
    have w3004661 := Wc (s 1 - q) (s 1) (by ring)
    have w3004662 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3004663 : s 1 - q = (s 8 - 1 * K) := by clear * - hs3004624; omega
    clear A3004660
    have l3004664 := L8 (-1) (s 1 - q) (by clear * - hs3004624; omega) (by clear * - m8 hs3004663; omega)
    have l3004665 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs3004624; omega) (by clear * - hs3004624; omega)
    have A3004666 := loc2t (s 4 + q)
    have w3004667 := Wc (s 4) (s 4 + q) (by ring)
    have w3004668 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3004669 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) := by have hR := rT_10_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004666 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 m6 m7 hs3004624; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w3004668 hR; omega); (next => clear * - j4 g4 w3004668 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j6 p6 g4 g6 w3004667 w3004668 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3004667 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3004667 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3004667 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004622 l3004658 w3004668 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004622 l3004658 w3004668 hR; omega); (next => clear * - j2 j3 j9 p2 p3 p4 p9 g2 g3 g9 w3004622 l3004658 w3004668 hR; omega); (next => clear * - j0 j4 p0 g0 g4 w3004667 w3004668 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004623 l3004659 w3004667 hR; omega)
    clear A3004666
    rcases hs3004669 with hs3004669 | hs3004669
    ·
      have l3004670 := L5 (0) (s 4 + q) (by clear * - hs3004669; omega) (by clear * - hs3004669; omega)
      have l3004671 := L5 (0) (s 4 + q - 1) (by clear * - hs3004669; omega) (by clear * - hs3004669; omega)
      have A3004672 := loc2t (s 0 + q)
      have w3004673 := Wc (s 0) (s 0 + q) (by ring)
      have w3004674 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      exfalso; (have hR := rT_4_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004672 (by clear * - m8 m9 hlast hs3004663; omega) (by clear * - m0 m1 m2 m3 hs3004669; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w3004673 hR; omega); (next => clear * - j3 j6 j7 p3 p4 p6 p7 p8 g3 g6 g7 w3004623 l3004659 w3004668 l3004671 w3004673 hR; omega); (next => clear * - j3 j6 j7 p3 p4 p6 p7 p8 g3 g6 g7 w3004623 l3004659 w3004668 l3004671 w3004673 hR; omega); (next => clear * - j6 j7 p4 p6 p7 p8 g6 g7 w3004623 l3004659 w3004668 l3004671 w3004673 hR; omega); (next => clear * - j6 j7 p4 p6 p7 p8 g6 g7 w3004623 l3004659 w3004668 l3004671 w3004673 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w3004673 w3004674 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3004623 l3004659 w3004667 l3004670 w3004673 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3004623 l3004659 w3004673 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3004623 l3004659 w3004673 hR; omega))
    ·
      have l3004675 := L8 (0) (s 4 + q) (by clear * - hs3004669; omega) (by clear * - m8 hs3004669; omega)
      have l3004676 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs3004669; omega) (by clear * - hs3004669; omega)
      have A3004677 := loc2t (s 0 + q)
      have w3004678 := Wc (s 0) (s 0 + q) (by ring)
      have w3004679 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs3004680 : s 0 + q = (s 2 + 0 * K) := by have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004677 (by clear * - m8 m9 hlast hs3004624; omega) (by clear * - hq1 m0 hs3004624; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w3004678 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 j9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g9 w3004623 l3004659 w3004667 l3004675 w3004678 w3004679 hR; omega); (next => clear * - j2 j9 p2 p9 p0 g2 g9 w3004622 l3004658 w3004679 hR; omega); (next => clear * - j4 j9 p4 p9 p0 g4 g9 w3004667 l3004675 w3004679 hR; omega); (next => clear * - j0 j2 j3 p2 p3 g0 g2 g3 w3004622 l3004658 w3004667 l3004675 w3004678 w3004679 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004623 l3004659 w3004678 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3004623 l3004659 w3004678 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w3004623 l3004659 w3004678 hR; omega); (next => clear * - j5 j9 p5 p9 p0 g5 g9 w3004667 l3004675 w3004679 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p9 p0 g5 g6 g9 w3004667 l3004675 w3004679 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p9 p0 g5 g6 g9 w3004667 l3004675 w3004679 hR; omega); (next => clear * - j5 j6 j7 j9 p5 p6 p7 p9 p0 g5 g6 g7 g9 w3004667 l3004675 w3004679 hR; omega)
      clear A3004677
      have l3004681 := L2 (0) (s 0 + q) (by clear * - hs3004680; omega) (by clear * - m2 hs3004680; omega)
      have l3004682 := L1 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs3004624; omega) (by clear * - hs3004680; omega)
      have A3004683 := loc2t (s 1 + q)
      have w3004684 := Wc (s 1) (s 1 + q) (by ring)
      have w3004685 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004683 (by clear * - hA m4 m5 m6 m7 hs3004624 hs3004669; omega) (by clear * - hq1 hs3004624; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 p1 p5 p6 p7 p8 g5 g6 g7 w3004623 l3004659 w3004685 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w3004684 w3004685 hR; omega); (next => clear * - j6 j7 p1 p6 p7 p8 g6 g7 w3004623 l3004659 w3004685 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w3004684 w3004685 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p9 p0 g5 g6 g9 w3004667 l3004675 w3004679 l3004682 w3004684 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w3004668 l3004676 w3004678 l3004681 w3004684 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w3004668 l3004676 w3004678 l3004681 w3004684 hR; omega))
  ·
    have l3004686 := L1 (1) (s 8 + q) (by clear * - hs3004624; omega) (by clear * - hs3004624; omega)
    have l3004687 := L1 (1) (s 8 + q - 1) (by clear * - hs3004624; omega) (by clear * - hs3004624; omega)
    have A3004688 := loc2t (s 0 + q)
    have w3004689 := Wc (s 0) (s 0 + q) (by ring)
    have w3004690 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3004691 : s 0 + q = (s 7 + 0 * K) := by have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004688 (by clear * - m8 m9 hlast hs3004624; omega) (by clear * - hq1 m0 hs3004624; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w3004689 hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3004623 l3004687 w3004690 hR; omega); (next => clear * - j1 j9 p1 p9 p0 g1 g9 w3004622 l3004686 w3004689 w3004690 hR; omega); (next => clear * - j2 j9 p2 p9 p0 g2 g9 w3004622 l3004686 w3004690 hR; omega); (next => clear * - j2 j3 j9 p2 p3 p9 p0 g2 g3 g9 w3004622 l3004686 w3004690 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w3004689 w3004690 hR; omega); (next => clear * - j1 j5 j6 j7 p1 p5 p6 p7 p8 g1 g5 g6 g7 w3004623 l3004687 w3004689 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 p8 g1 g6 g7 w3004623 l3004687 w3004689 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 p8 g1 g6 g7 w3004623 l3004687 w3004689 hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w3004623 l3004687 w3004689 hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w3004623 l3004687 w3004689 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p9 p0 g1 g9 w3004622 l3004686 w3004689 w3004690 hR; omega)
    clear A3004688
    have l3004692 := L7 (0) (s 0 + q) (by clear * - hs3004691; omega) (by clear * - hq1 m0 hs3004624; omega)
    have l3004693 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3004691; omega) (by clear * - hs3004691; omega)
    have A3004694 := loc2t (s 1 + q)
    have w3004695 := Wc (s 1) (s 1 + q) (by ring)
    have w3004696 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3004697 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 hs3004624 hs3004691; omega
    clear A3004694
    have l3004698 := L7 (0) (s 1 + q) (by clear * - hs3004697; omega) (by clear * - hs3004697; omega)
    have l3004699 := L7 (0) (s 1 + q - 1) (by clear * - hs3004697; omega) (by clear * - hs3004697; omega)
    have A3004700 := loc2t (s 2 + q)
    have w3004701 := Wc (s 2) (s 2 + q) (by ring)
    have w3004702 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3004703 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004700 (by clear * - hs3004624 hs3004697; omega) (by clear * - hq1 m2 m3 m4 m5 m6 hs3004691; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j8 p2 g2 g8 w3004623 l3004687 w3004701 hR; omega); (next => clear * - j2 j8 p2 g2 g8 w3004623 l3004687 w3004701 hR; omega); (next => clear * - j2 j9 p2 p9 g2 g9 w3004622 l3004686 w3004701 hR; omega); (next => clear * - j2 j9 p2 p9 g2 g9 w3004622 l3004686 w3004701 hR; omega)
    clear A3004700
    have l3004704 := L7 (0) (s 2 + q) (by clear * - hs3004703; omega) (by clear * - hs3004703; omega)
    have l3004705 := L7 (0) (s 2 + q - 1) (by clear * - hs3004703; omega) (by clear * - hs3004703; omega)
    have A3004706 := loc2t (s 3 + q)
    have w3004707 := Wc (s 3) (s 3 + q) (by ring)
    have w3004708 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004706 (by clear * - m2 hs3004624 hs3004697; omega) (by clear * - m3 m4 m5 m6 hs3004624 hs3004691 hs3004703; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p8 g2 g3 w3004623 l3004687 w3004707 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w3004622 l3004686 w3004707 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w3004622 l3004686 w3004707 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p8 p0 g0 g2 g3 w3004623 l3004687 w3004689 l3004692 w3004707 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p8 p0 g0 g2 g3 w3004623 l3004687 w3004689 l3004692 w3004707 hR; omega))
  ·
    have l3004709 := L2 (1) (s 8 + q) (by clear * - hs3004624; omega) (by clear * - hs3004624; omega)
    have l3004710 := L2 (1) (s 8 + q - 1) (by clear * - hs3004624; omega) (by clear * - hs3004624; omega)
    have A3004711 := loc2t (s 4 + q)
    have w3004712 := Wc (s 4) (s 4 + q) (by ring)
    have w3004713 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3004714 : s 4 + q = (s 1 + 1 * K) := by have hR := rT_10_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004711 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 m6 m7 hs3004624; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w3004713 hR; omega); (next => clear * - j4 g4 w3004713 hR; omega); (next => clear * - j3 j6 j7 p3 p4 p6 p7 p8 g3 g6 g7 w3004623 l3004710 w3004713 hR; omega); (next => clear * - j4 j6 p6 g4 g6 w3004712 w3004713 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3004712 hR; omega); (next => clear * - j3 j7 p3 p4 p7 p8 g3 g7 w3004623 l3004710 w3004713 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3004712 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004622 w3004623 l3004709 l3004710 w3004712 hR; omega); (next => clear * - j3 j5 j6 j7 p3 p4 p5 p6 p7 p8 g3 g5 g6 g7 w3004623 l3004710 w3004712 w3004713 hR; omega); (next => clear * - j3 j8 p3 p4 g3 g8 w3004623 l3004710 w3004713 hR; omega); (next => clear * - j3 j5 j6 j7 p3 p4 p5 p6 p7 p8 g3 g5 g6 g7 w3004623 l3004710 w3004712 w3004713 hR; omega); (next => clear * - j0 j4 p0 g0 g4 w3004712 w3004713 hR; omega); (next => clear * - j3 j5 j6 j7 p3 p4 p5 p6 p7 p8 g3 g5 g6 g7 w3004623 l3004710 w3004712 w3004713 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004713 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004713 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004623 l3004710 w3004712 hR; omega)
    clear A3004711
    have l3004715 := L1 (1) (s 4 + q) (by clear * - hs3004714; omega) (by clear * - m1 hs3004714; omega)
    have l3004716 := L0 (1) (s 4 + q - 1) (by clear * - m0 hs3004714; omega) (by clear * - hs3004714; omega)
    have A3004717 := loc2t (s 0 + q)
    have w3004718 := Wc (s 0) (s 0 + q) (by ring)
    have w3004719 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004717 (by clear * - m8 m9 hlast hs3004624; omega) (by clear * - hq1 m0 hs3004714; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j5 j6 j7 k2 p2 p5 p6 p7 p8 g5 g6 g7 w3004623 l3004710 w3004712 l3004715 w3004718 w3004719 hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3004623 l3004710 w3004719 hR; omega); (next => clear * - j0 j2 j5 j6 j7 k2 p2 p4 p5 p6 p7 p8 g5 g6 g7 w3004623 l3004710 w3004712 w3004713 l3004715 l3004716 w3004719 hR; omega))
  ·
    have l3004720 := L3 (1) (s 8 + q) (by clear * - hs3004624; omega) (by clear * - hs3004624; omega)
    have l3004721 := L3 (1) (s 8 + q - 1) (by clear * - hs3004624; omega) (by clear * - hs3004624; omega)
    have A3004722 := loc2t (s 4 + q)
    have w3004723 := Wc (s 4) (s 4 + q) (by ring)
    have w3004724 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3004725 : s 4 + q = (s 9 + 0 * K) ∨ s 4 + q = (s 1 + 1 * K) := by have hR := rT_10_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004722 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m8 m9 hlast hs3004624; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w3004724 hR; omega); (next => clear * - j4 g4 w3004724 hR; omega); (next => clear * - j6 j7 p4 p6 p7 p8 g6 g7 w3004623 l3004721 w3004724 hR; omega); (next => clear * - j4 j6 p6 g4 g6 w3004723 w3004724 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3004723 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3004723 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w3004723 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004622 w3004623 l3004720 l3004721 w3004723 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004622 w3004623 l3004720 l3004721 w3004723 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 p8 g5 g6 g7 w3004623 l3004721 w3004723 w3004724 hR; omega); (next => clear * - j0 j4 p0 g0 g4 w3004723 w3004724 hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 p8 g5 g6 g7 w3004623 l3004721 w3004723 w3004724 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004724 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004724 hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 p8 g5 g6 g7 w3004623 l3004721 w3004723 w3004724 hR; omega); (next => clear * - j4 p4 g4 w3004723 hR; omega); (next => clear * - j4 p4 g4 w3004723 hR; omega)
    clear A3004722
    rcases hs3004725 with hs3004725 | hs3004725
    ·
      have l3004726 := L9 (0) (s 4 + q) (by clear * - hs3004725; omega) (by clear * - m9 hlast hs3004725; omega)
      have l3004727 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs3004725; omega) (by clear * - hs3004725; omega)
      have A3004728 := loc2t (s 9 + q)
      have w3004729 := Wc (s 9) (s 9 + q) (by ring)
      have w3004730 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      exfalso; (have hR := rT_28_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004728 (by clear * - m8 hs3004624; omega) (by clear * - hq1 hs3004725; omega); clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w3004623 l3004721 w3004723 l3004726 w3004729 hR; omega)
    ·
      have l3004731 := L1 (1) (s 4 + q) (by clear * - hs3004725; omega) (by clear * - m1 hs3004725; omega)
      have l3004732 := L0 (1) (s 4 + q - 1) (by clear * - m0 hs3004725; omega) (by clear * - hs3004725; omega)
      have A3004733 := loc2t (s 0 + q)
      have w3004734 := Wc (s 0) (s 0 + q) (by ring)
      have w3004735 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      exfalso; (have hR := rT_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004733 (by clear * - m8 m9 hlast hs3004624; omega) (by clear * - hq1 m0 hs3004725; omega); clear * - j8 j9 p9 p0 g8 g9 w3004623 l3004721 w3004735 hR; omega)
  ·
    have l3004736 := L4 (1) (s 8 + q) (by clear * - hs3004624; omega) (by clear * - m4 hs3004624; omega)
    have l3004737 := L3 (1) (s 8 + q - 1) (by clear * - m3 hs3004624; omega) (by clear * - hs3004624; omega)
    have A3004738 := loc2t (s 0 + q)
    have w3004739 := Wc (s 0) (s 0 + q) (by ring)
    have w3004740 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3004741 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004738 (by clear * - m8 m9 hlast hs3004624; omega) (by clear * - hq1 m0 m1 m2 m3 hs3004624; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j5 j6 j7 k2 k3 p1 p2 p3 p5 p6 p7 p8 g1 g5 g6 g7 w3004623 l3004737 w3004739 w3004740 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j9 p5 p9 p0 g5 g9 w3004622 l3004736 w3004740 hR; omega); (next => clear * - j5 j9 p5 p9 p0 g5 g9 w3004622 l3004736 w3004740 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p9 p0 g5 g6 g9 w3004622 l3004736 w3004740 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p9 p0 g5 g6 g9 w3004622 l3004736 w3004740 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3004740 hR; omega)
    clear A3004738
    have l3004742 := L5 (0) (s 0 + q) (by clear * - hs3004741; omega) (by clear * - m5 hs3004741; omega)
    have l3004743 := L4 (0) (s 0 + q - 1) (by clear * - m8 m9 hlast hs3004624; omega) (by clear * - hs3004741; omega)
    have A3004744 := loc2t (s 1 + q)
    have w3004745 := Wc (s 1) (s 1 + q) (by ring)
    have w3004746 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3004747 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004744 (by clear * - m0 hs3004741; omega) (by clear * - hq1 m1 m2 m3 hs3004624; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w3004739 l3004742 w3004745 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w3004739 l3004742 w3004745 hR; omega); (next => clear * - j2 j3 p2 p3 p8 g2 g3 w3004623 l3004737 w3004745 hR; omega); (next => clear * - j2 j3 p2 p3 p8 g2 g3 w3004623 l3004737 w3004745 hR; omega)
    clear A3004744
    have l3004748 := L5 (0) (s 1 + q) (by clear * - hs3004747; omega) (by clear * - hs3004747; omega)
    have l3004749 := L5 (0) (s 1 + q - 1) (by clear * - hs3004747; omega) (by clear * - hs3004747; omega)
    have A3004750 := loc2t (s 4 + q)
    have w3004751 := Wc (s 4) (s 4 + q) (by ring)
    have w3004752 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004750 (by clear * - m1 m2 m3 hs3004747; omega) (by clear * - hq1 hs3004624; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004745 l3004748 w3004752 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w3004745 l3004748 w3004752 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w3004745 l3004748 w3004751 w3004752 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p5 p8 g2 g3 g5 w3004623 l3004737 w3004745 l3004748 w3004751 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p5 p8 g2 g3 g5 w3004623 l3004737 w3004745 l3004748 w3004751 hR; omega))
  ·
    have l3004753 := L6 (1) (s 8 + q) (by clear * - hs3004624; omega) (by clear * - hs3004624; omega)
    have l3004754 := L6 (1) (s 8 + q - 1) (by clear * - hs3004624; omega) (by clear * - hs3004624; omega)
    have A3004755 := loc2t (s 0 + q)
    have w3004756 := Wc (s 0) (s 0 + q) (by ring)
    have w3004757 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004755 (by clear * - m8 m9 hlast hs3004624; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 hs3004624; omega); rcases hR with hR | hR | hR; (next => clear * - j8 j9 p9 p0 g8 g9 w3004623 l3004754 w3004757 hR; omega); (next => clear * - j8 j9 p9 p0 g8 g9 w3004623 l3004754 w3004757 hR; omega); (next => clear * - j7 j9 p7 p9 p0 g7 g9 w3004622 l3004753 w3004757 hR; omega))
theorem sub2190 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2191 := loc2t (s 1 + q)
  have w2192 := Wc (s 1) (s 1 + q) (by ring)
  have w2193 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs2194 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ s 1 + q = (s 7 + 0 * K) ∨ ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by have hR := rT_4_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2191 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2193 hR; omega); (next => clear * - j1 g1 w2193 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p3 g1 g3 w2192 w2193 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2192 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2192 w2193 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2192 w2193 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2193 hR; omega); (next => clear * - j1 j8 p8 g1 g8 w2192 w2193 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2193 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2193 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w2192 hR; omega); (next => clear * - j1 p1 g1 w2192 hR; omega)
  clear A2191
  rcases hs2194 with hs2194 | hs2194 | hs2194 | hs2194 | hs2194 | hs2194 | hs2194
  ·
    have l2195 := L2 (0) (s 1 + q) (by clear * - hs2194; omega) (by clear * - hs2194; omega)
    have l2196 := L2 (0) (s 1 + q - 1) (by clear * - hs2194; omega) (by clear * - hs2194; omega)
    have A2197 := loc2t (s 7 + q)
    have w2198 := Wc (s 7) (s 7 + q) (by ring)
    have w2199 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2200 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2197 (by clear * - hq1 hq2; omega) (by clear * - m0 m7 m8 m9 hlast hs2194; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w2199 hR; omega); (next => clear * - j7 g7 w2199 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w2198 w2199 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w2198 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w2198 w2199 hR; omega); (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w2198 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2192 w2193 l2195 l2196 w2198 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2192 w2193 l2195 l2196 w2198 hR; omega); (next => clear * - j1 j7 g1 g7 w2193 l2196 w2198 w2199 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2193 l2196 w2198 hR; omega)
    clear A2197
    have l2201 := L8 (0) (s 7 + q) (by clear * - hs2200; omega) (by clear * - hs2200; omega)
    have l2202 := L8 (0) (s 7 + q - 1) (by clear * - hs2200; omega) (by clear * - hs2200; omega)
    have A2203 := loc2t (s 3 + q)
    have w2204 := Wc (s 3) (s 3 + q) (by ring)
    have w2205 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2203 (by clear * - hA m0 m3 m4 m5 m6 m9 hlast hs2194 hs2200; omega) (by clear * - m3 m4 m5 m6 hs2200; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j7 j9 p1 p3 p9 p0 g0 g3 g7 g9 w2193 l2196 w2199 l2202 w2204 hR; omega); (next => clear * - j0 j3 j9 p1 p3 p9 p0 g0 g3 g9 w2193 l2196 w2204 hR; omega); (next => clear * - j0 j9 p1 p3 p9 p0 g0 g9 w2193 l2196 w2205 hR; omega))
  ·
    have l2206 := L4 (0) (s 1 + q) (by clear * - hs2194; omega) (by clear * - m4 hs2194; omega)
    have l2207 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2194; omega) (by clear * - hs2194; omega)
    have A2208 := loc2u (s 4 - q)
    have w2209 := Wc (s 4 - q) (s 4) (by ring)
    have w2210 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2211 : s 4 - q = (s 1 + 0 * K) := by clear * - hs2194; omega
    clear A2208
    have l2212 := L1 (0) (s 4 - q) (by clear * - hs2194; omega) (by clear * - m1 hs2194; omega)
    have l2213 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2194; omega) (by clear * - hs2194; omega)
    have A2214 := loc2t (s 7 + q)
    have w2215 := Wc (s 7) (s 7 + q) (by ring)
    have w2216 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2217 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) ∨ s 7 + q = (s 1 + 1 * K) := by have hR := rT_16_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2214 (by clear * - hq1 hq2; omega) (by clear * - m0 m7 m8 m9 hlast hs2194; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w2216 hR; omega); (next => clear * - j7 g7 w2216 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w2215 w2216 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w2215 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w2215 w2216 hR; omega); (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w2215 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2192 l2206 w2216 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2192 l2206 w2216 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p1 p3 p8 p9 p0 g8 g9 w2193 l2207 w2215 hR; omega); (next => clear * - j3 j7 p3 g3 g7 w2215 w2216 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2193 l2207 w2215 hR; omega)
    clear A2214
    rcases hs2217 with hs2217 | hs2217
    ·
      have l2218 := L8 (0) (s 7 + q) (by clear * - hs2217; omega) (by clear * - hs2217; omega)
      have l2219 := L8 (0) (s 7 + q - 1) (by clear * - hs2217; omega) (by clear * - hs2217; omega)
      have A2220 := loc2t (s 0 + q)
      have w2221 := Wc (s 0) (s 0 + q) (by ring)
      have w2222 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2223 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_4_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2220 (by clear * - hA m1 m2 m3 m4 m5 m6 m9 hlast hs2194 hs2217; omega) (by clear * - m0 hs2194; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w2221 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p7 p9 p0 g5 g6 g9 w2192 l2206 w2216 l2219 w2222 hR; omega); (next => clear * - j0 j2 j5 j6 j9 k2 p2 p5 p6 p7 p9 p0 g5 g6 g9 w2192 l2206 w2216 l2219 w2221 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j5 j6 j9 k2 k3 p1 p2 p3 p5 p6 p7 p9 p0 g5 g6 g9 w2192 w2193 l2206 l2207 w2216 l2219 w2222 hR; omega)
      clear A2220
      have l2224 := L3 (0) (s 0 + q) (by clear * - hs2223; omega) (by clear * - m0 hs2194; omega)
      have l2225 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2223; omega) (by clear * - hs2223; omega)
      have A2226 := loc2t (s 3 + q)
      have w2227 := Wc (s 3) (s 3 + q) (by ring)
      have w2228 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2226 (by clear * - hA m0 m1 m2 m9 hlast hs2217 hs2223; omega) (by clear * - m3 m4 m5 m6 hs2217; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j3 j5 j6 j9 k2 k3 p1 p2 p3 p5 p6 p7 p9 p0 g5 g6 g9 w2192 w2193 l2206 l2207 w2215 w2216 l2218 l2219 w2227 hR; omega); (next => clear * - j0 j3 j7 j9 k3 p1 p9 p0 g7 g9 w2193 l2207 w2216 l2219 w2228 hR; omega); (next => clear * - j0 j2 j3 j5 j6 j9 k2 k3 p1 p2 p3 p5 p6 p7 p9 p0 g5 g6 g9 w2192 w2193 l2206 l2207 w2216 l2219 w2227 hR; omega))
    ·
      have l2229 := L1 (1) (s 7 + q) (by clear * - hs2217; omega) (by clear * - m1 hs2217; omega)
      have l2230 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs2217; omega) (by clear * - hs2217; omega)
      have A2231 := loc2t (s 4 + q)
      have w2232 := Wc (s 4) (s 4 + q) (by ring)
      have w2233 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2234 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2231 (by clear * - hA m1 m2 m3 hs2194 hs2217; omega) (by clear * - m4 m5 m6 hs2217; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2215 l2229 w2233 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2215 l2229 w2233 hR; omega); (next => clear * - j0 j9 p1 p4 p9 p0 g0 g9 w2193 l2207 w2233 hR; omega); (next => clear * - j0 j9 p1 p4 p9 p0 g0 g9 w2193 l2207 w2233 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2192 l2206 w2232 w2233 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2216 l2230 w2232 hR; omega)
      clear A2231
      have l2235 := L9 (0) (s 4 + q) (by clear * - hs2234; omega) (by clear * - hs2234; omega)
      have l2236 := L9 (0) (s 4 + q - 1) (by clear * - hs2234; omega) (by clear * - hs2234; omega)
      have A2237 := loc2u (s 1 - q)
      have w2238 := Wc (s 1 - q) (s 1) (by ring)
      have w2239 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs2240 : s 1 - q = (s 7 - 1 * K) := by clear * - hs2217; omega
      clear A2237
      have l2241 := L7 (-1) (s 1 - q) (by clear * - hs2240; omega) (by clear * - m7 hs2217; omega)
      have l2242 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs2217; omega) (by clear * - hs2217; omega)
      have A2243 := loc2u (s 7 - q)
      have w2244 := Wc (s 7 - q) (s 7) (by ring)
      have w2245 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
      exfalso; (have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2243 (by clear * - hq1 hs2240; omega) (by clear * - m7 m8 hs2234; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2216 l2230 w2233 l2236 w2245 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2216 l2230 w2233 l2236 w2245 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w2232 w2233 l2235 l2236 w2245 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2215 l2229 w2244 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2215 l2229 w2244 hR; omega))
  ·
    have l2246 := L4 (0) (s 1 + q) (by clear * - hs2194; omega) (by clear * - hs2194; omega)
    have l2247 := L4 (0) (s 1 + q - 1) (by clear * - hs2194; omega) (by clear * - hs2194; omega)
    have A2248 := loc2t (s 7 + q)
    have w2249 := Wc (s 7) (s 7 + q) (by ring)
    have w2250 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_16_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2248 (by clear * - hq1 hq2; omega) (by clear * - m0 m7 m8 m9 hlast hs2194; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w2250 hR; omega); (next => clear * - j7 g7 w2250 hR; omega); (next => clear * - j0 j5 j6 j9 p1 p5 p6 p7 p9 p0 g0 g5 g6 g9 w2193 l2247 w2250 hR; omega); (next => clear * - j0 j5 j6 j8 k8 p1 p5 p6 p7 p8 p0 g5 g6 w2193 l2247 w2249 w2250 hR; omega); (next => clear * - j0 j5 j6 p1 p5 p6 p7 p0 g0 g5 g6 w2193 l2247 w2250 hR; omega); (next => clear * - j0 j5 j6 p1 p5 p6 p7 p0 g0 g5 g6 w2193 l2247 w2250 hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w2193 l2247 w2250 hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w2193 l2247 w2250 hR; omega); (next => clear * - j1 j5 j6 p5 p6 p7 g1 g5 g6 w2193 l2247 w2250 hR; omega); (next => clear * - j1 j5 j6 p5 p6 p7 g1 g5 g6 w2193 l2247 w2250 hR; omega); (next => clear * - j0 j1 j2 j5 j6 j8 j9 k2 p1 p2 p5 p6 p7 p8 p9 p0 g1 g5 g6 g8 g9 w2193 l2247 w2249 w2250 hR; omega); (next => clear * - j3 j7 p3 g3 g7 w2249 w2250 hR; omega); (next => clear * - j0 j2 j3 j8 j9 p1 p2 p3 p8 p9 p0 g0 g2 g3 g8 g9 w2192 w2193 l2246 l2247 w2249 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2193 l2247 w2249 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2250 hR; omega))
  ·
    have l2251 := L5 (0) (s 1 + q) (by clear * - hs2194; omega) (by clear * - hs2194; omega)
    have l2252 := L5 (0) (s 1 + q - 1) (by clear * - hs2194; omega) (by clear * - hs2194; omega)
    have A2253 := loc2t (s 4 + q)
    have w2254 := Wc (s 4) (s 4 + q) (by ring)
    have w2255 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_12_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2253 (by clear * - m1 m2 m3 hs2194; omega) (by clear * - hq1 m4 hs2194; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2192 l2251 w2255 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2192 l2251 w2255 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w2192 l2251 w2254 w2255 hR; omega); (next => clear * - j0 j5 j8 j9 k5 p1 p5 p8 p9 p0 g8 g9 w2193 l2252 w2254 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w2192 l2251 w2254 w2255 hR; omega); (next => clear * - j4 j8 p8 g4 g8 w2254 w2255 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w2192 l2251 w2254 w2255 hR; omega); (next => clear * - j0 j2 j3 j9 p1 p2 p3 p4 p9 p0 g0 g2 g3 g9 w2192 w2193 l2251 l2252 w2255 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2192 w2193 l2251 l2252 w2255 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2192 w2193 l2251 l2252 w2255 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2192 l2251 w2254 hR; omega))
  ·
    have l2256 := L6 (0) (s 1 + q) (by clear * - hs2194; omega) (by clear * - hs2194; omega)
    have l2257 := L6 (0) (s 1 + q - 1) (by clear * - hs2194; omega) (by clear * - hs2194; omega)
    have A2258 := loc2t (s 4 + q)
    have w2259 := Wc (s 4) (s 4 + q) (by ring)
    have w2260 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2258 (by clear * - m1 m2 m3 hs2194; omega) (by clear * - hq1 m4 m5 hs2194; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2192 l2256 w2260 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2192 l2256 w2260 hR; omega); (next => clear * - j2 j3 j5 j6 p2 p3 p4 p5 p6 g2 g3 g5 g6 w2192 l2256 w2259 w2260 hR; omega); (next => clear * - j2 j3 j7 p2 p3 p4 p7 g2 g3 g7 w2192 l2256 w2260 hR; omega); (next => clear * - j2 j3 j5 j6 p2 p3 p4 p5 p6 g2 g3 g5 g6 w2192 l2256 w2259 w2260 hR; omega); (next => clear * - j2 j3 j5 j6 j9 p2 p3 p4 p5 p6 p9 g2 g3 g5 g6 g9 w2192 l2256 w2259 w2260 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2192 w2193 l2256 l2257 w2260 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2192 w2193 l2256 l2257 w2260 hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 g1 g5 g6 w2192 l2256 w2259 hR; omega))
  ·
    have l2261 := L7 (0) (s 1 + q) (by clear * - hs2194; omega) (by clear * - m7 hs2194; omega)
    have l2262 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs2194; omega) (by clear * - hs2194; omega)
    have A2263 := loc2t (s 7 + q)
    have w2264 := Wc (s 7) (s 7 + q) (by ring)
    have w2265 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2263 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2194; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w2265 hR; omega); (next => clear * - j7 g7 w2265 hR; omega); (next => clear * - j0 j9 p1 p7 p9 p0 g0 g9 w2193 l2262 w2265 hR; omega); (next => clear * - j0 j9 p1 p7 p9 p0 g0 g9 w2193 l2262 w2265 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w2264 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w2264 w2265 hR; omega); (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w2264 hR; omega))
  ·
    have l2266 := L9 (0) (s 1 + q) (by clear * - hs2194; omega) (by clear * - hs2194; omega)
    have l2267 := L9 (0) (s 1 + q - 1) (by clear * - hs2194; omega) (by clear * - hs2194; omega)
    have A2268 := loc2t (s 4 + q)
    have w2269 := Wc (s 4) (s 4 + q) (by ring)
    have w2270 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2271 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2268 (by clear * - m1 m2 m3 hs2194; omega) (by clear * - hq1 m4 m5 m6 m7 m8 hs2194; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2192 l2266 w2270 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2192 l2266 w2270 hR; omega); (next => clear * - hR; omega)
    clear A2268
    have l2272 := L0 (1) (s 4 + q) (by clear * - hs2271; omega) (by clear * - hs2271; omega)
    have l2273 := L0 (1) (s 4 + q - 1) (by clear * - hs2271; omega) (by clear * - hs2271; omega)
    have A2274 := loc2t (s 5 + q)
    have w2275 := Wc (s 5) (s 5 + q) (by ring)
    have w2276 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2277 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m4 m5 m6 m7 m8 hs2194 hs2271; omega
    clear A2274
    have l2278 := L0 (1) (s 5 + q) (by clear * - hs2277; omega) (by clear * - hs2277; omega)
    have l2279 := L0 (1) (s 5 + q - 1) (by clear * - hs2277; omega) (by clear * - hs2277; omega)
    have A2280 := loc2t (s 6 + q)
    have w2281 := Wc (s 6) (s 6 + q) (by ring)
    have w2282 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2280 (by clear * - m4 m5 hs2271; omega) (by clear * - hq1 m6 m7 m8 hs2194; omega); clear * - j5 j6 p5 p6 g5 g6 w2269 l2272 w2281 hR; omega)
theorem sub1009689 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1009595 : s 4 + q = (s 7 + 0 * K))
    (hs1009658 : s 7 - q = (s 4 + 0 * K))
    (hs1009665 : s 1 + q = (s 4 + 0 * K))
    (hs1009686 : s 4 - q = (s 1 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1009593 := Wc (s 4) (s 4 + q) (by ring)
  have w1009594 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1009652 := L7 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - m7 hs1009595; omega)
  have l1009653 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs1009595; omega) (by clear * - hs1009595; omega)
  have w1009656 := Wc (s 7 - q) (s 7) (by ring)
  have w1009657 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1009659 := L4 (0) (s 7 - q) (by clear * - hs1009595; omega) (by clear * - m4 hs1009595; omega)
  have l1009660 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs1009595; omega) (by clear * - hs1009595; omega)
  have w1009663 := Wc (s 1) (s 1 + q) (by ring)
  have w1009664 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l1009680 := L4 (0) (s 1 + q) (by clear * - hs1009665; omega) (by clear * - m4 hs1009665; omega)
  have l1009681 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs1009665; omega) (by clear * - hs1009665; omega)
  have w1009684 := Wc (s 4 - q) (s 4) (by ring)
  have w1009685 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1009687 := L1 (0) (s 4 - q) (by clear * - hs1009665; omega) (by clear * - m1 hs1009665; omega)
  have l1009688 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs1009665; omega) (by clear * - hs1009665; omega)
  have A1009690 := loc2t (s 7 + q)
  have w1009691 := Wc (s 7) (s 7 + q) (by ring)
  have w1009692 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1009693 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by have hR := rT_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009690 (by clear * - hA m0 m7 m8 m9 hlast hs1009595 hs1009665; omega) (by clear * - hq1 hs1009595; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 p7 g2 g3 w1009594 l1009653 w1009692 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p7 g2 g3 w1009594 l1009653 w1009692 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 j6 p3 p5 p6 p7 g3 g5 g6 w1009593 l1009652 w1009691 w1009692 hR; omega); (next => clear * - hR; omega)
  clear A1009690
  rcases hs1009693 with hs1009693 | hs1009693
  ·
    have l1009694 := L2 (1) (s 7 + q) (by clear * - hs1009693; omega) (by clear * - hs1009693; omega)
    have l1009695 := L2 (1) (s 7 + q - 1) (by clear * - hs1009693; omega) (by clear * - hs1009693; omega)
    have A1009696 := loc2t (s 0 + q)
    have w1009697 := Wc (s 0) (s 0 + q) (by ring)
    have w1009698 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1009699 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) := by have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009696 (by clear * - m7 m8 m9 hlast hs1009693; omega) (by clear * - m0 hs1009665; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j5 j6 j8 j9 k8 p1 p3 p5 p6 p7 p8 p9 p0 g3 g5 g6 g9 w1009593 l1009652 w1009664 l1009681 w1009692 l1009695 w1009698 hR; omega)
    clear A1009696
    rcases hs1009699 with hs1009699 | hs1009699
    ·
      have l1009700 := L2 (0) (s 0 + q) (by clear * - hs1009699; omega) (by clear * - hs1009699; omega)
      have l1009701 := L2 (0) (s 0 + q - 1) (by clear * - hs1009699; omega) (by clear * - hs1009699; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w1009697 w1009698 l1009700 l1009701; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w1009697 w1009698 l1009700 l1009701; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1009697 w1009698 l1009700 l1009701; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1009697 w1009698 l1009700 l1009701; omega
      have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1009652 l1009653 w1009691 w1009692 l1009694 l1009695; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1009697 w1009698 l1009700 l1009701; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1009697 w1009698 l1009700 l1009701; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w1009691 w1009692 l1009694 l1009695; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1009697 w1009698 l1009700 l1009701; omega
      have e9 : v 9 = 1 := by clear * - j0 j5 j6 j8 j9 k8 p5 p6 p7 p8 p9 p0 g5 g6 g9 w1009593 l1009652 w1009692 l1009695 w1009697 w1009698 l1009700 l1009701; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
    ·
      have l1009702 := L3 (0) (s 0 + q) (by clear * - hs1009699; omega) (by clear * - m0 hs1009665; omega)
      have l1009703 := L2 (0) (s 0 + q - 1) (by clear * - m7 m8 m9 hlast hs1009693; omega) (by clear * - hs1009699; omega)
      have A1009704 := loc2t (s 8 + q)
      have w1009705 := Wc (s 8) (s 8 + q) (by ring)
      have w1009706 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1009707 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 m9 hlast hs1009693 hs1009699; omega
      clear A1009704
      have l1009708 := L2 (1) (s 8 + q) (by clear * - hs1009707; omega) (by clear * - hs1009707; omega)
      have l1009709 := L2 (1) (s 8 + q - 1) (by clear * - hs1009707; omega) (by clear * - hs1009707; omega)
      have A1009710 := loc2t (s 2 + q)
      have w1009711 := Wc (s 2) (s 2 + q) (by ring)
      have w1009712 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1009713 : s 2 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009710 (by clear * - m1 hs1009665; omega) (by clear * - hq1 hs1009693; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009692 l1009695 w1009711 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p3 p4 g2 g3 w1009594 l1009653 w1009712 hR; omega)
      clear A1009710
      rcases hs1009713 with hs1009713 | hs1009713 | hs1009713
      ·
        have l1009714 := L5 (0) (s 2 + q) (by clear * - hs1009713; omega) (by clear * - m5 hs1009713; omega)
        have l1009715 := L4 (0) (s 2 + q - 1) (by clear * - m1 hs1009665; omega) (by clear * - hs1009713; omega)
        have A1009716 := loc2t (s 9 + q)
        have w1009717 := Wc (s 9) (s 9 + q) (by ring)
        have w1009718 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
        have hs1009719 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by clear * - m7 m8 m9 hlast hs1009693 hs1009699; omega
        clear A1009716
        have l1009720 := L2 (1) (s 9 + q) (by clear * - hs1009719; omega) (by clear * - hs1009719; omega)
        have l1009721 := L2 (1) (s 9 + q - 1) (by clear * - hs1009719; omega) (by clear * - hs1009719; omega)
        have A1009722 := loc2u (s 0 - q)
        have w1009723 := Wc (s 0 - q) (s 0) (by ring)
        have w1009724 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
        have hs1009725 : s 0 - q = (s 5 - 1 * K) ∨ ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) := by have hR := rU_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009722 (by clear * - m7 m8 m9 hlast hs1009595; omega) (by clear * - m0 m1 hs1009693; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j3 j5 j6 p1 p3 p5 p6 p7 g3 g5 g6 w1009664 l1009681 w1009692 l1009695 w1009723 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j8 j9 k8 p1 p4 p5 p6 p8 p9 p0 g5 g6 g9 w1009593 w1009594 l1009652 l1009653 w1009664 l1009681 w1009724 hR; omega)
        clear A1009722
        rcases hs1009725 with hs1009725 | hs1009725 | hs1009725
        ·
          have l1009726 := L5 (-1) (s 0 - q) (by clear * - hs1009725; omega) (by clear * - m5 hs1009725; omega)
          have l1009727 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs1009725; omega) (by clear * - hs1009725; omega)
          have e0 : v 0 = -1 := by clear * - j0 j6 p6 p7 g0 g6 w1009692 l1009695 w1009698 l1009703 w1009723 l1009726; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j6 k2 p1 p2 p6 p7 g1 g6 w1009692 l1009695 w1009698 l1009703 w1009723 l1009726; omega
          have e2 : v 2 = -1 := by clear * - j0 j6 k2 p6 p7 g2 g6 w1009692 l1009695 w1009698 l1009703 w1009723 l1009726; omega
          have e3 : v 3 = -1 := by clear * - j3 p3 p4 p7 g3 w1009594 l1009653 w1009692 l1009695; omega
          have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1009652 l1009653 w1009691 w1009692 l1009694 l1009695; omega
          have e5 : v 5 = -1 := by clear * - j0 j6 k5 p6 p7 g5 g6 w1009692 l1009695 w1009698 l1009703 w1009723 l1009726; omega
          have e6 : v 6 = -1 := by clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1009652 w1009691 w1009692 l1009694 l1009695; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1009691 w1009692 l1009694 l1009695; omega
          have e8 : v 8 = -1 := by clear * - j0 j6 k8 p6 p7 g6 g8 w1009692 l1009695 w1009698 l1009703 w1009723 l1009726; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1009698 l1009703 w1009705 l1009708; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
        ·
          have l1009728 := L5 (-1) (s 0 - q) (by clear * - hs1009725; omega) (by clear * - hs1009725; omega)
          have l1009729 := L5 (-1) (s 0 - q - 1) (by clear * - hs1009725; omega) (by clear * - hs1009725; omega)
          have e0 : v 0 = -1 := by clear * - j0 g0 w1009723 w1009724 l1009728 l1009729; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j6 k2 p1 p2 p6 p7 g1 g6 w1009692 l1009695 w1009698 l1009703 w1009723 l1009728; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1009723 w1009724 l1009728 l1009729; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1009723 w1009724 l1009728 l1009729; omega
          have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1009652 l1009653 w1009691 w1009692 l1009694 l1009695; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1009723 w1009724 l1009728 l1009729; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1009723 w1009724 l1009728 l1009729; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1009691 w1009692 l1009694 l1009695; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1009723 w1009724 l1009728 l1009729; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1009698 l1009703 w1009705 l1009708; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
        ·
          have l1009730 := L6 (-1) (s 0 - q) (by clear * - hs1009725; omega) (by clear * - m0 m1 hs1009693; omega)
          have l1009731 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1009725; omega) (by clear * - hs1009725; omega)
          have A1009732 := loc2t (s 3 + q)
          have w1009733 := Wc (s 3) (s 3 + q) (by ring)
          have w1009734 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
          have hs1009735 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hA m0 m3 m7 m8 hs1009595 hs1009665 hs1009719 hs1009725; omega
          clear A1009732
          have l1009736 := L6 (0) (s 3 + q) (by clear * - hs1009735; omega) (by clear * - hs1009735; omega)
          have l1009737 := L6 (0) (s 3 + q - 1) (by clear * - hs1009735; omega) (by clear * - hs1009735; omega)
          have A1009738 := loc2t (s 6 + q)
          have w1009739 := Wc (s 6) (s 6 + q) (by ring)
          have w1009740 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
          have hs1009741 : s 6 + q = (s 0 + 1 * K) := by clear * - hs1009725; omega
          clear A1009738
          have l1009742 := L0 (1) (s 6 + q) (by clear * - hs1009725; omega) (by clear * - m0 hs1009741; omega)
          have l1009743 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1009725; omega) (by clear * - hs1009725; omega)
          have A1009744 := loc2u (s 1 - q)
          have w1009745 := Wc (s 1 - q) (s 1) (by ring)
          have w1009746 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
          exfalso; (have hR := rU_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009744 (by clear * - m0 hs1009725; omega) (by clear * - m1 hs1009693; omega); clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009653 w1009745 hR; omega)
      ·
        have l1009747 := L5 (0) (s 2 + q) (by clear * - hs1009713; omega) (by clear * - hs1009713; omega)
        have l1009748 := L5 (0) (s 2 + q - 1) (by clear * - hs1009713; omega) (by clear * - hs1009713; omega)
        rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p4 p7 g0 w1009594 l1009653 w1009664 l1009681 w1009692 l1009695 w1009698 l1009703; omega) with h1009749 | h1009749
        ·
          have e0 : v 0 = -2 := by clear * - h1009749; omega
          have e1 : v 1 = 2 := by clear * - j0 j1 j2 j5 p1 p2 p4 p5 p7 g2 g5 w1009593 w1009594 l1009652 l1009653 w1009664 l1009681 w1009691 w1009692 l1009694 l1009695 w1009698 l1009703 w1009712 l1009748 h1009749; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w1009711 w1009712 l1009747 l1009748; omega
          have e3 : v 3 = -1 := by clear * - j3 p3 p4 p7 g3 w1009594 l1009653 w1009692 l1009695; omega
          have e4 : v 4 = 2 := by clear * - j0 j2 j4 j5 p1 p4 p5 p7 g2 g5 w1009593 w1009594 l1009652 l1009653 w1009664 l1009681 w1009691 w1009692 l1009694 l1009695 w1009698 l1009703 w1009712 l1009748 h1009749; omega
          have e5 : v 5 = -1 := by clear * - j5 p2 p5 g5 w1009663 l1009680 w1009712 l1009748; omega
          have e6 : v 6 = -1 := by clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1009652 w1009691 w1009692 l1009694 l1009695; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1009691 w1009692 l1009694 l1009695; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1009691 l1009694 w1009705 l1009708; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1009698 l1009703 w1009705 l1009708; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T23
        ·
          have e0 : v 0 = -1 := by clear * - h1009749; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j9 p1 p2 p9 p0 g1 g9 w1009705 l1009708 w1009711 w1009712 l1009747 l1009748 h1009749; omega
          have e2 : v 2 = -1 := by clear * - k2 g2 h1009749; omega
          have e3 : v 3 = -1 := by clear * - k3 g3 h1009749; omega
          have e4 : v 4 = 2 := by clear * - j2 j3 j4 j5 k3 p3 p4 p5 g2 g3 g5 w1009593 l1009652 w1009691 l1009694 w1009712 l1009748 h1009749; omega
          have e5 : v 5 = -1 := by clear * - k5 g5 h1009749; omega
          have e6 : v 6 = -1 := by clear * - k6 g6 h1009749; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1009691 w1009692 l1009694 l1009695; omega
          have e8 : v 8 = -1 := by clear * - k8 g8 h1009749; omega
          have e9 : v 9 = 1 := by clear * - j0 j1 j5 j8 j9 k8 p1 p2 p5 p8 p9 p0 g1 g5 g9 w1009593 l1009652 w1009712 l1009748 h1009749; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
      ·
        have l1009750 := L6 (0) (s 2 + q) (by clear * - hs1009713; omega) (by clear * - hq1 hs1009693; omega)
        have l1009751 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1009713; omega) (by clear * - hs1009713; omega)
        rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p4 p7 g0 w1009594 l1009653 w1009664 l1009681 w1009692 l1009695 w1009698 l1009703; omega) with h1009752 | h1009752
        ·
          have e0 : v 0 = -2 := by clear * - h1009752; omega
          have e1 : v 1 = 2 := by clear * - j0 j1 j2 j5 p1 p2 p4 p5 p7 g2 g5 w1009593 w1009594 l1009652 l1009653 w1009664 l1009681 w1009691 w1009692 l1009694 l1009695 w1009698 l1009703 w1009712 l1009751 h1009752; omega
          have e2 : v 2 = -1 := by clear * - j2 j5 p5 g2 g5 w1009593 l1009652 w1009691 l1009694 w1009712 l1009751; omega
          have e3 : v 3 = -1 := by clear * - j3 p3 p4 p7 g3 w1009594 l1009653 w1009692 l1009695; omega
          have e4 : v 4 = 2 := by clear * - j0 j2 j4 j5 p1 p4 p5 p7 g2 g5 w1009593 w1009594 l1009652 l1009653 w1009664 l1009681 w1009691 w1009692 l1009694 l1009695 w1009698 l1009703 w1009712 l1009751 h1009752; omega
          have e5 : v 5 = -1 := by clear * - j5 p2 p5 g5 w1009663 l1009680 w1009712 l1009751; omega
          have e6 : v 6 = -1 := by clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1009652 w1009691 w1009692 l1009694 l1009695; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1009691 w1009692 l1009694 l1009695; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1009691 l1009694 w1009705 l1009708; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1009698 l1009703 w1009705 l1009708; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T23
        ·
          have e0 : v 0 = -1 := by clear * - h1009752; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j9 k2 p1 p2 p9 p0 g1 g9 w1009705 l1009708 h1009752; omega
          have e2 : v 2 = -1 := by clear * - k2 g2 h1009752; omega
          have e3 : v 3 = -1 := by clear * - k3 g3 h1009752; omega
          have e4 : v 4 = 2 := by clear * - j2 j3 j4 j5 k3 p3 p4 p5 g2 g3 g5 w1009593 l1009652 w1009691 l1009694 w1009712 l1009751 h1009752; omega
          have e5 : v 5 = -1 := by clear * - k5 g5 h1009752; omega
          have e6 : v 6 = -1 := by clear * - k6 g6 h1009752; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1009691 w1009692 l1009694 l1009695; omega
          have e8 : v 8 = -1 := by clear * - k8 g8 h1009752; omega
          have e9 : v 9 = 1 := by clear * - j0 j1 j5 j8 j9 k8 p1 p2 p5 p8 p9 p0 g1 g5 g9 w1009593 l1009652 w1009712 l1009751 h1009752; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
  ·
    have l1009753 := L3 (1) (s 7 + q) (by clear * - hs1009693; omega) (by clear * - hs1009693; omega)
    have l1009754 := L3 (1) (s 7 + q - 1) (by clear * - hs1009693; omega) (by clear * - hs1009693; omega)
    have A1009755 := loc2t (s 0 + q)
    have w1009756 := Wc (s 0) (s 0 + q) (by ring)
    have w1009757 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1009758 : ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) := by clear * - m0 m7 m8 m9 hlast hs1009665 hs1009693; omega
    clear A1009755
    have l1009759 := L3 (0) (s 0 + q) (by clear * - hs1009758; omega) (by clear * - hs1009758; omega)
    have l1009760 := L3 (0) (s 0 + q - 1) (by clear * - hs1009758; omega) (by clear * - hs1009758; omega)
    have A1009761 := loc2t (s 8 + q)
    have w1009762 := Wc (s 8) (s 8 + q) (by ring)
    have w1009763 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1009764 : ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) := by clear * - m7 m8 m9 hlast hs1009693 hs1009758; omega
    clear A1009761
    have l1009765 := L3 (1) (s 8 + q) (by clear * - hs1009764; omega) (by clear * - hs1009764; omega)
    have l1009766 := L3 (1) (s 8 + q - 1) (by clear * - hs1009764; omega) (by clear * - hs1009764; omega)
    have A1009767 := loc2t (s 9 + q)
    have w1009768 := Wc (s 9) (s 9 + q) (by ring)
    have w1009769 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1009770 : ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by clear * - m7 m8 m9 hlast hs1009693 hs1009758; omega
    clear A1009767
    have l1009771 := L3 (1) (s 9 + q) (by clear * - hs1009770; omega) (by clear * - hs1009770; omega)
    have l1009772 := L3 (1) (s 9 + q - 1) (by clear * - hs1009770; omega) (by clear * - hs1009770; omega)
    have A1009773 := loc2u (s 1 - q)
    have w1009774 := Wc (s 1 - q) (s 1) (by ring)
    have w1009775 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (have hR := rU_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009773 (by clear * - m0 m7 m8 m9 hlast hs1009595; omega) (by clear * - m1 m2 hs1009693; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 p1 p2 p3 g0 g2 g3 w1009663 l1009680 w1009757 l1009760 w1009775 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 g0 g2 g3 w1009663 l1009680 w1009757 l1009760 w1009775 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 g0 g2 g3 w1009757 l1009760 w1009774 w1009775 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009653 w1009774 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009653 w1009774 hR; omega))

theorem sub1009682 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1009595 : s 4 + q = (s 7 + 0 * K))
    (hs1009658 : s 7 - q = (s 4 + 0 * K))
    (hs1009665 : s 1 + q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1009593 := Wc (s 4) (s 4 + q) (by ring)
  have w1009594 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1009652 := L7 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - m7 hs1009595; omega)
  have l1009653 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs1009595; omega) (by clear * - hs1009595; omega)
  have w1009656 := Wc (s 7 - q) (s 7) (by ring)
  have w1009657 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1009659 := L4 (0) (s 7 - q) (by clear * - hs1009595; omega) (by clear * - m4 hs1009595; omega)
  have l1009660 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs1009595; omega) (by clear * - hs1009595; omega)
  have w1009663 := Wc (s 1) (s 1 + q) (by ring)
  have w1009664 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l1009680 := L4 (0) (s 1 + q) (by clear * - hs1009665; omega) (by clear * - m4 hs1009665; omega)
  have l1009681 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs1009665; omega) (by clear * - hs1009665; omega)
  have A1009683 := loc2u (s 4 - q)
  have w1009684 := Wc (s 4 - q) (s 4) (by ring)
  have w1009685 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs1009686 : s 4 - q = (s 1 + 0 * K) := by clear * - hs1009665; omega
  clear A1009683
  have l1009687 := L1 (0) (s 4 - q) (by clear * - hs1009665; omega) (by clear * - m1 hs1009665; omega)
  have l1009688 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs1009665; omega) (by clear * - hs1009665; omega)
  exact sub1009689 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1009595 hs1009658 hs1009665 hs1009686

theorem sub1009778 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1009595 : s 4 + q = (s 7 + 0 * K))
    (hs1009658 : s 7 - q = (s 4 + 0 * K))
    (hs1009665 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1009593 := Wc (s 4) (s 4 + q) (by ring)
  have w1009594 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1009652 := L7 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - m7 hs1009595; omega)
  have l1009653 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs1009595; omega) (by clear * - hs1009595; omega)
  have w1009656 := Wc (s 7 - q) (s 7) (by ring)
  have w1009657 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1009659 := L4 (0) (s 7 - q) (by clear * - hs1009595; omega) (by clear * - m4 hs1009595; omega)
  have l1009660 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs1009595; omega) (by clear * - hs1009595; omega)
  have w1009663 := Wc (s 1) (s 1 + q) (by ring)
  have w1009664 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l1009776 := L4 (0) (s 1 + q) (by clear * - hs1009665; omega) (by clear * - hs1009665; omega)
  have l1009777 := L4 (0) (s 1 + q - 1) (by clear * - hs1009665; omega) (by clear * - hs1009665; omega)
  have A1009779 := loc2t (s 2 + q)
  have w1009780 := Wc (s 2) (s 2 + q) (by ring)
  have w1009781 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1009782 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009779 (by clear * - m1 hs1009665; omega) (by clear * - m2 m3 hs1009595; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p2 p5 g1 g5 w1009664 l1009777 w1009781 hR; omega); (next => clear * - j1 j5 p2 p5 g1 g5 w1009664 l1009777 w1009781 hR; omega); (next => clear * - j2 j3 p3 p4 g2 g3 w1009594 l1009653 w1009781 hR; omega)
  clear A1009779
  rcases hs1009782 with hs1009782 | hs1009782
  ·
    have l1009783 := L4 (0) (s 2 + q) (by clear * - hs1009782; omega) (by clear * - hs1009782; omega)
    have l1009784 := L4 (0) (s 2 + q - 1) (by clear * - hs1009782; omega) (by clear * - hs1009782; omega)
    have A1009785 := loc2t (s 7 + q)
    have w1009786 := Wc (s 7) (s 7 + q) (by ring)
    have w1009787 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1009788 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by have hR := rT_16_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009785 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1009595; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1009652 w1009787 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1009652 w1009787 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j8 k8 p1 p5 p6 p7 p8 p0 g5 g6 w1009664 l1009777 w1009786 w1009787 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p7 p0 g0 g2 g3 w1009594 l1009653 w1009663 w1009664 l1009776 l1009777 w1009787 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p7 p0 g0 g2 g3 w1009594 l1009653 w1009663 w1009664 l1009776 l1009777 w1009787 hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w1009664 l1009777 w1009787 hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w1009664 l1009777 w1009787 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p7 g2 g3 w1009594 l1009653 w1009787 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p7 g2 g3 w1009594 l1009653 w1009787 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009780 l1009783 w1009787 hR; omega); (next => clear * - j3 j5 j6 p3 p5 p6 p7 g3 g5 g6 w1009593 l1009652 w1009786 w1009787 hR; omega); (next => clear * - hR; omega)
    clear A1009785
    rcases hs1009788 with hs1009788 | hs1009788
    ·
      have l1009789 := L8 (0) (s 7 + q) (by clear * - hs1009788; omega) (by clear * - hs1009788; omega)
      have l1009790 := L8 (0) (s 7 + q - 1) (by clear * - hs1009788; omega) (by clear * - hs1009788; omega)
      have A1009791 := loc2t (s 0 + q)
      have w1009792 := Wc (s 0) (s 0 + q) (by ring)
      have w1009793 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1009794 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m5 m6 m9 hlast hs1009595 hs1009782 hs1009788; omega
      clear A1009791
      have l1009795 := L4 (0) (s 0 + q) (by clear * - hs1009794; omega) (by clear * - hs1009794; omega)
      have l1009796 := L4 (0) (s 0 + q - 1) (by clear * - hs1009794; omega) (by clear * - hs1009794; omega)
      have A1009797 := loc2t (s 9 + q)
      have w1009798 := Wc (s 9) (s 9 + q) (by ring)
      have w1009799 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      exfalso; (have hR := rT_30_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009797 (by clear * - hA m5 m6 hs1009595 hs1009782 hs1009788; omega) (by clear * - m0 m1 m9 hlast hs1009782; omega); clear * - j5 j6 p5 p6 p7 p9 g5 g6 w1009787 l1009790 w1009799 hR; omega)
    ·
      have l1009800 := L3 (1) (s 7 + q) (by clear * - hs1009788; omega) (by clear * - hs1009788; omega)
      have l1009801 := L3 (1) (s 7 + q - 1) (by clear * - hs1009788; omega) (by clear * - hs1009788; omega)
      have A1009802 := loc2t (s 0 + q)
      have w1009803 := Wc (s 0) (s 0 + q) (by ring)
      have w1009804 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1009805 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009802 (by clear * - m7 m8 m9 hlast hs1009788; omega) (by clear * - m0 m1 hs1009782; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j3 p1 p2 p3 g0 g2 g3 w1009663 w1009664 l1009776 l1009777 w1009804 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 g0 g2 g3 w1009663 w1009664 l1009776 l1009777 w1009804 hR; omega); (next => clear * - hR; omega)
      clear A1009802
      have l1009806 := L4 (0) (s 0 + q) (by clear * - hs1009805; omega) (by clear * - hs1009805; omega)
      have l1009807 := L4 (0) (s 0 + q - 1) (by clear * - hs1009805; omega) (by clear * - hs1009805; omega)
      have A1009808 := loc2t (s 8 + q)
      have w1009809 := Wc (s 8) (s 8 + q) (by ring)
      have w1009810 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1009811 : ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) := by have hR := rT_28_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009808 (by clear * - m7 hs1009788; omega) (by clear * - m0 m1 m8 m9 hlast hs1009782; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j3 j8 p2 p3 p8 g2 g3 g8 w1009663 l1009776 w1009786 l1009800 w1009809 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p8 g2 g3 g8 w1009663 l1009776 w1009786 l1009800 w1009809 hR; omega)
      clear A1009808
      have l1009812 := L3 (1) (s 8 + q) (by clear * - hs1009811; omega) (by clear * - hs1009811; omega)
      have l1009813 := L3 (1) (s 8 + q - 1) (by clear * - hs1009811; omega) (by clear * - hs1009811; omega)
      have A1009814 := loc2t (s 9 + q)
      have w1009815 := Wc (s 9) (s 9 + q) (by ring)
      have w1009816 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      have hs1009817 : s 9 + q = (s 4 + 1 * K) := by have hR := rT_28_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009814 (by clear * - m7 m8 hs1009788; omega) (by clear * - m0 m1 m9 hlast hs1009782; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1009663 w1009664 l1009776 l1009777 w1009815 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 j8 p2 p3 p8 p9 g2 g3 g8 w1009663 l1009776 w1009786 l1009800 w1009816 hR; omega)
      clear A1009814
      have l1009818 := L4 (1) (s 9 + q) (by clear * - hs1009817; omega) (by clear * - m0 m1 m9 hlast hs1009782; omega)
      have l1009819 := L3 (1) (s 9 + q - 1) (by clear * - m7 m8 hs1009788; omega) (by clear * - hs1009817; omega)
      have A1009820 := loc2u (s 1 - q)
      have w1009821 := Wc (s 1 - q) (s 1) (by ring)
      have w1009822 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs1009823 : ((s 4 - 1 * K) < s 1 - q ∧ s 1 - q < (s 5 - 1 * K)) := by have hR := rU_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009820 (by clear * - hq1 m0 hs1009805; omega) (by clear * - m1 m2 hs1009788; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1009664 l1009777 w1009821 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1009664 l1009777 w1009821 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009653 w1009821 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009653 w1009821 hR; omega)
      clear A1009820
      have l1009824 := L4 (-1) (s 1 - q) (by clear * - hs1009823; omega) (by clear * - hs1009823; omega)
      have l1009825 := L4 (-1) (s 1 - q - 1) (by clear * - hs1009823; omega) (by clear * - hs1009823; omega)
      have A1009826 := loc2u (s 0 - q)
      have w1009827 := Wc (s 0 - q) (s 0) (by ring)
      have w1009828 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      have hs1009829 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) := by clear * - m0 m7 m8 m9 hlast hs1009595 hs1009823; omega
      clear A1009826
      have l1009830 := L4 (-1) (s 0 - q) (by clear * - hs1009829; omega) (by clear * - hs1009829; omega)
      have l1009831 := L4 (-1) (s 0 - q - 1) (by clear * - hs1009829; omega) (by clear * - hs1009829; omega)
      have A1009832 := loc2u (s 4 - q)
      have w1009833 := Wc (s 4 - q) (s 4) (by ring)
      have w1009834 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs1009835 : s 4 - q = (s 9 - 1 * K) := by clear * - hs1009817; omega
      clear A1009832
      have l1009836 := L9 (-1) (s 4 - q) (by clear * - hs1009817; omega) (by clear * - hs1009805; omega)
      have l1009837 := L8 (-1) (s 4 - q - 1) (by clear * - hs1009811; omega) (by clear * - hs1009817; omega)
      have A1009838 := loc2u (s 8 - q)
      have w1009839 := Wc (s 8 - q) (s 8) (by ring)
      have w1009840 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
      exfalso; (have hR := rU_30_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009838 (by clear * - m7 hs1009595; omega) (by clear * - m0 m8 m9 hlast hs1009823; omega); clear * - j2 j3 j8 p2 p3 p8 g2 g3 g8 w1009663 l1009776 w1009786 l1009800 w1009839 hR; omega)
  ·
    have l1009841 := L5 (0) (s 2 + q) (by clear * - hs1009782; omega) (by clear * - m5 hs1009782; omega)
    have l1009842 := L4 (0) (s 2 + q - 1) (by clear * - m1 hs1009665; omega) (by clear * - hs1009782; omega)
    have A1009843 := loc2u (s 5 - q)
    have w1009844 := Wc (s 5 - q) (s 5) (by ring)
    have w1009845 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs1009846 : s 5 - q = (s 2 + 0 * K) := by clear * - hs1009782; omega
    clear A1009843
    have l1009847 := L2 (0) (s 5 - q) (by clear * - hs1009782; omega) (by clear * - m2 hs1009782; omega)
    have l1009848 := L1 (0) (s 5 - q - 1) (by clear * - hs1009665; omega) (by clear * - hs1009782; omega)
    have A1009849 := loc2u (s 9 - q)
    have w1009850 := Wc (s 9 - q) (s 9) (by ring)
    have w1009851 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs1009852 : ((s 4 + 0 * K) < s 9 - q ∧ s 9 - q < (s 5 + 0 * K)) ∨ ((s 7 + 0 * K) < s 9 - q ∧ s 9 - q < (s 8 + 0 * K)) := by have hR := rU_30_38 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009849 (by clear * - m7 m8 hs1009595; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j5 p1 p5 p0 g0 g5 w1009664 l1009777 w1009850 hR; omega); (next => clear * - j0 j5 p1 p5 p0 g0 g5 w1009664 l1009777 w1009850 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009594 l1009653 w1009663 w1009664 l1009776 l1009777 w1009850 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009594 l1009653 w1009663 w1009664 l1009776 l1009777 w1009850 hR; omega); (next => clear * - j0 j5 j6 j8 k8 p1 p5 p6 p8 p9 p0 g5 g6 w1009664 l1009777 w1009850 w1009851 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 p1 p8 p0 g0 g8 w1009593 l1009652 w1009664 l1009777 w1009850 hR; omega); (next => clear * - j0 j8 p1 p8 p0 g0 g8 w1009593 l1009652 w1009664 l1009777 w1009850 hR; omega)
    clear A1009849
    rcases hs1009852 with hs1009852 | hs1009852
    ·
      have l1009853 := L4 (0) (s 9 - q) (by clear * - hs1009852; omega) (by clear * - hs1009852; omega)
      have l1009854 := L4 (0) (s 9 - q - 1) (by clear * - hs1009852; omega) (by clear * - hs1009852; omega)
      have A1009855 := loc2t (s 7 + q)
      have w1009856 := Wc (s 7) (s 7 + q) (by ring)
      have w1009857 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (have hR := rT_20_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009855 (by clear * - m5 m6 hs1009852; omega) (by clear * - hq1 hs1009595; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 p1 p2 p3 p4 p7 p0 g0 g2 g3 w1009594 l1009653 w1009663 w1009664 l1009776 l1009777 w1009857 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p7 p0 g0 g2 g3 w1009594 l1009653 w1009663 w1009664 l1009776 l1009777 w1009857 hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w1009664 l1009777 w1009857 hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w1009664 l1009777 w1009857 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p7 g2 g3 w1009594 l1009653 w1009857 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p7 g2 g3 w1009594 l1009653 w1009857 hR; omega); (next => clear * - j0 j1 j2 j5 j6 k2 p1 p2 p5 p6 p7 p0 g1 g5 g6 w1009664 l1009777 w1009850 l1009853 w1009857 hR; omega); (next => clear * - j3 j5 j6 p3 p5 p6 p7 g3 g5 g6 w1009593 l1009652 w1009856 w1009857 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p8 p9 g2 g3 g8 w1009663 l1009776 w1009851 l1009854 w1009856 hR; omega))
    ·
      have l1009858 := L7 (0) (s 9 - q) (by clear * - hs1009852; omega) (by clear * - hs1009852; omega)
      have l1009859 := L7 (0) (s 9 - q - 1) (by clear * - hs1009852; omega) (by clear * - hs1009852; omega)
      have A1009860 := loc2t (s 0 + q)
      have w1009861 := Wc (s 0) (s 0 + q) (by ring)
      have w1009862 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1009863 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by clear * - hA m0 m5 m6 m9 hlast hs1009595 hs1009665 hs1009852; omega
      clear A1009860
      have l1009864 := L4 (0) (s 0 + q) (by clear * - hs1009863; omega) (by clear * - hs1009863; omega)
      have l1009865 := L4 (0) (s 0 + q - 1) (by clear * - hs1009863; omega) (by clear * - hs1009863; omega)
      have A1009866 := loc2t (s 6 + q)
      have w1009867 := Wc (s 6) (s 6 + q) (by ring)
      have w1009868 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009866 (by clear * - hA m0 m5 m6 m9 hlast hs1009665 hs1009852; omega) (by clear * - m6 hs1009852; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009594 l1009653 w1009663 w1009664 l1009776 l1009777 w1009850 l1009858 w1009867 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w1009664 l1009777 w1009850 l1009858 w1009868 hR; omega); (next => clear * - j0 j5 j6 p1 p5 p6 p9 p0 g0 g5 g6 w1009664 l1009777 w1009850 w1009851 l1009858 l1009859 w1009867 hR; omega))

theorem sub1009661 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1009595 : s 4 + q = (s 7 + 0 * K))
    (hs1009658 : s 7 - q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1009593 := Wc (s 4) (s 4 + q) (by ring)
  have w1009594 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1009652 := L7 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - m7 hs1009595; omega)
  have l1009653 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs1009595; omega) (by clear * - hs1009595; omega)
  have w1009656 := Wc (s 7 - q) (s 7) (by ring)
  have w1009657 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l1009659 := L4 (0) (s 7 - q) (by clear * - hs1009595; omega) (by clear * - m4 hs1009595; omega)
  have l1009660 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs1009595; omega) (by clear * - hs1009595; omega)
  have A1009662 := loc2t (s 1 + q)
  have w1009663 := Wc (s 1) (s 1 + q) (by ring)
  have w1009664 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1009665 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009662 (by clear * - hq1 hq2; omega) (by clear * - m1 m2 m3 hs1009595; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w1009664 hR; omega); (next => clear * - j1 g1 w1009664 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p3 g1 g3 w1009663 w1009664 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1009663 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1009663 w1009664 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009653 w1009663 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009653 w1009663 hR; omega)
  clear A1009662
  rcases hs1009665 with hs1009665 | hs1009665 | hs1009665 | hs1009665
  ·
    have l1009666 := L2 (0) (s 1 + q) (by clear * - hs1009665; omega) (by clear * - hs1009665; omega)
    have l1009667 := L2 (0) (s 1 + q - 1) (by clear * - hs1009665; omega) (by clear * - hs1009665; omega)
    have A1009668 := loc2t (s 7 + q)
    have w1009669 := Wc (s 7) (s 7 + q) (by ring)
    have w1009670 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1009671 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009668 (by clear * - hA m3 m4 m5 m6 hs1009595 hs1009665; omega) (by clear * - m0 m7 m8 m9 hlast hs1009665; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p3 p4 p7 g1 g3 w1009594 l1009653 w1009664 l1009667 w1009670 hR; omega); (next => clear * - j1 j3 p3 p4 p7 g1 g3 w1009594 l1009653 w1009664 l1009667 w1009670 hR; omega); (next => clear * - hR; omega)
    clear A1009668
    have l1009672 := L2 (1) (s 7 + q) (by clear * - hs1009671; omega) (by clear * - hs1009671; omega)
    have l1009673 := L2 (1) (s 7 + q - 1) (by clear * - hs1009671; omega) (by clear * - hs1009671; omega)
    have A1009674 := loc2t (s 0 + q)
    have w1009675 := Wc (s 0) (s 0 + q) (by ring)
    have w1009676 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1009677 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - m0 m7 m8 m9 hlast hs1009665 hs1009671; omega
    clear A1009674
    have l1009678 := L2 (0) (s 0 + q) (by clear * - hs1009677; omega) (by clear * - hs1009677; omega)
    have l1009679 := L2 (0) (s 0 + q - 1) (by clear * - hs1009677; omega) (by clear * - hs1009677; omega)
    have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1009664 l1009667 w1009676 l1009679; omega
    have e1 : v 1 = 1 := by clear * - j1 g1 w1009663 w1009664 l1009666 l1009667; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w1009664 l1009667 w1009676 l1009679; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w1009664 l1009667 w1009676 l1009679; omega
    have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1009652 l1009653 w1009669 w1009670 l1009672 l1009673; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w1009664 l1009667 w1009676 l1009679; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w1009664 l1009667 w1009676 l1009679; omega
    have e7 : v 7 = 1 := by clear * - j7 g7 w1009669 w1009670 l1009672 l1009673; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1009664 l1009667 w1009676 l1009679; omega
    have e9 : v 9 = 1 := by clear * - j0 j5 j6 j8 j9 k8 p1 p5 p6 p7 p8 p9 p0 g5 g6 g9 w1009593 l1009652 w1009664 l1009667 w1009670 l1009673 w1009676 l1009679; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
  ·
    have l1009680 := L4 (0) (s 1 + q) (by clear * - hs1009665; omega) (by clear * - m4 hs1009665; omega)
    have l1009681 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs1009665; omega) (by clear * - hs1009665; omega)
    exact sub1009682 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1009595 hs1009658 hs1009665
  ·
    have l1009776 := L4 (0) (s 1 + q) (by clear * - hs1009665; omega) (by clear * - hs1009665; omega)
    have l1009777 := L4 (0) (s 1 + q - 1) (by clear * - hs1009665; omega) (by clear * - hs1009665; omega)
    exact sub1009778 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1009595 hs1009658 hs1009665
  ·
    have l1009869 := L5 (0) (s 1 + q) (by clear * - hs1009665; omega) (by clear * - hs1009665; omega)
    have l1009870 := L5 (0) (s 1 + q - 1) (by clear * - hs1009665; omega) (by clear * - hs1009665; omega)
    have A1009871 := loc2u (s 4 - q)
    have w1009872 := Wc (s 4 - q) (s 4) (by ring)
    have w1009873 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs1009874 : s 4 - q = (s 9 - 1 * K) := by have hR := rU_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009871 (by clear * - hq1 hs1009595; omega) (by clear * - m4 hs1009665; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w1009593 l1009652 w1009663 l1009869 w1009873 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w1009593 l1009652 w1009663 l1009869 w1009873 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w1009663 l1009869 w1009872 w1009873 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009663 w1009664 l1009869 l1009870 w1009873 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009663 w1009664 l1009869 l1009870 w1009873 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w1009663 l1009869 w1009872 hR; omega)
    clear A1009871
    have l1009875 := L9 (-1) (s 4 - q) (by clear * - hs1009874; omega) (by clear * - m9 hlast hs1009874; omega)
    have l1009876 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hs1009874; omega) (by clear * - hs1009874; omega)
    have A1009877 := loc2t (s 0 + q)
    have w1009878 := Wc (s 0) (s 0 + q) (by ring)
    have w1009879 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1009880 : s 0 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009877 (by clear * - m9 hlast hs1009874; omega) (by clear * - m0 hs1009665; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j5 p1 p5 g1 g5 w1009663 l1009869 w1009878 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A1009877
    rcases hs1009880 with hs1009880 | hs1009880
    ·
      have l1009881 := L5 (0) (s 0 + q) (by clear * - hs1009880; omega) (by clear * - m0 hs1009665; omega)
      have l1009882 := L4 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1009874; omega) (by clear * - hs1009880; omega)
      have A1009883 := loc2t (s 9 + q)
      have w1009884 := Wc (s 9) (s 9 + q) (by ring)
      have w1009885 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      have hs1009886 : s 9 + q = (s 4 + 1 * K) := by clear * - hs1009874; omega
      clear A1009883
      have l1009887 := L4 (1) (s 9 + q) (by clear * - hs1009874; omega) (by clear * - m4 hs1009874; omega)
      have l1009888 := L3 (1) (s 9 + q - 1) (by clear * - m3 hs1009874; omega) (by clear * - hs1009886; omega)
      have A1009889 := loc2u (s 0 - q)
      have w1009890 := Wc (s 0 - q) (s 0) (by ring)
      have w1009891 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      have hs1009892 : ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) ∨ ((s 7 - 1 * K) < s 0 - q ∧ s 0 - q < (s 8 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_12_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009889 (by clear * - hq1 hs1009880; omega) (by clear * - m0 m1 m2 m3 hs1009874; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 g0 g2 g3 w1009594 l1009653 w1009663 w1009664 l1009869 l1009870 w1009891 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 g0 g2 g3 w1009594 l1009653 w1009663 w1009664 l1009869 l1009870 w1009891 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 g0 g2 g3 w1009663 w1009664 l1009869 l1009870 w1009873 l1009876 w1009891 hR; omega)
      clear A1009889
      rcases hs1009892 with hs1009892 | hs1009892 | hs1009892 | hs1009892
      ·
        have l1009893 := L5 (-1) (s 0 - q) (by clear * - hs1009892; omega) (by clear * - hs1009892; omega)
        have l1009894 := L5 (-1) (s 0 - q - 1) (by clear * - hs1009892; omega) (by clear * - hs1009892; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1009664 l1009870 w1009891 l1009894; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1009663 w1009664 l1009869 l1009870; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w1009664 l1009870 w1009891 l1009894; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w1009664 l1009870 w1009891 l1009894; omega
        have e4 : v 4 = 2 := by clear * - j0 j2 j3 j4 j5 j8 k8 p1 p2 p3 p4 p5 p8 g2 g3 g5 w1009593 l1009652 w1009663 w1009664 l1009869 l1009870 w1009873 l1009876 w1009891 l1009894; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w1009664 l1009870 w1009891 l1009894; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w1009664 l1009870 w1009891 l1009894; omega
        have e7 : v 7 = 1 := by clear * - j0 j2 j3 j6 j7 j8 k6 k8 p1 p2 p3 p4 p6 p7 p8 g2 g3 g7 w1009663 w1009664 l1009869 l1009870 w1009873 l1009876 w1009891 l1009894; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1009664 l1009870 w1009891 l1009894; omega
        have e9 : v 9 = 1 := by clear * - j0 j5 j8 j9 k8 p1 p5 p8 p9 p0 g5 g9 w1009593 l1009652 w1009664 l1009870 w1009891 l1009894; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
      ·
        have l1009895 := L6 (-1) (s 0 - q) (by clear * - hs1009892; omega) (by clear * - m6 hs1009892; omega)
        have l1009896 := L5 (-1) (s 0 - q - 1) (by clear * - hs1009665 hs1009892; omega) (by clear * - hs1009892; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1009664 l1009870 w1009891 l1009896; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1009663 w1009664 l1009869 l1009870; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w1009664 l1009870 w1009891 l1009896; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w1009664 l1009870 w1009891 l1009896; omega
        have e4 : v 4 = 2 := by clear * - j0 j2 j3 j4 j5 j8 k8 p1 p2 p3 p4 p5 p8 g2 g3 g5 w1009593 l1009652 w1009663 w1009664 l1009869 l1009870 w1009873 l1009876 w1009891 l1009896; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w1009664 l1009870 w1009891 l1009896; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w1009664 l1009870 w1009891 l1009896; omega
        have e7 : v 7 = 1 := by clear * - j0 j2 j3 j7 j8 k8 p1 p2 p3 p4 p7 p8 g2 g3 g7 w1009663 w1009664 l1009869 l1009870 w1009873 l1009876 w1009890 w1009891 l1009895 l1009896; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1009664 l1009870 w1009891 l1009896; omega
        have e9 : v 9 = 1 := by clear * - j0 j5 j8 j9 k8 p1 p5 p8 p9 p0 g5 g9 w1009593 l1009652 w1009664 l1009870 w1009891 l1009896; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
      ·
        have l1009897 := L7 (-1) (s 0 - q) (by clear * - hs1009892; omega) (by clear * - hs1009892; omega)
        have l1009898 := L7 (-1) (s 0 - q - 1) (by clear * - hs1009892; omega) (by clear * - hs1009892; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w1009890 w1009891 l1009897 l1009898; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1009663 w1009664 l1009869 l1009870; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1009890 w1009891 l1009897 l1009898; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w1009890 w1009891 l1009897 l1009898; omega
        have e4 : v 4 = 2 := by clear * - j0 j2 j3 j4 j5 j8 k5 k8 p1 p2 p3 p4 p5 p8 g2 g3 g5 w1009663 w1009664 l1009869 l1009870 w1009873 l1009876 w1009890 w1009891 l1009897 l1009898; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1009890 w1009891 l1009897 l1009898; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1009890 w1009891 l1009897 l1009898; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j6 j7 k6 p1 p6 p7 g1 g7 w1009663 l1009869 w1009890 w1009891 l1009897 l1009898; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 g8 w1009890 w1009891 l1009897 l1009898; omega
        have e9 : v 9 = 1 := by clear * - j0 j8 j9 k8 p8 p9 p0 g9 w1009890 w1009891 l1009897 l1009898; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
      ·
        have l1009899 := L8 (-1) (s 0 - q) (by clear * - hs1009892; omega) (by clear * - m0 m1 m2 m3 hs1009886; omega)
        have l1009900 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1009892; omega) (by clear * - hs1009892; omega)
        have A1009901 := loc2t (s 5 + q)
        have w1009902 := Wc (s 5) (s 5 + q) (by ring)
        have w1009903 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        have hs1009904 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_19_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009901 (by clear * - hA m7 hs1009595 hs1009874 hs1009880 hs1009892; omega) (by clear * - hq1 hs1009880; omega); rcases hR with hR | hR; (next => clear * - j2 j3 j5 p2 p3 p4 g2 g3 g5 w1009663 l1009869 w1009873 l1009876 w1009903 hR; omega); (next => clear * - hR; omega)
        clear A1009901
        have l1009905 := L9 (0) (s 5 + q) (by clear * - hs1009904; omega) (by clear * - hs1009904; omega)
        have l1009906 := L9 (0) (s 5 + q - 1) (by clear * - hs1009904; omega) (by clear * - hs1009904; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1009664 l1009870 w1009902 l1009905; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1009663 w1009664 l1009869 l1009870; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w1009664 l1009870 w1009902 l1009905; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w1009664 l1009870 w1009902 l1009905; omega
        have e4 : v 4 = 2 := by clear * - j2 j3 j4 j5 p1 p2 p3 p4 p5 g2 g3 g5 w1009663 w1009664 l1009869 l1009870 w1009872 w1009873 l1009875 l1009876 w1009890 l1009899 w1009902 l1009905; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1009664 l1009870 w1009902 l1009905; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p1 p0 g6 w1009664 l1009870 w1009902 l1009905; omega
        have e7 : v 7 = 1 := by clear * - j0 j2 j3 j6 j7 j8 k6 k8 p1 p2 p3 p4 p6 p7 p8 p0 g2 g3 g7 w1009663 w1009664 l1009869 l1009870 w1009873 l1009876 w1009902 l1009905; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1009664 l1009870 w1009902 l1009905; omega
        have e9 : v 9 = 1 := by clear * - j9 p1 p9 g9 w1009664 l1009870 w1009890 l1009899 w1009902 l1009905; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
    ·
      have l1009907 := L5 (0) (s 0 + q) (by clear * - hs1009880; omega) (by clear * - hs1009880; omega)
      have l1009908 := L5 (0) (s 0 + q - 1) (by clear * - hs1009880; omega) (by clear * - hs1009880; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1009664 l1009870 w1009879 l1009908; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1009663 w1009664 l1009869 l1009870; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w1009664 l1009870 w1009879 l1009908; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w1009664 l1009870 w1009879 l1009908; omega
      have e4 : v 4 = 2 := by clear * - j0 j2 j3 j4 j5 j8 k8 p1 p2 p3 p4 p5 p8 g2 g3 g5 w1009593 l1009652 w1009663 w1009664 l1009869 l1009870 w1009873 l1009876 w1009879 l1009908; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w1009664 l1009870 w1009879 l1009908; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w1009664 l1009870 w1009879 l1009908; omega
      have e7 : v 7 = 1 := by clear * - j0 j2 j3 j6 j7 j8 k6 k8 p1 p2 p3 p4 p6 p7 p8 g2 g3 g7 w1009663 w1009664 l1009869 l1009870 w1009873 l1009876 w1009879 l1009908; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1009664 l1009870 w1009879 l1009908; omega
      have e9 : v 9 = 1 := by clear * - j0 j5 j8 j9 k8 p1 p5 p8 p9 p0 g5 g9 w1009593 l1009652 w1009664 l1009870 w1009879 l1009908; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58

theorem sub1009654 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1009595 : s 4 + q = (s 7 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1009593 := Wc (s 4) (s 4 + q) (by ring)
  have w1009594 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1009652 := L7 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - m7 hs1009595; omega)
  have l1009653 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs1009595; omega) (by clear * - hs1009595; omega)
  have A1009655 := loc2u (s 7 - q)
  have w1009656 := Wc (s 7 - q) (s 7) (by ring)
  have w1009657 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have hs1009658 : s 7 - q = (s 4 + 0 * K) := by clear * - hs1009595; omega
  clear A1009655
  have l1009659 := L4 (0) (s 7 - q) (by clear * - hs1009595; omega) (by clear * - m4 hs1009595; omega)
  have l1009660 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs1009595; omega) (by clear * - hs1009595; omega)
  exact sub1009661 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1009595 hs1009658

theorem sub1009911 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1009595 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1009593 := Wc (s 4) (s 4 + q) (by ring)
  have w1009594 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1009909 := L7 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
  have l1009910 := L7 (0) (s 4 + q - 1) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
  have A1009912 := loc2t (s 1 + q)
  have w1009913 := Wc (s 1) (s 1 + q) (by ring)
  have w1009914 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1009915 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by have hR := rT_4_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009912 (by clear * - hq1 hq2; omega) (by clear * - m1 m2 m3 hs1009595; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w1009914 hR; omega); (next => clear * - j1 g1 w1009914 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p3 g1 g3 w1009913 w1009914 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1009913 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1009913 w1009914 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w1009593 w1009594 l1009909 l1009910 w1009913 hR; omega); (next => clear * - j2 j3 j5 j6 p2 p3 p4 p5 p6 g2 g3 g5 g6 w1009593 w1009594 l1009909 l1009910 w1009913 hR; omega); (next => clear * - j2 j3 j5 j6 p2 p3 p4 p5 p6 g2 g3 g5 g6 w1009593 w1009594 l1009909 l1009910 w1009913 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009910 w1009913 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009910 w1009913 hR; omega)
  clear A1009912
  rcases hs1009915 with hs1009915 | hs1009915 | hs1009915
  ·
    have l1009916 := L2 (0) (s 1 + q) (by clear * - hs1009915; omega) (by clear * - hs1009915; omega)
    have l1009917 := L2 (0) (s 1 + q - 1) (by clear * - hs1009915; omega) (by clear * - hs1009915; omega)
    have A1009918 := loc2t (s 7 + q)
    have w1009919 := Wc (s 7) (s 7 + q) (by ring)
    have w1009920 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1009921 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009918 (by clear * - hq1 hq2; omega) (by clear * - m0 m7 m8 m9 hlast hs1009915; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1009909 w1009920 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1009909 w1009920 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 p1 p3 p4 p0 g0 g3 w1009594 l1009910 w1009914 l1009917 w1009919 hR; omega); (next => clear * - j0 j3 p1 p3 p4 p0 g0 g3 w1009594 l1009910 w1009914 l1009917 w1009919 hR; omega); (next => clear * - j0 j5 j6 p5 p6 p7 p0 g0 g5 g6 w1009593 l1009909 w1009919 w1009920 hR; omega); (next => clear * - j3 j5 j6 p1 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1009909 l1009910 w1009914 l1009917 w1009920 hR; omega); (next => clear * - j1 j3 p3 p4 g1 g3 w1009594 l1009910 w1009914 l1009917 w1009919 hR; omega); (next => clear * - j1 j3 p3 p4 g1 g3 w1009594 l1009910 w1009914 l1009917 w1009919 hR; omega); (next => clear * - j1 j5 j6 p5 p6 p7 g1 g5 g6 w1009593 l1009909 w1009914 l1009917 w1009919 w1009920 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1009909 l1009910 w1009920 hR; omega)
    clear A1009918
    have l1009922 := L8 (0) (s 7 + q) (by clear * - hs1009921; omega) (by clear * - hs1009921; omega)
    have l1009923 := L8 (0) (s 7 + q - 1) (by clear * - hs1009921; omega) (by clear * - hs1009921; omega)
    have A1009924 := loc2t (s 3 + q)
    have w1009925 := Wc (s 3) (s 3 + q) (by ring)
    have w1009926 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1009927 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hA m0 m3 m9 hlast hs1009595 hs1009915 hs1009921; omega
    clear A1009924
    have l1009928 := L7 (0) (s 3 + q) (by clear * - hs1009927; omega) (by clear * - hs1009927; omega)
    have l1009929 := L7 (0) (s 3 + q - 1) (by clear * - hs1009927; omega) (by clear * - hs1009927; omega)
    have A1009930 := loc2t (s 8 + q)
    have w1009931 := Wc (s 8) (s 8 + q) (by ring)
    have w1009932 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009930 (by clear * - hA m3 hs1009595 hs1009915 hs1009921; omega) (by clear * - m0 m8 m9 hlast hs1009915; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p3 p4 g1 g3 w1009594 l1009910 w1009914 l1009917 w1009919 l1009922 w1009931 hR; omega); (next => clear * - j1 j3 p3 p4 p8 g1 g3 w1009594 l1009910 w1009914 l1009917 w1009932 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1009909 l1009910 w1009920 l1009923 w1009931 hR; omega))
  ·
    have l1009933 := L4 (0) (s 1 + q) (by clear * - hs1009915; omega) (by clear * - m4 hs1009915; omega)
    have l1009934 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs1009915; omega) (by clear * - hs1009915; omega)
    have A1009935 := loc2t (s 9 + q)
    have w1009936 := Wc (s 9) (s 9 + q) (by ring)
    have w1009937 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1009938 : ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by have hR := rT_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009935 (by clear * - hA m1 m2 m3 m8 hs1009595 hs1009915; omega) (by clear * - m0 m9 hlast hs1009915; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 j8 p2 p3 p4 p8 p9 g2 g3 g8 w1009594 l1009910 w1009937 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 p9 g2 g3 g8 w1009594 l1009910 w1009937 hR; omega); (next => clear * - j3 j8 p3 p4 p8 p9 g3 g8 w1009594 l1009910 w1009937 hR; omega); (next => clear * - j3 j8 p3 p4 p8 p9 g3 g8 w1009594 l1009910 w1009937 hR; omega); (next => clear * - hR; omega)
    clear A1009935
    have l1009939 := L3 (1) (s 9 + q) (by clear * - hs1009938; omega) (by clear * - hs1009938; omega)
    have l1009940 := L3 (1) (s 9 + q - 1) (by clear * - hs1009938; omega) (by clear * - hs1009938; omega)
    have A1009941 := loc2t (s 0 + q)
    have w1009942 := Wc (s 0) (s 0 + q) (by ring)
    have w1009943 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1009944 : ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) := by clear * - m0 m9 hlast hs1009915 hs1009938; omega
    clear A1009941
    have l1009945 := L3 (0) (s 0 + q) (by clear * - hs1009944; omega) (by clear * - hs1009944; omega)
    have l1009946 := L3 (0) (s 0 + q - 1) (by clear * - hs1009944; omega) (by clear * - hs1009944; omega)
    have A1009947 := loc2u (s 1 - q)
    have w1009948 := Wc (s 1 - q) (s 1) (by ring)
    have w1009949 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (have hR := rU_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009947 (by clear * - m0 m8 m9 hlast hs1009595; omega) (by clear * - hA m1 m2 hs1009595 hs1009915 hs1009944; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1009913 l1009933 w1009936 l1009939 w1009949 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1009913 l1009933 w1009936 l1009939 w1009949 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1009936 l1009939 w1009948 w1009949 hR; omega); (next => clear * - j0 j2 j3 j6 p1 p2 p3 p6 p0 g0 g2 g3 g6 w1009936 l1009939 w1009948 w1009949 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1009936 l1009939 w1009948 w1009949 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009910 w1009948 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009910 w1009948 hR; omega))
  ·
    have l1009950 := L4 (0) (s 1 + q) (by clear * - hs1009915; omega) (by clear * - hs1009915; omega)
    have l1009951 := L4 (0) (s 1 + q - 1) (by clear * - hs1009915; omega) (by clear * - hs1009915; omega)
    have A1009952 := loc2t (s 9 + q)
    have w1009953 := Wc (s 9) (s 9 + q) (by ring)
    have w1009954 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1009955 : s 9 + q = (s 4 + 1 * K) := by have hR := rT_20_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009952 (by clear * - hq1 hq2; omega) (by clear * - m0 m9 hlast hs1009915; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j8 p1 p8 p9 p0 g0 g8 w1009593 l1009909 w1009914 l1009951 w1009954 hR; omega); (next => clear * - j0 j2 j3 j8 p1 p2 p3 p4 p8 p9 p0 g0 g2 g3 g8 w1009594 l1009910 w1009913 w1009914 l1009950 l1009951 w1009954 hR; omega); (next => clear * - j2 j3 j8 p1 p2 p3 p4 p8 p9 g2 g3 g8 w1009594 l1009910 w1009913 w1009914 l1009950 l1009951 w1009954 hR; omega); (next => clear * - j2 j3 j8 p1 p2 p3 p4 p8 p9 g2 g3 g8 w1009594 l1009910 w1009913 w1009914 l1009950 l1009951 w1009954 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 p9 g2 g3 g8 w1009594 l1009910 w1009954 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 p9 g2 g3 g8 w1009594 l1009910 w1009954 hR; omega); (next => clear * - j3 j8 p3 p4 p8 p9 g3 g8 w1009594 l1009910 w1009954 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1009913 w1009914 l1009950 l1009951 w1009953 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1009913 w1009914 l1009950 l1009951 w1009953 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 p9 g2 g3 g8 w1009594 l1009910 w1009913 l1009950 w1009954 hR; omega)
    clear A1009952
    have l1009956 := L4 (1) (s 9 + q) (by clear * - hs1009955; omega) (by clear * - m0 m9 hlast hs1009915; omega)
    have l1009957 := L3 (1) (s 9 + q - 1) (by clear * - m3 hs1009955; omega) (by clear * - hs1009955; omega)
    have A1009958 := loc2t (s 0 + q)
    have w1009959 := Wc (s 0) (s 0 + q) (by ring)
    have w1009960 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1009961 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by clear * - m0 m9 hlast hs1009915 hs1009955; omega
    clear A1009958
    have l1009962 := L4 (0) (s 0 + q) (by clear * - hs1009961; omega) (by clear * - hs1009961; omega)
    have l1009963 := L4 (0) (s 0 + q - 1) (by clear * - hs1009961; omega) (by clear * - hs1009961; omega)
    have A1009964 := loc2u (s 1 - q)
    have w1009965 := Wc (s 1 - q) (s 1) (by ring)
    have w1009966 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1009967 : ((s 4 - 1 * K) < s 1 - q ∧ s 1 - q < (s 5 - 1 * K)) := by have hR := rU_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009964 (by clear * - m0 m8 m9 hlast hs1009595; omega) (by clear * - m5 m6 hs1009595 hs1009915 hs1009955; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1009914 l1009951 w1009965 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1009914 l1009951 w1009965 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w1009965 w1009966 hR; omega); (next => clear * - j1 j5 j6 p5 p6 g1 g5 g6 w1009914 l1009951 w1009965 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009910 w1009965 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009910 w1009965 hR; omega); (next => clear * - j2 j3 p2 p3 p9 g2 g3 w1009954 l1009957 w1009965 hR; omega); (next => clear * - j2 j3 p2 p3 p9 g2 g3 w1009954 l1009957 w1009965 hR; omega)
    clear A1009964
    have l1009968 := L4 (-1) (s 1 - q) (by clear * - hs1009967; omega) (by clear * - hs1009967; omega)
    have l1009969 := L4 (-1) (s 1 - q - 1) (by clear * - hs1009967; omega) (by clear * - hs1009967; omega)
    have A1009970 := loc2t (s 7 + q)
    have w1009971 := Wc (s 7) (s 7 + q) (by ring)
    have w1009972 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1009973 : ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by have hR := rT_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009970 (by clear * - m5 m6 hs1009967; omega) (by clear * - hq1 hs1009595; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009910 w1009971 hR; omega); (next => clear * - j1 j5 j6 p5 p6 p7 g1 g5 g6 w1009914 l1009951 w1009972 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1009909 l1009910 w1009972 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1009909 l1009910 w1009972 hR; omega); (next => clear * - hR; omega)
    clear A1009970
    have l1009974 := L3 (1) (s 7 + q) (by clear * - hs1009973; omega) (by clear * - hs1009973; omega)
    have l1009975 := L3 (1) (s 7 + q - 1) (by clear * - hs1009973; omega) (by clear * - hs1009973; omega)
    have A1009976 := loc2t (s 8 + q)
    have w1009977 := Wc (s 8) (s 8 + q) (by ring)
    have w1009978 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1009979 : ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) := by clear * - m8 hs1009595 hs1009955 hs1009973; omega
    clear A1009976
    have l1009980 := L3 (1) (s 8 + q) (by clear * - hs1009979; omega) (by clear * - hs1009979; omega)
    have l1009981 := L3 (1) (s 8 + q - 1) (by clear * - hs1009979; omega) (by clear * - hs1009979; omega)
    have A1009982 := loc2u (s 0 - q)
    have w1009983 := Wc (s 0 - q) (s 0) (by ring)
    have w1009984 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1009985 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) := by clear * - m0 m8 m9 hlast hs1009595 hs1009967; omega
    clear A1009982
    have l1009986 := L4 (-1) (s 0 - q) (by clear * - hs1009985; omega) (by clear * - hs1009985; omega)
    have l1009987 := L4 (-1) (s 0 - q - 1) (by clear * - hs1009985; omega) (by clear * - hs1009985; omega)
    have A1009988 := loc2u (s 4 - q)
    have w1009989 := Wc (s 4 - q) (s 4) (by ring)
    have w1009990 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs1009991 : s 4 - q = (s 9 - 1 * K) := by clear * - hs1009955; omega
    clear A1009988
    have l1009992 := L9 (-1) (s 4 - q) (by clear * - hs1009955; omega) (by clear * - hs1009961; omega)
    have l1009993 := L8 (-1) (s 4 - q - 1) (by clear * - hs1009979; omega) (by clear * - hs1009955; omega)
    have A1009994 := loc2u (s 7 - q)
    have w1009995 := Wc (s 7 - q) (s 7) (by ring)
    have w1009996 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    have hs1009997 : ((s 3 + 0 * K) < s 7 - q ∧ s 7 - q < (s 4 + 0 * K)) := by clear * - m8 hs1009595 hs1009955 hs1009973; omega
    clear A1009994
    have l1009998 := L3 (0) (s 7 - q) (by clear * - hs1009997; omega) (by clear * - hs1009595; omega)
    have l1009999 := L3 (0) (s 7 - q - 1) (by clear * - hs1009997; omega) (by clear * - hs1009595; omega)
    have A1010000 := loc2u (s 8 - q)
    have w1010001 := Wc (s 8 - q) (s 8) (by ring)
    have w1010002 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    exfalso; (have hR := rU_30_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010000 (by clear * - hs1009595; omega) (by clear * - m0 m8 m9 hlast hs1009967; omega); clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w1009594 l1009910 w1009913 l1009950 w1010001 hR; omega)

theorem sub1010125 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1009595 : s 4 + q = (s 9 + 0 * K))
    (hs1010074 : s 9 - q = (s 4 + 0 * K))
    (hs1010081 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1009593 := Wc (s 4) (s 4 + q) (by ring)
  have w1009594 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1010068 := L9 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - m9 hlast hs1009595; omega)
  have l1010069 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs1009595; omega) (by clear * - hs1009595; omega)
  have w1010072 := Wc (s 9 - q) (s 9) (by ring)
  have w1010073 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1010075 := L4 (0) (s 9 - q) (by clear * - hs1009595; omega) (by clear * - m4 hs1009595; omega)
  have l1010076 := L3 (0) (s 9 - q - 1) (by clear * - m3 hs1009595; omega) (by clear * - hs1009595; omega)
  have w1010079 := Wc (s 9) (s 9 + q) (by ring)
  have w1010080 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1010123 := L2 (1) (s 9 + q) (by clear * - hs1010081; omega) (by clear * - hs1010081; omega)
  have l1010124 := L2 (1) (s 9 + q - 1) (by clear * - hs1010081; omega) (by clear * - hs1010081; omega)
  have A1010126 := loc2t (s 7 + q)
  have w1010127 := Wc (s 7) (s 7 + q) (by ring)
  have w1010128 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1010129 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010126 (by clear * - m4 m5 m6 hs1009595; omega) (by clear * - m7 m8 hs1010081; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010068 w1010128 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010068 w1010128 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j5 j6 p2 p5 p6 p7 g2 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010128 hR; omega); (next => clear * - j2 j5 j6 p2 p5 p6 p7 g2 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010128 hR; omega); (next => clear * - hR; omega)
  clear A1010126
  rcases hs1010129 with hs1010129 | hs1010129 | hs1010129
  ·
    have l1010130 := L0 (1) (s 7 + q) (by clear * - hs1010129; omega) (by clear * - hs1010129; omega)
    have l1010131 := L0 (1) (s 7 + q - 1) (by clear * - hs1010129; omega) (by clear * - hs1010129; omega)
    have e0 : v 0 = -1 := by clear * - j0 j8 p8 p9 p0 g0 g8 w1010079 w1010080 l1010123 l1010124 w1010127 l1010130; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j8 k2 p1 p2 p8 p9 p0 g1 g8 w1010079 w1010080 l1010123 l1010124 w1010127 l1010130; omega
    have e2 : v 2 = -1 := by clear * - j0 j8 k2 p8 p9 p0 g2 g8 w1010079 w1010080 l1010123 l1010124 w1010127 l1010130; omega
    have e3 : v 3 = -1 := by clear * - j3 p3 p4 p9 g3 w1009594 l1010069 w1010080 l1010124; omega
    have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 j8 p3 p4 p5 p6 p7 p8 p9 g3 g5 g6 g8 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010123 l1010124 w1010127 w1010128 l1010130 l1010131; omega
    have e5 : v 5 = -1 := by clear * - j0 j8 k5 p8 p9 p0 g5 g8 w1010079 w1010080 l1010123 l1010124 w1010127 l1010130; omega
    have e6 : v 6 = -1 := by clear * - j0 j8 k6 p8 p9 p0 g6 g8 w1010079 w1010080 l1010123 l1010124 w1010127 l1010130; omega
    have e7 : v 7 = 1 := by clear * - j7 g7 w1010127 w1010128 l1010130 l1010131; omega
    have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 p9 p0 g8 w1010079 w1010080 l1010123 l1010124 w1010127 l1010130; omega
    have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010123 l1010124; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
  ·
    have l1010132 := L1 (1) (s 7 + q) (by clear * - hs1010129; omega) (by clear * - m1 hs1010129; omega)
    have l1010133 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs1010129; omega) (by clear * - hs1010129; omega)
    have A1010134 := loc2t (s 1 + q)
    have w1010135 := Wc (s 1) (s 1 + q) (by ring)
    have w1010136 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1010137 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010134 (by clear * - m0 m9 hlast hs1010081; omega) (by clear * - hq1 hs1010129; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j3 p3 g1 g3 w1010135 w1010136 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1010135 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w1010128 l1010133 w1010136 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1010135 w1010136 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p6 g1 g6 w1010135 w1010136 hR; omega); (next => clear * - j2 j5 j6 p2 p5 p6 g2 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010135 hR; omega)
    clear A1010134
    rcases hs1010137 with hs1010137 | hs1010137 | hs1010137
    ·
      have l1010138 := L2 (0) (s 1 + q) (by clear * - hs1010137; omega) (by clear * - hs1010137; omega)
      have l1010139 := L2 (0) (s 1 + q - 1) (by clear * - hs1010137; omega) (by clear * - hs1010137; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1010079 l1010123 w1010136 l1010139; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1010135 w1010136 l1010138 l1010139; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w1010079 l1010123 w1010136 l1010139; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w1010079 l1010123 w1010136 l1010139; omega
      have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p1 p3 p4 p5 p6 p7 p9 g3 g5 g6 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010123 l1010124 w1010128 l1010133 w1010136 l1010139; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1010079 l1010123 w1010136 l1010139; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p1 p0 g6 w1010079 l1010123 w1010136 l1010139; omega
      have e7 : v 7 = 1 := by clear * - j0 j3 j7 j8 k8 p1 p3 p4 p8 p0 g3 g7 w1009594 l1010069 w1010079 l1010123 w1010128 l1010133 w1010136 l1010139; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1010079 l1010123 w1010136 l1010139; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010123 l1010124; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
    ·
      have l1010140 := L4 (0) (s 1 + q) (by clear * - hs1010137; omega) (by clear * - m4 hs1010137; omega)
      have l1010141 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs1010137; omega) (by clear * - hs1010137; omega)
      have A1010142 := loc2t (s 0 + q)
      have w1010143 := Wc (s 0) (s 0 + q) (by ring)
      have w1010144 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1010145 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) := by have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010142 (by clear * - m9 hlast hs1010081; omega) (by clear * - m0 hs1010137; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j9 p3 p0 g3 g9 w1010080 l1010124 w1010144 hR; omega)
      clear A1010142
      rcases hs1010145 with hs1010145 | hs1010145
      ·
        have l1010146 := L2 (0) (s 0 + q) (by clear * - hs1010145; omega) (by clear * - hs1010145; omega)
        have l1010147 := L2 (0) (s 0 + q - 1) (by clear * - hs1010145; omega) (by clear * - hs1010145; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010079 l1010123 w1010143 l1010146; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 p0 g1 w1010079 l1010123 w1010143 l1010146; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010079 l1010123 w1010143 l1010146; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010079 l1010123 w1010143 l1010146; omega
        have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p3 p4 p5 p6 p7 p9 g3 g5 g6 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010123 l1010124 w1010128 l1010133 w1010143 l1010146; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010079 l1010123 w1010143 l1010146; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1010079 l1010123 w1010143 l1010146; omega
        have e7 : v 7 = 1 := by clear * - j0 j3 j7 j8 k8 p3 p4 p8 p0 g3 g7 w1009594 l1010069 w1010079 l1010123 w1010128 l1010133 w1010143 l1010146; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010079 l1010123 w1010143 l1010146; omega
        have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010123 l1010124; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
      ·
        have l1010148 := L3 (0) (s 0 + q) (by clear * - hs1010145; omega) (by clear * - m0 hs1010137; omega)
        have l1010149 := L2 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1010081; omega) (by clear * - hs1010145; omega)
        have A1010150 := loc2u (s 1 - q)
        have w1010151 := Wc (s 1 - q) (s 1) (by ring)
        have w1010152 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs1010153 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1010129; omega
        clear A1010150
        have l1010154 := L7 (-1) (s 1 - q) (by clear * - hs1010129; omega) (by clear * - m7 hs1010129; omega)
        have l1010155 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs1010153; omega) (by clear * - hs1010129; omega)
        have A1010156 := loc2u (s 3 - q)
        have w1010157 := Wc (s 3 - q) (s 3) (by ring)
        have w1010158 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
        have hs1010159 : s 3 - q = (s 0 + 0 * K) := by clear * - hs1010145; omega
        clear A1010156
        have l1010160 := L0 (0) (s 3 - q) (by clear * - hs1010145; omega) (by clear * - m3 hs1010137; omega)
        have l1010161 := L9 (-1) (s 3 - q - 1) (by clear * - hs1010081; omega) (by clear * - hs1010145; omega)
        have A1010162 := loc2u (s 4 - q)
        have w1010163 := Wc (s 4 - q) (s 4) (by ring)
        have w1010164 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
        have hs1010165 : s 4 - q = (s 1 + 0 * K) := by clear * - hs1010137; omega
        clear A1010162
        have l1010166 := L1 (0) (s 4 - q) (by clear * - hs1010137; omega) (by clear * - m1 hs1010137; omega)
        have l1010167 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs1010137; omega) (by clear * - hs1010137; omega)
        have A1010168 := loc2u (s 7 - q)
        have w1010169 := Wc (s 7 - q) (s 7) (by ring)
        have w1010170 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
        have hs1010171 : ((s 2 + 0 * K) < s 7 - q ∧ s 7 - q < (s 3 + 0 * K)) := by have hR := rU_24_27 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010168 (by clear * - hq1 hs1010129; omega) (by clear * - hA hs1009595 hs1010081 hs1010129 hs1010137; omega); rcases hR with hR | hR | hR | hR; (next => clear * - j2 j5 j6 p2 p5 p6 p7 g2 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010170 hR; omega); (next => clear * - j2 j5 j6 p2 p5 p6 p7 g2 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010170 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1010127 l1010132 w1010169 hR; omega)
        clear A1010168
        have l1010172 := L2 (0) (s 7 - q) (by clear * - hs1010171; omega) (by clear * - hs1010171; omega)
        have l1010173 := L2 (0) (s 7 - q - 1) (by clear * - hs1010171; omega) (by clear * - hs1010171; omega)
        rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p4 p9 p0 g0 w1009594 l1010069 w1010079 w1010080 l1010123 l1010124 w1010136 l1010141; omega) with h1010174 | h1010174
        ·
          have e0 : v 0 = -2 := by clear * - h1010174; omega
          have e1 : v 1 = 2 := by clear * - j0 j1 j2 j5 j6 p1 p2 p5 p6 p7 p0 g2 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010127 l1010132 w1010169 w1010170 l1010172 l1010173 h1010174; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1010127 l1010132 w1010169 l1010172; omega
          have e3 : v 3 = -1 := by clear * - j3 p3 p4 p9 g3 w1009594 l1010069 w1010080 l1010124; omega
          have e4 : v 4 = 2 := by clear * - j0 j4 j5 j6 p1 p4 p5 p6 p7 p9 p0 g5 g6 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010123 l1010124 w1010136 l1010141 w1010170 l1010173 h1010174; omega
          have e5 : v 5 = -1 := by clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010170 l1010173; omega
          have e6 : v 6 = -1 := by clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010170 l1010173; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1010169 w1010170 l1010172 l1010173; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 p9 g8 w1010080 l1010124 w1010169 l1010172; omega
          have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010123 l1010124; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T23
        ·
          have e0 : v 0 = -1 := by clear * - h1010174; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j5 j6 p1 p5 p6 p7 p0 g1 g5 g6 w1009593 l1010068 w1010127 l1010132 w1010169 w1010170 l1010172 l1010173 h1010174; omega
          have e2 : v 2 = -1 := by clear * - k2 g2 h1010174; omega
          have e3 : v 3 = -1 := by clear * - k3 g3 h1010174; omega
          have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g6 w1009593 l1010068 w1010170 l1010173 h1010174; omega
          have e5 : v 5 = -1 := by clear * - k5 g5 h1010174; omega
          have e6 : v 6 = -1 := by clear * - k6 g6 h1010174; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1010169 w1010170 l1010172 l1010173; omega
          have e8 : v 8 = -1 := by clear * - k8 g8 h1010174; omega
          have e9 : v 9 = 1 := by clear * - j0 j1 j2 j9 k2 p1 p2 p0 g1 g9 w1010080 l1010124 h1010174; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
    ·
      have l1010175 := L5 (0) (s 1 + q) (by clear * - hs1010137; omega) (by clear * - hs1010137; omega)
      have l1010176 := L5 (0) (s 1 + q - 1) (by clear * - hs1010137; omega) (by clear * - hs1010137; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 p0 g0 g2 w1010079 l1010123 w1010135 w1010136 l1010175 l1010176; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1010135 w1010136 l1010175 l1010176; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 p0 g2 w1010079 l1010123 w1010135 w1010136 l1010175 l1010176; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 p0 g2 g3 w1010079 l1010123 w1010135 w1010136 l1010175 l1010176; omega
      have e4 : v 4 = 2 := by clear * - j2 j3 j4 j5 p2 p3 p4 p5 p9 g2 g3 g5 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010123 l1010124 w1010135 l1010175; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 p0 g2 g5 w1010079 l1010123 w1010135 w1010136 l1010175 l1010176; omega
      have e6 : v 6 = -1 := by clear * - j0 j2 k6 p1 p2 p0 g2 g6 w1010079 l1010123 w1010135 w1010136 l1010175 l1010176; omega
      have e7 : v 7 = 1 := by clear * - j0 j2 j3 j7 j8 k8 p1 p2 p3 p4 p8 p0 g2 g3 g7 w1009594 l1010069 w1010079 l1010123 w1010128 l1010133 w1010135 w1010136 l1010175 l1010176; omega
      have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 p0 g2 g8 w1010079 l1010123 w1010135 w1010136 l1010175 l1010176; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010123 l1010124; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
  ·
    have l1010177 := L2 (1) (s 7 + q) (by clear * - hs1010129; omega) (by clear * - hs1010129; omega)
    have l1010178 := L2 (1) (s 7 + q - 1) (by clear * - hs1010129; omega) (by clear * - hs1010129; omega)
    have A1010179 := loc2t (s 1 + q)
    have w1010180 := Wc (s 1) (s 1 + q) (by ring)
    have w1010181 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1010182 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010179 (by clear * - m0 m7 m8 m9 hlast hs1010129; omega) (by clear * - hq1 m1 hs1010129; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j3 p3 g1 g3 w1010180 w1010181 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1010180 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 p1 p5 p6 p7 p0 g0 g5 g6 w1010079 l1010123 w1010128 l1010178 w1010181 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1010180 w1010181 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p6 g1 g6 w1010180 w1010181 hR; omega); (next => clear * - j2 j5 j6 p2 p5 p6 g2 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010180 hR; omega)
    clear A1010179
    rcases hs1010182 with hs1010182 | hs1010182 | hs1010182
    ·
      have l1010183 := L2 (0) (s 1 + q) (by clear * - hs1010182; omega) (by clear * - hs1010182; omega)
      have l1010184 := L2 (0) (s 1 + q - 1) (by clear * - hs1010182; omega) (by clear * - hs1010182; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w1010079 l1010123 w1010181 l1010184; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1010180 w1010181 l1010183 l1010184; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w1010079 l1010123 w1010181 l1010184; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w1010079 l1010123 w1010181 l1010184; omega
      have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p3 p4 p5 p6 p7 p9 g3 g5 g6 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010123 l1010124 w1010128 l1010178; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w1010079 l1010123 w1010181 l1010184; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p1 p0 g6 w1010079 l1010123 w1010181 l1010184; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w1010127 w1010128 l1010177 l1010178; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p1 p0 g8 w1010079 l1010123 w1010181 l1010184; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010123 l1010124; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
    ·
      have l1010185 := L4 (0) (s 1 + q) (by clear * - hs1010182; omega) (by clear * - m4 hs1010182; omega)
      have l1010186 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs1010182; omega) (by clear * - hs1010182; omega)
      have A1010187 := loc2t (s 0 + q)
      have w1010188 := Wc (s 0) (s 0 + q) (by ring)
      have w1010189 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1010190 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) := by have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010187 (by clear * - m7 m8 m9 hlast hs1010129; omega) (by clear * - m0 hs1010182; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 j6 p3 p5 p6 p7 p0 g3 g5 g6 w1009593 l1010068 w1010128 l1010178 w1010189 hR; omega)
      clear A1010187
      rcases hs1010190 with hs1010190 | hs1010190
      ·
        have l1010191 := L2 (0) (s 0 + q) (by clear * - hs1010190; omega) (by clear * - hs1010190; omega)
        have l1010192 := L2 (0) (s 0 + q - 1) (by clear * - hs1010190; omega) (by clear * - hs1010190; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010079 l1010123 w1010188 l1010191; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 p0 g1 w1010079 l1010123 w1010188 l1010191; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010079 l1010123 w1010188 l1010191; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010079 l1010123 w1010188 l1010191; omega
        have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p3 p4 p5 p6 p7 p9 g3 g5 g6 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010123 l1010124 w1010128 l1010178; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010079 l1010123 w1010188 l1010191; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1010079 l1010123 w1010188 l1010191; omega
        have e7 : v 7 = 1 := by clear * - j7 g7 w1010127 w1010128 l1010177 l1010178; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010079 l1010123 w1010188 l1010191; omega
        have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010123 l1010124; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
      ·
        have l1010193 := L3 (0) (s 0 + q) (by clear * - hs1010190; omega) (by clear * - m0 hs1010182; omega)
        have l1010194 := L2 (0) (s 0 + q - 1) (by clear * - m7 m8 m9 hlast hs1010129; omega) (by clear * - hs1010190; omega)
        have A1010195 := loc2t (s 2 + q)
        have w1010196 := Wc (s 2) (s 2 + q) (by ring)
        have w1010197 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
        have hs1010198 : s 2 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010195 (by clear * - m1 hs1010182; omega) (by clear * - hq1 hs1010129; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1010128 l1010178 w1010196 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j5 j6 p5 p6 g2 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010197 hR; omega)
        clear A1010195
        rcases hs1010198 with hs1010198 | hs1010198 | hs1010198
        ·
          have l1010199 := L5 (0) (s 2 + q) (by clear * - hs1010198; omega) (by clear * - m5 hs1010198; omega)
          have l1010200 := L4 (0) (s 2 + q - 1) (by clear * - m1 hs1010182; omega) (by clear * - hs1010198; omega)
          have A1010201 := loc2t (s 5 + q)
          have w1010202 := Wc (s 5) (s 5 + q) (by ring)
          have w1010203 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
          have hs1010204 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) ∨ s 5 + q = (s 0 + 1 * K) ∨ ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010201 (by clear * - m4 hs1009595; omega) (by clear * - hq1 hs1010198; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 j6 p1 p3 p6 p7 g3 g5 g6 w1010128 l1010178 w1010181 l1010186 w1010203 hR; omega); (next => clear * - j1 j5 p1 g1 g5 w1010202 w1010203 hR; omega); (next => clear * - hR; omega)
          clear A1010201
          rcases hs1010204 with hs1010204 | hs1010204 | hs1010204
          ·
            have l1010205 := L9 (0) (s 5 + q) (by clear * - hs1010204; omega) (by clear * - hs1010204; omega)
            have l1010206 := L9 (0) (s 5 + q - 1) (by clear * - hs1010204; omega) (by clear * - hs1010204; omega)
            have A1010207 := loc2t (s 8 + q)
            have w1010208 := Wc (s 8) (s 8 + q) (by ring)
            have w1010209 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
            have hs1010210 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 hs1010081 hs1010129; omega
            clear A1010207
            have l1010211 := L2 (1) (s 8 + q) (by clear * - hs1010210; omega) (by clear * - hs1010210; omega)
            have l1010212 := L2 (1) (s 8 + q - 1) (by clear * - hs1010210; omega) (by clear * - hs1010210; omega)
            have A1010213 := loc2u (s 0 - q)
            have w1010214 := Wc (s 0 - q) (s 0) (by ring)
            have w1010215 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
            have hs1010216 : ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) := by have hR := rU_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010213 (by clear * - hs1010204; omega) (by clear * - m0 m1 hs1010129; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w1009593 l1010068 w1010215 hR; omega)
            clear A1010213
            rcases hs1010216 with hs1010216 | hs1010216
            ·
              have l1010217 := L5 (-1) (s 0 - q) (by clear * - hs1010204; omega) (by clear * - hs1010216; omega)
              have l1010218 := L5 (-1) (s 0 - q - 1) (by clear * - hs1010204; omega) (by clear * - hs1010216; omega)
              have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010202 l1010205 w1010214 l1010217; omega
              have e1 : v 1 = 1 := by clear * - j0 j1 j2 j6 k2 p1 p2 p6 p7 p0 g1 g6 w1010128 l1010178 w1010202 l1010205 w1010214 l1010217; omega
              have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010202 l1010205 w1010214 l1010217; omega
              have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010202 l1010205 w1010214 l1010217; omega
              have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p3 p4 p5 p6 p7 p9 g3 g5 g6 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010123 l1010124 w1010128 l1010178; omega
              have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010202 l1010205 w1010214 l1010217; omega
              have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1010202 l1010205 w1010214 l1010217; omega
              have e7 : v 7 = 1 := by clear * - j7 g7 w1010127 w1010128 l1010177 l1010178; omega
              have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010202 l1010205 w1010214 l1010217; omega
              have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010123 l1010124; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
            ·
              have l1010219 := L6 (-1) (s 0 - q) (by clear * - hs1010216; omega) (by clear * - m0 m1 hs1010129; omega)
              have l1010220 := L5 (-1) (s 0 - q - 1) (by clear * - hs1010204; omega) (by clear * - hs1010216; omega)
              have A1010221 := loc2t (s 6 + q)
              have w1010222 := Wc (s 6) (s 6 + q) (by ring)
              have w1010223 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
              have hs1010224 : s 6 + q = (s 0 + 1 * K) := by clear * - hs1010216; omega
              clear A1010221
              have l1010225 := L0 (1) (s 6 + q) (by clear * - hs1010224; omega) (by clear * - m0 hs1010224; omega)
              have l1010226 := L9 (0) (s 6 + q - 1) (by clear * - hs1010204 hs1010216; omega) (by clear * - hs1010224; omega)
              have A1010227 := loc2u (s 1 - q)
              have w1010228 := Wc (s 1 - q) (s 1) (by ring)
              have w1010229 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
              exfalso; (have hR := rU_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010227 (by clear * - m0 hs1010216; omega) (by clear * - m1 hs1010129; omega); clear * - j2 j6 p2 p6 g2 g6 w1010196 l1010199 w1010228 hR; omega)
          ·
            have l1010230 := L0 (1) (s 5 + q) (by clear * - hs1010204; omega) (by clear * - m0 hs1010204; omega)
            have l1010231 := L9 (0) (s 5 + q - 1) (by clear * - m4 hs1009595; omega) (by clear * - hs1010204; omega)
            have e0 : v 0 = -1 := by clear * - j0 j6 p6 p7 p0 g0 g6 w1010079 l1010123 w1010128 l1010178 w1010202 l1010230; omega
            have e1 : v 1 = 1 := by clear * - j0 j1 j2 j6 k2 p1 p2 p6 p7 p0 g1 g6 w1010079 l1010123 w1010128 l1010178 w1010202 l1010230; omega
            have e2 : v 2 = -1 := by clear * - j0 j6 k2 p6 p7 p0 g2 g6 w1010079 l1010123 w1010128 l1010178 w1010202 l1010230; omega
            have e3 : v 3 = -1 := by clear * - j3 p3 p4 p9 g3 w1009594 l1010069 w1010080 l1010124; omega
            have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p3 p4 p5 p6 p7 p9 g3 g5 g6 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010123 l1010124 w1010128 l1010178; omega
            have e5 : v 5 = -1 := by clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010128 l1010178; omega
            have e6 : v 6 = -1 := by clear * - j0 j6 k6 p6 p7 p0 g6 w1010079 l1010123 w1010128 l1010178 w1010202 l1010230; omega
            have e7 : v 7 = 1 := by clear * - j7 g7 w1010127 w1010128 l1010177 l1010178; omega
            have e8 : v 8 = -1 := by clear * - j0 j6 k8 p6 p7 p0 g6 g8 w1010079 l1010123 w1010128 l1010178 w1010202 l1010230; omega
            have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010123 l1010124; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
          ·
            have l1010232 := L1 (1) (s 5 + q) (by clear * - hs1010204; omega) (by clear * - hs1010204; omega)
            have l1010233 := L1 (1) (s 5 + q - 1) (by clear * - hs1010204; omega) (by clear * - hs1010204; omega)
            rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p4 p9 p0 g0 w1009594 l1010069 w1010079 w1010080 l1010123 l1010124 w1010181 l1010186; omega) with h1010234 | h1010234
            ·
              have e0 : v 0 = -2 := by clear * - h1010234; omega
              have e1 : v 1 = 2 := by clear * - j0 j1 j2 j5 p1 p2 p5 p0 g2 g5 w1009593 l1010068 w1010079 l1010123 w1010202 l1010232 h1010234; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1010196 l1010199 w1010202 l1010232; omega
              have e3 : v 3 = -1 := by clear * - j3 p3 p4 p9 g3 w1009594 l1010069 w1010080 l1010124; omega
              have e4 : v 4 = 2 := by clear * - j0 j2 j4 j5 p1 p2 p4 p5 p9 p0 g2 g5 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010123 l1010124 w1010181 l1010186 w1010202 l1010232 h1010234; omega
              have e5 : v 5 = -1 := by clear * - j2 j5 p2 p5 g2 g5 w1009593 l1010068 w1010079 l1010123 w1010202 l1010232; omega
              have e6 : v 6 = -1 := by clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010128 l1010178; omega
              have e7 : v 7 = 1 := by clear * - j7 g7 w1010127 w1010128 l1010177 l1010178; omega
              have e8 : v 8 = -1 := by clear * - j8 p8 p9 g8 w1010080 l1010124 w1010127 l1010177; omega
              have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010123 l1010124; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T23
            ·
              have e0 : v 0 = -1 := by clear * - h1010234; omega
              have e1 : v 1 = 1 := by clear * - j0 j1 j5 p1 p5 p0 g1 g5 w1009593 l1010068 w1010202 l1010232 h1010234; omega
              have e2 : v 2 = -1 := by clear * - k2 g2 h1010234; omega
              have e3 : v 3 = -1 := by clear * - k3 g3 h1010234; omega
              have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g6 w1009593 l1010068 w1010128 l1010178 h1010234; omega
              have e5 : v 5 = -1 := by clear * - k5 g5 h1010234; omega
              have e6 : v 6 = -1 := by clear * - k6 g6 h1010234; omega
              have e7 : v 7 = 1 := by clear * - j7 g7 w1010127 w1010128 l1010177 l1010178; omega
              have e8 : v 8 = -1 := by clear * - k8 g8 h1010234; omega
              have e9 : v 9 = 1 := by clear * - j0 j1 j2 j9 k2 p1 p2 p0 g1 g9 w1010080 l1010124 h1010234; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
        ·
          have l1010235 := L5 (0) (s 2 + q) (by clear * - hs1010198; omega) (by clear * - hs1010198; omega)
          have l1010236 := L5 (0) (s 2 + q - 1) (by clear * - hs1010198; omega) (by clear * - hs1010198; omega)
          rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p4 p9 p0 g0 w1009594 l1010069 w1010079 w1010080 l1010123 l1010124 w1010181 l1010186; omega) with h1010237 | h1010237
          ·
            have e0 : v 0 = -2 := by clear * - h1010237; omega
            have e1 : v 1 = 2 := by clear * - j0 j1 j2 j5 p1 p2 p5 p0 g2 g5 w1009593 l1010068 w1010079 l1010123 w1010197 l1010236 h1010237; omega
            have e2 : v 2 = -1 := by clear * - j2 g2 w1010196 w1010197 l1010235 l1010236; omega
            have e3 : v 3 = -1 := by clear * - j3 p3 p4 p9 g3 w1009594 l1010069 w1010080 l1010124; omega
            have e4 : v 4 = 2 := by clear * - j0 j2 j4 j5 p1 p4 p5 p9 p0 g2 g5 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010123 l1010124 w1010181 l1010186 w1010197 l1010236 h1010237; omega
            have e5 : v 5 = -1 := by clear * - j2 j5 p5 g2 g5 w1009593 l1010068 w1010079 l1010123 w1010197 l1010236; omega
            have e6 : v 6 = -1 := by clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010128 l1010178; omega
            have e7 : v 7 = 1 := by clear * - j7 g7 w1010127 w1010128 l1010177 l1010178; omega
            have e8 : v 8 = -1 := by clear * - j8 p8 p9 g8 w1010080 l1010124 w1010127 l1010177; omega
            have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010123 l1010124; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T23
          ·
            have e0 : v 0 = -1 := by clear * - h1010237; omega
            have e1 : v 1 = 1 := by clear * - j0 j1 j5 p1 p2 p5 p0 g1 g5 w1009593 l1010068 w1010197 l1010236 h1010237; omega
            have e2 : v 2 = -1 := by clear * - k2 g2 h1010237; omega
            have e3 : v 3 = -1 := by clear * - k3 g3 h1010237; omega
            have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g6 w1009593 l1010068 w1010128 l1010178 h1010237; omega
            have e5 : v 5 = -1 := by clear * - k5 g5 h1010237; omega
            have e6 : v 6 = -1 := by clear * - k6 g6 h1010237; omega
            have e7 : v 7 = 1 := by clear * - j7 g7 w1010127 w1010128 l1010177 l1010178; omega
            have e8 : v 8 = -1 := by clear * - k8 g8 h1010237; omega
            have e9 : v 9 = 1 := by clear * - j0 j1 j2 j9 k2 p1 p2 p0 g1 g9 w1010080 l1010124 h1010237; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
        ·
          have l1010238 := L6 (0) (s 2 + q) (by clear * - hs1010198; omega) (by clear * - hq1 hs1010129; omega)
          have l1010239 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1010198; omega) (by clear * - hs1010198; omega)
          rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 p4 p9 p0 g0 w1009594 l1010069 w1010079 w1010080 l1010123 l1010124 w1010181 l1010186; omega) with h1010240 | h1010240
          ·
            have e0 : v 0 = -2 := by clear * - h1010240; omega
            have e1 : v 1 = 2 := by clear * - j0 j1 j2 j5 p1 p2 p5 p0 g2 g5 w1009593 l1010068 w1010079 l1010123 w1010197 l1010239 h1010240; omega
            have e2 : v 2 = -1 := by clear * - j2 j5 p5 g2 g5 w1009593 l1010068 w1010079 l1010123 w1010197 l1010239; omega
            have e3 : v 3 = -1 := by clear * - j3 p3 p4 p9 g3 w1009594 l1010069 w1010080 l1010124; omega
            have e4 : v 4 = 2 := by clear * - j0 j2 j4 j5 p1 p4 p5 p9 p0 g2 g5 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010123 l1010124 w1010181 l1010186 w1010197 l1010239 h1010240; omega
            have e5 : v 5 = -1 := by clear * - j2 j5 p5 g2 g5 w1009593 l1010068 w1010079 l1010123 w1010197 l1010239; omega
            have e6 : v 6 = -1 := by clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010068 w1010079 l1010123 w1010128 l1010178; omega
            have e7 : v 7 = 1 := by clear * - j7 g7 w1010127 w1010128 l1010177 l1010178; omega
            have e8 : v 8 = -1 := by clear * - j8 p8 p9 g8 w1010080 l1010124 w1010127 l1010177; omega
            have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010123 l1010124; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T23
          ·
            have e0 : v 0 = -1 := by clear * - h1010240; omega
            have e1 : v 1 = 1 := by clear * - j0 j1 j5 p1 p2 p5 p0 g1 g5 w1009593 l1010068 w1010197 l1010239 h1010240; omega
            have e2 : v 2 = -1 := by clear * - k2 g2 h1010240; omega
            have e3 : v 3 = -1 := by clear * - k3 g3 h1010240; omega
            have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k3 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g6 w1009593 l1010068 w1010128 l1010178 h1010240; omega
            have e5 : v 5 = -1 := by clear * - k5 g5 h1010240; omega
            have e6 : v 6 = -1 := by clear * - k6 g6 h1010240; omega
            have e7 : v 7 = 1 := by clear * - j7 g7 w1010127 w1010128 l1010177 l1010178; omega
            have e8 : v 8 = -1 := by clear * - k8 g8 h1010240; omega
            have e9 : v 9 = 1 := by clear * - j0 j1 j2 j9 k2 p1 p2 p0 g1 g9 w1010080 l1010124 h1010240; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
    ·
      have l1010241 := L5 (0) (s 1 + q) (by clear * - hs1010182; omega) (by clear * - hs1010182; omega)
      have l1010242 := L5 (0) (s 1 + q - 1) (by clear * - hs1010182; omega) (by clear * - hs1010182; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 p0 g0 g2 w1010079 l1010123 w1010180 w1010181 l1010241 l1010242; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1010180 w1010181 l1010241 l1010242; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 p0 g2 w1010079 l1010123 w1010180 w1010181 l1010241 l1010242; omega
      have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 p0 g2 g3 w1010079 l1010123 w1010180 w1010181 l1010241 l1010242; omega
      have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p3 p4 p5 p6 p7 p9 g3 g5 g6 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010123 l1010124 w1010128 l1010178; omega
      have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 p0 g2 g5 w1010079 l1010123 w1010180 w1010181 l1010241 l1010242; omega
      have e6 : v 6 = -1 := by clear * - j0 j2 k6 p1 p2 p0 g2 g6 w1010079 l1010123 w1010180 w1010181 l1010241 l1010242; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w1010127 w1010128 l1010177 l1010178; omega
      have e8 : v 8 = -1 := by clear * - j0 j2 k8 p1 p2 p0 g2 g8 w1010079 l1010123 w1010180 w1010181 l1010241 l1010242; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010123 l1010124; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58

theorem sub1010077 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1009595 : s 4 + q = (s 9 + 0 * K))
    (hs1010074 : s 9 - q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1009593 := Wc (s 4) (s 4 + q) (by ring)
  have w1009594 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1010068 := L9 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - m9 hlast hs1009595; omega)
  have l1010069 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs1009595; omega) (by clear * - hs1009595; omega)
  have w1010072 := Wc (s 9 - q) (s 9) (by ring)
  have w1010073 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1010075 := L4 (0) (s 9 - q) (by clear * - hs1009595; omega) (by clear * - m4 hs1009595; omega)
  have l1010076 := L3 (0) (s 9 - q - 1) (by clear * - m3 hs1009595; omega) (by clear * - hs1009595; omega)
  have A1010078 := loc2t (s 9 + q)
  have w1010079 := Wc (s 9) (s 9 + q) (by ring)
  have w1010080 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1010081 : ((s 0 + 1 * K) < s 9 + q ∧ s 9 + q < (s 1 + 1 * K)) ∨ s 9 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by have hR := rT_20_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010078 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1009595; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1010080 hR; omega); (next => clear * - j9 g9 w1010080 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 p9 g2 g3 w1009594 l1010069 w1010080 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p9 g2 g3 w1009594 l1010069 w1010080 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j9 p3 g3 g9 w1010079 w1010080 hR; omega); (next => clear * - hR; omega)
  clear A1010078
  rcases hs1010081 with hs1010081 | hs1010081 | hs1010081 | hs1010081
  ·
    have l1010082 := L0 (1) (s 9 + q) (by clear * - hs1010081; omega) (by clear * - hs1010081; omega)
    have l1010083 := L0 (1) (s 9 + q - 1) (by clear * - hs1010081; omega) (by clear * - hs1010081; omega)
    have A1010084 := loc2t (s 7 + q)
    have w1010085 := Wc (s 7) (s 7 + q) (by ring)
    have w1010086 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1010087 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010084 (by clear * - m4 m5 m6 hs1009595; omega) (by clear * - m7 m8 hs1010081; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010068 w1010086 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010068 w1010086 hR; omega); (next => clear * - hR; omega)
    clear A1010084
    have l1010088 := L0 (1) (s 7 + q) (by clear * - hs1010087; omega) (by clear * - hs1010087; omega)
    have l1010089 := L0 (1) (s 7 + q - 1) (by clear * - hs1010087; omega) (by clear * - hs1010087; omega)
    have A1010090 := loc2t (s 1 + q)
    have w1010091 := Wc (s 1) (s 1 + q) (by ring)
    have w1010092 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1010093 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010090 (by clear * - hA m4 m5 m6 m7 m8 hs1009595 hs1010081; omega) (by clear * - m1 m2 m3 hs1009595; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w1010086 l1010089 w1010092 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w1010091 w1010092 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 g1 g5 g6 w1009593 l1010068 w1010079 l1010082 w1010091 hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 g1 g5 g6 w1009593 l1010068 w1010079 l1010082 w1010091 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1010069 w1010091 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1010069 w1010091 hR; omega)
    clear A1010090
    rcases hs1010093 with hs1010093 | hs1010093 | hs1010093
    ·
      have l1010094 := L5 (0) (s 1 + q) (by clear * - hs1010093; omega) (by clear * - hs1010093; omega)
      have l1010095 := L5 (0) (s 1 + q - 1) (by clear * - hs1010093; omega) (by clear * - hs1010093; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010079 l1010082; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w1010091 w1010092 l1010094 l1010095; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010079 l1010082; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010079 l1010082; omega
      have e4 : v 4 = 2 := by clear * - j2 j3 j4 j5 p2 p3 p4 p5 p9 g2 g3 g5 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010082 l1010083 w1010091 l1010094; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010079 l1010082; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1010079 l1010082; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w1010085 w1010086 l1010088 l1010089; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010079 l1010082; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010082 l1010083; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
    ·
      have l1010096 := L7 (0) (s 1 + q) (by clear * - hs1010093; omega) (by clear * - m7 hs1010093; omega)
      have l1010097 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs1010093; omega) (by clear * - hs1010093; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010079 l1010082; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1010085 l1010088 w1010091 l1010096; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010079 l1010082; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010079 l1010082; omega
      have e4 : v 4 = 2 := by clear * - j2 j3 j4 j5 j6 p2 p3 p4 p5 p6 p7 p9 g2 g3 g5 g6 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010082 l1010083 w1010085 w1010086 l1010088 l1010089 w1010091 l1010096; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010079 l1010082; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1010079 l1010082; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w1010085 w1010086 l1010088 l1010089; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010079 l1010082; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010082 l1010083; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
    ·
      have l1010098 := L7 (0) (s 1 + q) (by clear * - hs1010093; omega) (by clear * - hs1010093; omega)
      have l1010099 := L7 (0) (s 1 + q - 1) (by clear * - hs1010093; omega) (by clear * - hs1010093; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1010079 l1010082; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1010085 l1010088 w1010091 l1010098; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1010079 l1010082; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w1010079 l1010082; omega
      have e4 : v 4 = 2 := by clear * - j2 j3 j4 j5 j6 p2 p3 p4 p5 p6 p7 p9 g2 g3 g5 g6 w1009593 w1009594 l1010068 l1010069 w1010079 w1010080 l1010082 l1010083 w1010085 w1010086 l1010088 l1010089 w1010091 l1010098; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1010079 l1010082; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1010079 l1010082; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w1010085 w1010086 l1010088 l1010089; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w1010079 l1010082; omega
      have e9 : v 9 = 1 := by clear * - j9 g9 w1010079 w1010080 l1010082 l1010083; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
  ·
    have l1010100 := L1 (1) (s 9 + q) (by clear * - hs1010081; omega) (by clear * - m1 hs1010081; omega)
    have l1010101 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1010081; omega) (by clear * - hs1010081; omega)
    have A1010102 := loc2t (s 7 + q)
    have w1010103 := Wc (s 7) (s 7 + q) (by ring)
    have w1010104 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1010105 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010102 (by clear * - m4 m5 m6 hs1009595; omega) (by clear * - m7 m8 hs1010081; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010068 w1010104 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010068 w1010104 hR; omega); (next => clear * - hR; omega)
    clear A1010102
    have l1010106 := L0 (1) (s 7 + q) (by clear * - hs1010105; omega) (by clear * - hs1010105; omega)
    have l1010107 := L0 (1) (s 7 + q - 1) (by clear * - hs1010105; omega) (by clear * - hs1010105; omega)
    have A1010108 := loc2t (s 8 + q)
    have w1010109 := Wc (s 8) (s 8 + q) (by ring)
    have w1010110 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1010111 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by clear * - m7 m8 hs1010081 hs1010105; omega
    clear A1010108
    have l1010112 := L0 (1) (s 8 + q) (by clear * - hs1010111; omega) (by clear * - hs1010111; omega)
    have l1010113 := L0 (1) (s 8 + q - 1) (by clear * - hs1010111; omega) (by clear * - hs1010111; omega)
    have A1010114 := loc2u (s 1 - q)
    have w1010115 := Wc (s 1 - q) (s 1) (by ring)
    have w1010116 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1010117 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1010081; omega
    clear A1010114
    have l1010118 := L9 (-1) (s 1 - q) (by clear * - hs1010117; omega) (by clear * - m9 hlast hs1010117; omega)
    have l1010119 := L8 (-1) (s 1 - q - 1) (by clear * - hs1010111; omega) (by clear * - hs1010117; omega)
    have A1010120 := loc2u (s 4 - q)
    have w1010121 := Wc (s 4 - q) (s 4) (by ring)
    have w1010122 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (have hR := rU_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010120 (by clear * - m1 m2 m3 hs1010117; omega) (by clear * - hA m4 m5 m6 m7 hs1009595 hs1010081 hs1010111; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1010079 l1010100 w1010122 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1010079 l1010100 w1010122 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1010104 l1010107 w1010121 hR; omega))
  ·
    have l1010123 := L2 (1) (s 9 + q) (by clear * - hs1010081; omega) (by clear * - hs1010081; omega)
    have l1010124 := L2 (1) (s 9 + q - 1) (by clear * - hs1010081; omega) (by clear * - hs1010081; omega)
    exact sub1010125 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1009595 hs1010074 hs1010081
  ·
    have l1010243 := L3 (1) (s 9 + q) (by clear * - hs1010081; omega) (by clear * - hs1010081; omega)
    have l1010244 := L3 (1) (s 9 + q - 1) (by clear * - hs1010081; omega) (by clear * - hs1010081; omega)
    have A1010245 := loc2u (s 1 - q)
    have w1010246 := Wc (s 1 - q) (s 1) (by ring)
    have w1010247 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1010248 : s 1 - q = (s 7 - 1 * K) := by have hR := rU_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010245 (by clear * - m0 m9 hlast hs1009595; omega) (by clear * - m1 m2 hs1010081; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1010079 l1010243 w1010246 w1010247 hR; omega); (next => clear * - j0 j4 p1 p4 p0 g0 g4 w1010079 l1010243 w1010247 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1010079 l1010243 w1010246 w1010247 hR; omega); (next => clear * - j2 j3 j5 j6 p2 p3 p5 p6 g2 g3 g5 g6 w1009593 l1010068 w1010079 l1010243 w1010246 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1010079 l1010243 w1010246 w1010247 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1010079 l1010243 w1010246 w1010247 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1010069 w1010246 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1010069 w1010246 hR; omega)
    clear A1010245
    have l1010249 := L7 (-1) (s 1 - q) (by clear * - hs1010248; omega) (by clear * - m7 hs1010248; omega)
    have l1010250 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs1010248; omega) (by clear * - hs1010248; omega)
    have A1010251 := loc2t (s 1 + q)
    have w1010252 := Wc (s 1) (s 1 + q) (by ring)
    have w1010253 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010251 (by clear * - m0 m9 hlast hs1010081; omega) (by clear * - hq1 hs1010248; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w1010252 hR; omega); (next => clear * - j0 j2 j3 j8 j9 k8 p1 p2 p3 p8 p9 p0 g2 g3 g9 w1010079 l1010243 w1010246 l1010249 w1010253 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1010079 l1010243 w1010252 w1010253 hR; omega); (next => clear * - j0 j4 p1 p4 p0 g0 g4 w1010079 l1010243 w1010253 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1010079 l1010243 w1010252 w1010253 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1010079 l1010243 w1010247 l1010250 w1010252 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p0 g0 g2 g3 w1010079 l1010243 w1010247 l1010250 w1010252 hR; omega))

theorem sub1010070 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1009595 : s 4 + q = (s 9 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1009593 := Wc (s 4) (s 4 + q) (by ring)
  have w1009594 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1010068 := L9 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - m9 hlast hs1009595; omega)
  have l1010069 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs1009595; omega) (by clear * - hs1009595; omega)
  have A1010071 := loc2u (s 9 - q)
  have w1010072 := Wc (s 9 - q) (s 9) (by ring)
  have w1010073 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have hs1010074 : s 9 - q = (s 4 + 0 * K) := by clear * - hs1009595; omega
  clear A1010071
  have l1010075 := L4 (0) (s 9 - q) (by clear * - hs1009595; omega) (by clear * - m4 hs1009595; omega)
  have l1010076 := L3 (0) (s 9 - q - 1) (by clear * - m3 hs1009595; omega) (by clear * - hs1009595; omega)
  exact sub1010077 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1009595 hs1010074

theorem sub1009591 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1009592 := loc2t (s 4 + q)
  have w1009593 := Wc (s 4) (s 4 + q) (by ring)
  have w1009594 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs1009595 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) ∨ s 4 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) ∨ s 4 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by have hR := rT_10_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009592 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w1009594 hR; omega); (next => clear * - j4 g4 w1009594 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j6 p6 g4 g6 w1009593 w1009594 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1009593 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j8 p8 g4 g8 w1009593 w1009594 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 p0 g0 g4 w1009593 w1009594 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 p4 g4 w1009593 hR; omega); (next => clear * - j4 p4 g4 w1009593 hR; omega)
  clear A1009592
  rcases hs1009595 with hs1009595 | hs1009595 | hs1009595 | hs1009595 | hs1009595 | hs1009595 | hs1009595 | hs1009595 | hs1009595
  ·
    have l1009596 := L5 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
    have l1009597 := L5 (0) (s 4 + q - 1) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
    have A1009598 := loc2u (s 7 - q)
    have w1009599 := Wc (s 7 - q) (s 7) (by ring)
    have w1009600 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    have hs1009601 : ((s 5 + 0 * K) < s 7 - q ∧ s 7 - q < (s 6 + 0 * K)) := by have hR := rU_30_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009598 (by clear * - m6 hs1009595; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j4 j6 p6 p7 g4 g6 w1009594 l1009597 w1009600 hR; omega); (next => clear * - j4 j6 p6 p7 g4 g6 w1009594 l1009597 w1009600 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 p7 g7 w1009599 hR; omega); (next => clear * - j7 p7 g7 w1009599 hR; omega)
    clear A1009598
    have l1009602 := L5 (0) (s 7 - q) (by clear * - hs1009601; omega) (by clear * - hs1009601; omega)
    have l1009603 := L5 (0) (s 7 - q - 1) (by clear * - hs1009601; omega) (by clear * - hs1009601; omega)
    have A1009604 := loc2t (s 5 + q)
    have w1009605 := Wc (s 5) (s 5 + q) (by ring)
    have w1009606 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1009607 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) ∨ s 5 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009604 (by clear * - hq1 hq2; omega) (by clear * - hs1009601; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j6 p5 p6 g4 g6 w1009594 l1009597 w1009606 hR; omega)
    clear A1009604
    rcases hs1009607 with hs1009607 | hs1009607
    ·
      have l1009608 := L5 (0) (s 5 + q) (by clear * - hs1009607; omega) (by clear * - hs1009607; omega)
      have l1009609 := L5 (0) (s 5 + q - 1) (by clear * - hs1009607; omega) (by clear * - hs1009607; omega)
      have A1009610 := loc2u (s 6 - q)
      have w1009611 := Wc (s 6 - q) (s 6) (by ring)
      have w1009612 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      have hs1009613 : ((s 5 + 0 * K) < s 6 - q ∧ s 6 - q < (s 6 + 0 * K)) := by clear * - hs1009607; omega
      clear A1009610
      have l1009614 := L5 (0) (s 6 - q) (by clear * - hs1009607; omega) (by clear * - hs1009607; omega)
      have l1009615 := L5 (0) (s 6 - q - 1) (by clear * - hs1009607; omega) (by clear * - hs1009607; omega)
      have A1009616 := loc2u (s 1 - q)
      have w1009617 := Wc (s 1 - q) (s 1) (by ring)
      have w1009618 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs1009619 : s 1 - q = (s 9 - 1 * K) ∨ ((s 9 - 1 * K) < s 1 - q ∧ s 1 - q < (s 0 + 0 * K)) := by have hR := rU_12_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009616 (by clear * - m0 m6 m7 m8 m9 hlast hs1009607; omega) (by clear * - hs1009607; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009597 w1009617 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p7 g2 g3 w1009594 l1009597 w1009600 l1009603 w1009617 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p7 g2 g3 w1009594 l1009597 w1009600 l1009603 w1009617 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009597 w1009599 l1009602 w1009617 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009597 w1009599 l1009602 w1009617 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w1009594 l1009597 w1009599 l1009602 w1009617 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w1009594 l1009597 w1009599 l1009602 w1009617 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w1009617 hR; omega); (next => clear * - j1 p1 g1 w1009617 hR; omega)
      clear A1009616
      rcases hs1009619 with hs1009619 | hs1009619
      ·
        have l1009620 := L9 (-1) (s 1 - q) (by clear * - hs1009619; omega) (by clear * - m9 hlast hs1009619; omega)
        have l1009621 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1009619; omega) (by clear * - hs1009619; omega)
        have A1009622 := loc2t (s 1 + q)
        have w1009623 := Wc (s 1) (s 1 + q) (by ring)
        have w1009624 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009622 (by clear * - hA m6 m7 m8 hs1009607 hs1009619; omega) (by clear * - m1 m2 m3 m4 hs1009607; omega); clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009597 w1009623 hR; omega)
      ·
        have l1009625 := L9 (-1) (s 1 - q) (by clear * - hs1009619; omega) (by clear * - hs1009619; omega)
        have l1009626 := L9 (-1) (s 1 - q - 1) (by clear * - hs1009619; omega) (by clear * - hs1009619; omega)
        have A1009627 := loc2t (s 1 + q)
        have w1009628 := Wc (s 1) (s 1 + q) (by ring)
        have w1009629 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009627 (by clear * - hA m6 m7 m8 hs1009607 hs1009619; omega) (by clear * - m1 m2 m3 m4 hs1009607; omega); clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009597 w1009628 hR; omega)
    ·
      have l1009630 := L6 (0) (s 5 + q) (by clear * - hs1009607; omega) (by clear * - hs1009601; omega)
      have l1009631 := L5 (0) (s 5 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs1009607; omega)
      have A1009632 := loc2u (s 6 - q)
      have w1009633 := Wc (s 6 - q) (s 6) (by ring)
      have w1009634 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      have hs1009635 : s 6 - q = (s 5 + 0 * K) := by clear * - hs1009607; omega
      clear A1009632
      have l1009636 := L5 (0) (s 6 - q) (by clear * - hs1009607; omega) (by clear * - hq1 hq2; omega)
      have l1009637 := L4 (0) (s 6 - q - 1) (by clear * - hs1009595; omega) (by clear * - hs1009607; omega)
      have A1009638 := loc2u (s 1 - q)
      have w1009639 := Wc (s 1 - q) (s 1) (by ring)
      have w1009640 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs1009641 : s 1 - q = (s 9 - 1 * K) ∨ ((s 9 - 1 * K) < s 1 - q ∧ s 1 - q < (s 0 + 0 * K)) := by have hR := rU_12_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009638 (by clear * - m0 m7 m8 m9 hlast hs1009601; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009597 w1009639 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p7 g2 g3 w1009594 l1009597 w1009600 l1009603 w1009639 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p7 g2 g3 w1009594 l1009597 w1009600 l1009603 w1009639 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009597 w1009599 l1009602 w1009639 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009597 w1009599 l1009602 w1009639 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w1009594 l1009597 w1009599 l1009602 w1009639 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w1009594 l1009597 w1009599 l1009602 w1009639 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w1009639 hR; omega); (next => clear * - j1 p1 g1 w1009639 hR; omega)
      clear A1009638
      rcases hs1009641 with hs1009641 | hs1009641
      ·
        have l1009642 := L9 (-1) (s 1 - q) (by clear * - hs1009641; omega) (by clear * - m9 hlast hs1009641; omega)
        have l1009643 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1009641; omega) (by clear * - hs1009641; omega)
        have A1009644 := loc2t (s 1 + q)
        have w1009645 := Wc (s 1) (s 1 + q) (by ring)
        have w1009646 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009644 (by clear * - hA m0 m7 m8 m9 hlast hs1009601 hs1009641; omega) (by clear * - m1 m2 m3 hs1009595; omega); clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009597 w1009645 hR; omega)
      ·
        have l1009647 := L9 (-1) (s 1 - q) (by clear * - hs1009641; omega) (by clear * - hs1009641; omega)
        have l1009648 := L9 (-1) (s 1 - q - 1) (by clear * - hs1009641; omega) (by clear * - hs1009641; omega)
        have A1009649 := loc2t (s 1 + q)
        have w1009650 := Wc (s 1) (s 1 + q) (by ring)
        have w1009651 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1009649 (by clear * - hA m6 m7 m8 hs1009601 hs1009641; omega) (by clear * - m1 m2 m3 hs1009595; omega); clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1009597 w1009650 hR; omega)
  ·
    have l1009652 := L7 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - m7 hs1009595; omega)
    have l1009653 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs1009595; omega) (by clear * - hs1009595; omega)
    exact sub1009654 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1009595
  ·
    have l1009909 := L7 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
    have l1009910 := L7 (0) (s 4 + q - 1) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
    exact sub1009911 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1009595
  ·
    have l1010003 := L8 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
    have l1010004 := L8 (0) (s 4 + q - 1) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
    have A1010005 := loc2t (s 7 + q)
    have w1010006 := Wc (s 7) (s 7 + q) (by ring)
    have w1010007 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1010008 : s 7 + q = (s 1 + 1 * K) := by have hR := rT_18_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010005 (by clear * - m4 m5 m6 hs1009595; omega) (by clear * - hq1 m7 hs1009595; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010003 w1010007 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010003 w1010007 hR; omega); (next => clear * - j5 j6 j8 p5 p6 p7 p8 g5 g6 g8 w1009593 l1010003 w1010006 w1010007 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w1010006 w1010007 hR; omega); (next => clear * - j5 j6 j8 p5 p6 p7 p8 g5 g6 g8 w1009593 l1010003 w1010006 w1010007 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 j5 j6 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 w1009593 w1009594 l1010003 l1010004 w1010007 hR; omega); (next => clear * - j2 j3 j5 j6 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 w1009593 w1009594 l1010003 l1010004 w1010007 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1010003 l1010004 w1010007 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1010003 l1010004 w1010007 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w1009593 l1010003 w1010006 hR; omega)
    clear A1010005
    have l1010009 := L1 (1) (s 7 + q) (by clear * - hs1010008; omega) (by clear * - m1 hs1010008; omega)
    have l1010010 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs1010008; omega) (by clear * - hs1010008; omega)
    have A1010011 := loc2t (s 1 + q)
    have w1010012 := Wc (s 1) (s 1 + q) (by ring)
    have w1010013 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1010014 : s 1 + q = (s 4 + 0 * K) := by have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010011 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1010008; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w1010013 hR; omega); (next => clear * - j1 g1 w1010013 hR; omega); (next => clear * - j3 j5 j6 p1 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1010003 l1010004 w1010007 l1010010 w1010013 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1010012 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1010012 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w1010007 l1010010 w1010013 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w1009593 w1009594 l1010003 l1010004 w1010012 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w1009593 w1009594 l1010003 l1010004 w1010012 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w1010012 w1010013 hR; omega); (next => clear * - j2 j3 j5 j6 p2 p3 p4 p5 p6 g2 g3 g5 g6 w1009593 w1009594 l1010003 l1010004 w1010012 hR; omega)
    clear A1010011
    have l1010015 := L4 (0) (s 1 + q) (by clear * - hs1010014; omega) (by clear * - m4 hs1010014; omega)
    have l1010016 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs1010014; omega) (by clear * - hs1010014; omega)
    have A1010017 := loc2t (s 0 + q)
    have w1010018 := Wc (s 0) (s 0 + q) (by ring)
    have w1010019 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1010020 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_4_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010017 (by clear * - m7 m9 hlast hs1009595 hs1010008; omega) (by clear * - m0 hs1010014; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1010018 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1010003 l1010004 w1010007 l1010010 w1010018 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1010003 l1010004 w1010007 l1010010 w1010018 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 j9 p2 p3 p9 p0 g2 g3 g9 w1009593 l1010003 w1010012 l1010015 w1010019 hR; omega)
    clear A1010017
    have l1010021 := L3 (0) (s 0 + q) (by clear * - hs1010020; omega) (by clear * - m0 hs1010014; omega)
    have l1010022 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1010020; omega) (by clear * - hs1010020; omega)
    have A1010023 := loc2t (s 6 + q)
    have w1010024 := Wc (s 6) (s 6 + q) (by ring)
    have w1010025 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1010026 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010023 (by clear * - m4 m5 hs1009595; omega) (by clear * - m6 hs1010008; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w1009593 l1010003 w1010024 hR; omega); (next => clear * - j0 j5 j6 p1 p4 p5 p6 p0 g0 g5 g6 w1009593 w1009594 l1010003 l1010004 w1010013 l1010016 w1010024 hR; omega); (next => clear * - j0 j5 j6 p1 p4 p5 p6 p0 g0 g5 g6 w1009593 w1009594 l1010003 l1010004 w1010013 l1010016 w1010024 hR; omega); (next => clear * - j5 j9 p5 p6 p9 g5 g9 w1009593 l1010003 w1010025 hR; omega); (next => clear * - hR; omega)
    clear A1010023
    have l1010027 := L0 (1) (s 6 + q) (by clear * - hs1010026; omega) (by clear * - hs1010026; omega)
    have l1010028 := L0 (1) (s 6 + q - 1) (by clear * - hs1010026; omega) (by clear * - hs1010026; omega)
    have A1010029 := loc2t (s 9 + q)
    have w1010030 := Wc (s 9) (s 9 + q) (by ring)
    have w1010031 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1010032 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010029 (by clear * - m7 hs1009595 hs1010008; omega) (by clear * - m9 hlast hs1010020; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 p9 g2 g3 w1009594 l1010004 w1010031 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p9 g2 g3 w1009594 l1010004 w1010031 hR; omega); (next => clear * - hR; omega)
    clear A1010029
    have l1010033 := L2 (1) (s 9 + q) (by clear * - hs1010032; omega) (by clear * - hs1010032; omega)
    have l1010034 := L2 (1) (s 9 + q - 1) (by clear * - hs1010032; omega) (by clear * - hs1010032; omega)
    have A1010035 := loc2u (s 0 - q)
    have w1010036 := Wc (s 0 - q) (s 0) (by ring)
    have w1010037 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1010038 : s 0 - q = (s 5 - 1 * K) := by have hR := rU_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010035 (by clear * - m9 hlast hs1009595; omega) (by clear * - hs1010026; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1010007 l1010010 w1010036 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j9 p5 p9 p0 g5 g9 w1009593 l1010003 w1010037 hR; omega)
    clear A1010035
    have l1010039 := L5 (-1) (s 0 - q) (by clear * - hs1010038; omega) (by clear * - hs1010026; omega)
    have l1010040 := L4 (-1) (s 0 - q - 1) (by clear * - m9 hlast hs1009595; omega) (by clear * - hs1010038; omega)
    have A1010041 := loc2t (s 5 + q)
    have w1010042 := Wc (s 5) (s 5 + q) (by ring)
    have w1010043 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1010044 : s 5 + q = (s 0 + 1 * K) := by clear * - hs1010038; omega
    clear A1010041
    have l1010045 := L0 (1) (s 5 + q) (by clear * - hs1010044; omega) (by clear * - m5 m6 hs1010008; omega)
    have l1010046 := L9 (0) (s 5 + q - 1) (by clear * - m9 hlast hs1010038; omega) (by clear * - hs1010044; omega)
    have A1010047 := loc2u (s 1 - q)
    have w1010048 := Wc (s 1 - q) (s 1) (by ring)
    have w1010049 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1010050 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1010008; omega
    clear A1010047
    have l1010051 := L7 (-1) (s 1 - q) (by clear * - hs1010050; omega) (by clear * - m7 hs1010050; omega)
    have l1010052 := L6 (-1) (s 1 - q - 1) (by clear * - hs1010026; omega) (by clear * - hs1010008; omega)
    have A1010053 := loc2u (s 3 - q)
    have w1010054 := Wc (s 3 - q) (s 3) (by ring)
    have w1010055 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1010056 : s 3 - q = (s 0 + 0 * K) := by clear * - hs1010020; omega
    clear A1010053
    have l1010057 := L0 (0) (s 3 - q) (by clear * - hs1010020; omega) (by clear * - m3 hs1010014; omega)
    have l1010058 := L9 (-1) (s 3 - q - 1) (by clear * - hs1010032; omega) (by clear * - hs1010020; omega)
    have A1010059 := loc2u (s 4 - q)
    have w1010060 := Wc (s 4 - q) (s 4) (by ring)
    have w1010061 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs1010062 : s 4 - q = (s 1 + 0 * K) := by clear * - hs1010014; omega
    clear A1010059
    have l1010063 := L1 (0) (s 4 - q) (by clear * - hs1010014; omega) (by clear * - m1 hs1010014; omega)
    have l1010064 := L0 (0) (s 4 - q - 1) (by clear * - hs1010014 hs1010026; omega) (by clear * - hs1010014; omega)
    have A1010065 := loc2u (s 6 - q)
    have w1010066 := Wc (s 6 - q) (s 6) (by ring)
    have w1010067 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    exfalso; (have hR := rU_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010065 (by clear * - m9 hlast hs1009595 hs1010014 hs1010026; omega) (by clear * - hA m6 hs1009595 hs1010008 hs1010014 hs1010032; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 j5 p2 p3 p4 p5 p6 g2 g3 g5 w1009593 w1009594 l1010003 l1010004 w1010067 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 p6 g2 g3 g5 w1009593 w1009594 l1010003 l1010004 w1010067 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 g3 g5 g6 w1009593 w1009594 l1010003 l1010004 w1010066 hR; omega))
  ·
    have l1010068 := L9 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - m9 hlast hs1009595; omega)
    have l1010069 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs1009595; omega) (by clear * - hs1009595; omega)
    exact sub1010070 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1009595
  ·
    have l1010254 := L9 (0) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
    have l1010255 := L9 (0) (s 4 + q - 1) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
    have A1010256 := loc2u (s 1 - q)
    have w1010257 := Wc (s 1 - q) (s 1) (by ring)
    have w1010258 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1010259 : s 1 - q = (s 7 - 1 * K) := by have hR := rU_10_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010256 (by clear * - m0 hs1009595; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009594 l1010255 w1010257 w1010258 hR; omega); (next => clear * - j0 j4 p1 p0 g0 g4 w1009594 l1010255 w1010258 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009594 l1010255 w1010257 w1010258 hR; omega); (next => clear * - j2 j3 j5 j6 p2 p3 p4 p5 p6 g2 g3 g5 g6 w1009593 w1009594 l1010254 l1010255 w1010257 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009594 l1010255 w1010257 w1010258 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009594 l1010255 w1010257 w1010258 hR; omega); (next => clear * - j0 j2 j3 j8 p1 p2 p3 p4 p8 p0 g0 g2 g3 g8 w1009594 l1010255 w1010257 w1010258 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009594 l1010255 w1010257 w1010258 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1010255 w1010257 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w1009594 l1010255 w1010257 hR; omega); (next => clear * - j1 p1 g1 w1010257 hR; omega); (next => clear * - j1 p1 g1 w1010257 hR; omega)
    clear A1010256
    have l1010260 := L7 (-1) (s 1 - q) (by clear * - hs1010259; omega) (by clear * - m7 hs1010259; omega)
    have l1010261 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs1010259; omega) (by clear * - hs1010259; omega)
    have A1010262 := loc2t (s 1 + q)
    have w1010263 := Wc (s 1) (s 1 + q) (by ring)
    have w1010264 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010262 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1010259; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w1010264 hR; omega); (next => clear * - j1 g1 w1010264 hR; omega); (next => clear * - j0 j3 p1 p3 p4 p0 g0 g3 w1009594 l1010255 w1010264 hR; omega); (next => clear * - j0 j3 p1 p3 p4 p0 g0 g3 w1009594 l1010255 w1010264 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1010263 hR; omega); (next => clear * - j0 j2 j3 j8 j9 k8 p1 p2 p3 p4 p8 p9 p0 g2 g3 g9 w1009594 l1010255 w1010257 l1010260 w1010264 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009594 l1010255 w1010263 w1010264 hR; omega); (next => clear * - j0 j4 p1 p0 g0 g4 w1009594 l1010255 w1010264 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009594 l1010255 w1010263 w1010264 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009594 l1010255 w1010258 l1010261 w1010263 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w1009594 l1010255 w1010258 l1010261 w1010263 hR; omega))
  ·
    have l1010265 := L0 (1) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
    have l1010266 := L0 (1) (s 4 + q - 1) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
    have A1010267 := loc2t (s 7 + q)
    have w1010268 := Wc (s 7) (s 7 + q) (by ring)
    have w1010269 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1010270 : ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010267 (by clear * - m4 m5 m6 hs1009595; omega) (by clear * - hq1 m7 m8 m9 hlast hs1009595; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010265 w1010269 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010265 w1010269 hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 p7 g1 g5 g6 w1009593 l1010265 w1010269 hR; omega); (next => clear * - j2 j3 j5 j6 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 w1009593 w1009594 l1010265 l1010266 w1010269 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1010265 l1010266 w1010269 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1010265 l1010266 w1010269 hR; omega); (next => clear * - hR; omega)
    clear A1010267
    have l1010271 := L3 (1) (s 7 + q) (by clear * - hs1010270; omega) (by clear * - hs1010270; omega)
    have l1010272 := L3 (1) (s 7 + q - 1) (by clear * - hs1010270; omega) (by clear * - hs1010270; omega)
    have A1010273 := loc2t (s 0 + q)
    have w1010274 := Wc (s 0) (s 0 + q) (by ring)
    have w1010275 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010273 (by clear * - m7 m8 m9 hlast hs1010270; omega) (by clear * - hq1 hs1009595; omega); clear * - j0 j4 p4 g0 g4 w1009593 l1010265 w1010275 hR; omega)
  ·
    have l1010276 := L1 (1) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - m1 hs1009595; omega)
    have l1010277 := L0 (1) (s 4 + q - 1) (by clear * - m0 hs1009595; omega) (by clear * - hs1009595; omega)
    have A1010278 := loc2t (s 1 + q)
    have w1010279 := Wc (s 1) (s 1 + q) (by ring)
    have w1010280 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1010281 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_4_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010278 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1009595; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 g1 w1010280 hR; omega); (next => clear * - j1 g1 w1010280 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1010279 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1010279 hR; omega)
    clear A1010278
    have l1010282 := L2 (0) (s 1 + q) (by clear * - hs1010281; omega) (by clear * - hs1010281; omega)
    have l1010283 := L2 (0) (s 1 + q - 1) (by clear * - hs1010281; omega) (by clear * - hs1010281; omega)
    have A1010284 := loc2t (s 7 + q)
    have w1010285 := Wc (s 7) (s 7 + q) (by ring)
    have w1010286 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1010287 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010284 (by clear * - m4 m5 m6 hs1009595; omega) (by clear * - m0 m7 m8 m9 hlast hs1010281; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010276 w1010286 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1009593 l1010276 w1010286 hR; omega); (next => clear * - hR; omega)
    clear A1010284
    have l1010288 := L2 (1) (s 7 + q) (by clear * - hs1010287; omega) (by clear * - hs1010287; omega)
    have l1010289 := L2 (1) (s 7 + q - 1) (by clear * - hs1010287; omega) (by clear * - hs1010287; omega)
    have A1010290 := loc2t (s 0 + q)
    have w1010291 := Wc (s 0) (s 0 + q) (by ring)
    have w1010292 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1010293 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - m0 m7 m8 m9 hlast hs1010281 hs1010287; omega
    clear A1010290
    have l1010294 := L2 (0) (s 0 + q) (by clear * - hs1010293; omega) (by clear * - hs1010293; omega)
    have l1010295 := L2 (0) (s 0 + q - 1) (by clear * - hs1010293; omega) (by clear * - hs1010293; omega)
    have e0 : v 0 = -1 := by clear * - j0 p1 g0 w1010280 l1010283 w1010292 l1010295; omega
    have e1 : v 1 = 1 := by clear * - j1 g1 w1010279 w1010280 l1010282 l1010283; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w1010280 l1010283 w1010292 l1010295; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w1010280 l1010283 w1010292 l1010295; omega
    have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p1 p3 p4 p5 p6 p7 g3 g5 g6 w1009593 w1009594 l1010276 l1010277 w1010279 w1010280 l1010282 l1010283 w1010286 l1010289; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w1010280 l1010283 w1010292 l1010295; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p1 g6 w1010280 l1010283 w1010292 l1010295; omega
    have e7 : v 7 = 1 := by clear * - j7 g7 w1010285 w1010286 l1010288 l1010289; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p1 g8 w1010280 l1010283 w1010292 l1010295; omega
    have e9 : v 9 = 1 := by clear * - j0 j7 j8 j9 k8 p1 p8 p9 p0 g7 g9 w1010280 l1010283 w1010286 l1010289 w1010292 l1010295; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T58
  ·
    have l1010296 := L2 (1) (s 4 + q) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
    have l1010297 := L2 (1) (s 4 + q - 1) (by clear * - hs1009595; omega) (by clear * - hs1009595; omega)
    have A1010298 := loc2t (s 1 + q)
    have w1010299 := Wc (s 1) (s 1 + q) (by ring)
    have w1010300 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1010301 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010298 (by clear * - m0 m4 m5 m6 m7 m8 m9 hlast hs1009595; omega) (by clear * - hq1 m1 hs1009595; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j3 p3 g1 g3 w1010299 w1010300 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w1010299 hR; omega)
    clear A1010298
    have l1010302 := L2 (0) (s 1 + q) (by clear * - hs1010301; omega) (by clear * - hs1010301; omega)
    have l1010303 := L2 (0) (s 1 + q - 1) (by clear * - hs1010301; omega) (by clear * - hs1010301; omega)
    have A1010304 := loc2t (s 0 + q)
    have w1010305 := Wc (s 0) (s 0 + q) (by ring)
    have w1010306 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1010307 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - m0 m4 m5 m6 m7 m8 m9 hlast hs1009595 hs1010301; omega
    clear A1010304
    have l1010308 := L2 (0) (s 0 + q) (by clear * - hs1010307; omega) (by clear * - hs1010307; omega)
    have l1010309 := L2 (0) (s 0 + q - 1) (by clear * - hs1010307; omega) (by clear * - hs1010307; omega)
    have A1010310 := loc2t (s 5 + q)
    have w1010311 := Wc (s 5) (s 5 + q) (by ring)
    have w1010312 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1010313 : ((s 2 + 1 * K) < s 5 + q ∧ s 5 + q < (s 3 + 1 * K)) := by clear * - m0 m4 m5 m6 m7 m8 m9 hlast hs1009595 hs1010301; omega
    clear A1010310
    have l1010314 := L2 (1) (s 5 + q) (by clear * - hs1010313; omega) (by clear * - hs1010313; omega)
    have l1010315 := L2 (1) (s 5 + q - 1) (by clear * - hs1010313; omega) (by clear * - hs1010313; omega)
    have A1010316 := loc2t (s 6 + q)
    have w1010317 := Wc (s 6) (s 6 + q) (by ring)
    have w1010318 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_26_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1010316 (by clear * - m4 m5 hs1009595; omega) (by clear * - m0 m6 m7 m8 m9 hlast hs1010301; omega); clear * - j5 j6 p5 p6 g5 g6 w1009593 l1010296 w1010317 hR; omega)
theorem sub2004511 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004484 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    (hs2004496 : s 6 + q = (s 0 + 1 * K))
    (hs2004508 : s 0 - q = (s 6 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004482 := Wc (s 7) (s 7 + q) (by ring)
  have w2004483 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2004490 := L0 (1) (s 7 + q) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
  have l2004491 := L0 (1) (s 7 + q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
  have w2004494 := Wc (s 6) (s 6 + q) (by ring)
  have w2004495 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l2004502 := L0 (1) (s 6 + q) (by clear * - hs2004496; omega) (by clear * - m6 hs2004484; omega)
  have l2004503 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs2004496; omega) (by clear * - hs2004496; omega)
  have w2004506 := Wc (s 0 - q) (s 0) (by ring)
  have w2004507 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l2004509 := L6 (-1) (s 0 - q) (by clear * - hs2004508; omega) (by clear * - hs2004484; omega)
  have l2004510 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2004496; omega) (by clear * - hs2004496; omega)
  have A2004512 := loc2u (s 1 - q)
  have w2004513 := Wc (s 1 - q) (s 1) (by ring)
  have w2004514 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs2004515 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) ∨ s 1 - q = (s 8 - 1 * K) ∨ ((s 9 - 1 * K) < s 1 - q ∧ s 1 - q < (s 0 + 0 * K)) := by have hR := rU_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004512 (by clear * - hs2004484; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 k6 p1 p7 p8 p0 g7 g8 w2004495 l2004503 w2004514 hR; omega); (next => clear * - j7 j8 p1 p8 g7 g8 w2004483 l2004491 w2004514 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w2004513 hR; omega); (next => clear * - j1 p1 g1 w2004513 hR; omega)
  clear A2004512
  rcases hs2004515 with hs2004515 | hs2004515 | hs2004515
  ·
    have l2004516 := L7 (-1) (s 1 - q) (by clear * - hs2004484; omega) (by clear * - hs2004515; omega)
    have l2004517 := L7 (-1) (s 1 - q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004515; omega)
    have A2004518 := loc2t (s 4 + q)
    have w2004519 := Wc (s 4) (s 4 + q) (by ring)
    have w2004520 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2004521 : s 4 + q = (s 7 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004518 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 hs2004508; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w2004520 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p6 p0 g0 g2 g3 w2004482 l2004490 w2004495 l2004503 w2004513 l2004516 w2004519 w2004520 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p6 p0 g0 g2 g3 w2004482 l2004490 w2004495 l2004503 w2004513 l2004516 w2004520 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p6 p0 g0 g2 g3 w2004482 l2004490 w2004495 l2004503 w2004513 l2004516 w2004520 hR; omega); (next => clear * - j0 j2 j3 j5 p2 p3 p4 p5 p6 p0 g0 g2 g3 g5 w2004482 l2004490 w2004495 l2004503 w2004513 l2004516 w2004519 w2004520 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004513 l2004516 w2004520 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004513 l2004516 w2004520 hR; omega); (next => clear * - j0 j2 j3 j5 p2 p3 p4 p5 p6 p0 g0 g2 g3 g5 w2004482 l2004490 w2004495 l2004503 w2004513 l2004516 w2004519 w2004520 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w2004513 l2004516 w2004520 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004482 l2004490 w2004513 l2004516 w2004520 hR; omega)
    clear A2004518
    have l2004522 := L7 (0) (s 4 + q) (by clear * - hs2004521; omega) (by clear * - hs2004515 hs2004521; omega)
    have l2004523 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs2004521; omega) (by clear * - hs2004521; omega)
    have A2004524 := loc2t (s 1 + q)
    have w2004525 := Wc (s 1) (s 1 + q) (by ring)
    have w2004526 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2004527 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004524 (by clear * - hA m4 m5 m6 hs2004484 hs2004521; omega) (by clear * - m1 m2 m3 hs2004521; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w2004495 l2004503 w2004526 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w2004495 l2004503 w2004526 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004520 l2004523 w2004525 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004520 l2004523 w2004525 hR; omega)
    clear A2004524
    have l2004528 := L5 (0) (s 1 + q) (by clear * - hs2004527; omega) (by clear * - hs2004527; omega)
    have l2004529 := L5 (0) (s 1 + q - 1) (by clear * - hs2004527; omega) (by clear * - hs2004527; omega)
    have A2004530 := loc2u (s 3 - q)
    have w2004531 := Wc (s 3 - q) (s 3) (by ring)
    have w2004532 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (have hR := rU_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004530 (by clear * - m1 m2 hs2004484; omega) (by clear * - hA m3 hs2004484 hs2004496 hs2004521 hs2004527; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w2004513 l2004516 w2004531 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p8 g2 g3 g8 w2004513 l2004516 w2004531 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2004519 l2004522 w2004531 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p0 g0 g2 g3 w2004482 l2004490 w2004513 l2004516 w2004531 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p0 g0 g2 g3 w2004482 l2004490 w2004513 l2004516 w2004531 hR; omega))
  ·
    have l2004533 := L8 (-1) (s 1 - q) (by clear * - hs2004515; omega) (by clear * - m8 hs2004515; omega)
    have l2004534 := L7 (-1) (s 1 - q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004515; omega)
    have A2004535 := loc2t (s 8 + q)
    have w2004536 := Wc (s 8) (s 8 + q) (by ring)
    have w2004537 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2004538 : s 8 + q = (s 1 + 1 * K) := by clear * - hs2004515; omega
    clear A2004535
    have l2004539 := L1 (1) (s 8 + q) (by clear * - hs2004515; omega) (by clear * - m1 hs2004515; omega)
    have l2004540 := L0 (1) (s 8 + q - 1) (by clear * - m7 hs2004484; omega) (by clear * - hs2004515; omega)
    have A2004541 := loc2u (s 4 - q)
    have w2004542 := Wc (s 4 - q) (s 4) (by ring)
    have w2004543 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2004544 : ((s 9 - 1 * K) < s 4 - q ∧ s 4 - q < (s 0 + 0 * K)) ∨ s 4 - q = (s 1 + 0 * K) ∨ ((s 2 + 0 * K) < s 4 - q ∧ s 4 - q < (s 3 + 0 * K)) := by have hR := rU_18_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004541 (by clear * - m1 m2 m3 hs2004515; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004513 l2004533 w2004543 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004513 l2004533 w2004543 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 p0 g0 g4 w2004542 w2004543 hR; omega); (next => clear * - j0 j5 p5 p6 p0 g0 g5 w2004495 l2004503 w2004542 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004543 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004543 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 p4 g4 w2004542 hR; omega); (next => clear * - j4 p4 g4 w2004542 hR; omega)
    clear A2004541
    rcases hs2004544 with hs2004544 | hs2004544 | hs2004544
    ·
      have l2004545 := L9 (-1) (s 4 - q) (by clear * - hs2004544; omega) (by clear * - hs2004544; omega)
      have l2004546 := L9 (-1) (s 4 - q - 1) (by clear * - hs2004544; omega) (by clear * - hs2004544; omega)
      have A2004547 := loc2t (s 1 + q)
      have w2004548 := Wc (s 1) (s 1 + q) (by ring)
      have w2004549 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004547 (by clear * - hs2004484 hs2004544; omega) (by clear * - hq1 hs2004515; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004543 l2004546 w2004548 w2004549 hR; omega); (next => clear * - j0 j4 p1 p0 g0 g4 w2004543 l2004546 w2004549 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004543 l2004546 w2004548 w2004549 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p7 p0 g0 g2 g3 w2004483 l2004491 w2004543 l2004546 w2004548 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p7 p0 g0 g2 g3 w2004483 l2004491 w2004543 l2004546 w2004548 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004482 l2004490 w2004543 l2004546 w2004548 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004482 l2004490 w2004543 l2004546 w2004548 hR; omega))
    ·
      have l2004550 := L1 (0) (s 4 - q) (by clear * - hs2004544; omega) (by clear * - m1 hs2004544; omega)
      have l2004551 := L0 (0) (s 4 - q - 1) (by clear * - hs2004484 hs2004544; omega) (by clear * - hs2004544; omega)
      have A2004552 := loc2t (s 1 + q)
      have w2004553 := Wc (s 1) (s 1 + q) (by ring)
      have w2004554 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2004555 : s 1 + q = (s 4 + 0 * K) := by clear * - hs2004544; omega
      clear A2004552
      have l2004556 := L4 (0) (s 1 + q) (by clear * - hs2004544; omega) (by clear * - m4 hs2004544; omega)
      have l2004557 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004544; omega) (by clear * - hs2004544; omega)
      have A2004558 := loc2t (s 4 + q)
      have w2004559 := Wc (s 4) (s 4 + q) (by ring)
      have w2004560 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2004561 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004558 (by clear * - hA m1 m2 m3 hs2004515 hs2004544; omega) (by clear * - m4 m5 hs2004508; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004513 l2004533 w2004560 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004513 l2004533 w2004560 hR; omega); (next => clear * - hR; omega)
      clear A2004558
      have l2004562 := L9 (0) (s 4 + q) (by clear * - hs2004561; omega) (by clear * - hs2004561; omega)
      have l2004563 := L9 (0) (s 4 + q - 1) (by clear * - hs2004561; omega) (by clear * - hs2004561; omega)
      have A2004564 := loc2t (s 5 + q)
      have w2004565 := Wc (s 5) (s 5 + q) (by ring)
      have w2004566 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs2004567 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m4 m5 hs2004496 hs2004561; omega
      clear A2004564
      have l2004568 := L9 (0) (s 5 + q) (by clear * - hs2004567; omega) (by clear * - hs2004567; omega)
      have l2004569 := L9 (0) (s 5 + q - 1) (by clear * - hs2004567; omega) (by clear * - hs2004567; omega)
      have A2004570 := loc2u (s 7 - q)
      have w2004571 := Wc (s 7 - q) (s 7) (by ring)
      have w2004572 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
      have hs2004573 : ((s 3 + 0 * K) < s 7 - q ∧ s 7 - q < (s 4 + 0 * K)) := by have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004570 (by clear * - m4 m5 m6 hs2004544; omega) (by clear * - m7 m8 hs2004561; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004482 l2004490 w2004560 l2004563 w2004571 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004483 l2004491 w2004560 l2004563 w2004572 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w2004559 w2004560 l2004562 l2004563 w2004572 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w2004559 w2004560 l2004562 l2004563 w2004572 hR; omega); (next => clear * - hR; omega)
      clear A2004570
      have l2004574 := L3 (0) (s 7 - q) (by clear * - hs2004573; omega) (by clear * - hs2004573; omega)
      have l2004575 := L3 (0) (s 7 - q - 1) (by clear * - hs2004573; omega) (by clear * - hs2004573; omega)
      have A2004576 := loc2t (s 0 + q)
      have w2004577 := Wc (s 0) (s 0 + q) (by ring)
      have w2004578 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2004579 : ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) := by clear * - hA m4 m5 m6 m7 hs2004508 hs2004515 hs2004544 hs2004573; omega
      clear A2004576
      have l2004580 := L3 (0) (s 0 + q) (by clear * - hs2004579; omega) (by clear * - hs2004579; omega)
      have l2004581 := L3 (0) (s 0 + q - 1) (by clear * - hs2004579; omega) (by clear * - hs2004579; omega)
      have A2004582 := loc2u (s 8 - q)
      have w2004583 := Wc (s 8 - q) (s 8) (by ring)
      have w2004584 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
      exfalso; (have hR := rU_28_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004582 (by clear * - m7 hs2004573; omega) (by clear * - m8 hs2004561; omega); clear * - j2 j3 p2 p3 g2 g3 w2004513 l2004533 w2004583 hR; omega)
    ·
      have l2004585 := L2 (0) (s 4 - q) (by clear * - hs2004544; omega) (by clear * - hs2004544; omega)
      have l2004586 := L2 (0) (s 4 - q - 1) (by clear * - hs2004544; omega) (by clear * - hs2004544; omega)
      have A2004587 := loc2t (s 1 + q)
      have w2004588 := Wc (s 1) (s 1 + q) (by ring)
      have w2004589 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004587 (by clear * - hA m1 m4 m5 m6 hs2004484 hs2004544; omega) (by clear * - m1 hs2004544; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w2004495 l2004503 w2004542 l2004585 w2004589 hR; omega); (next => clear * - j1 j3 p3 g1 g3 w2004588 w2004589 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2004588 hR; omega))
  ·
    have l2004590 := L9 (-1) (s 1 - q) (by clear * - hs2004515; omega) (by clear * - hs2004515; omega)
    have l2004591 := L9 (-1) (s 1 - q - 1) (by clear * - hs2004515; omega) (by clear * - hs2004515; omega)
    have A2004592 := loc2t (s 4 + q)
    have w2004593 := Wc (s 4) (s 4 + q) (by ring)
    have w2004594 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2004595 : s 4 + q = (s 7 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004592 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 hs2004496; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w2004594 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p6 g2 g3 w2004495 l2004503 w2004513 l2004590 w2004593 w2004594 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p6 g2 g3 w2004495 l2004503 w2004513 l2004590 w2004594 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p6 g2 g3 w2004495 l2004503 w2004513 l2004590 w2004594 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 p6 g2 g3 g5 w2004495 l2004503 w2004513 l2004590 w2004593 w2004594 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 p6 g2 g3 g5 w2004495 l2004503 w2004513 l2004590 w2004593 w2004594 hR; omega); (next => clear * - j2 j3 j7 p1 p2 p3 p4 g2 g3 g7 w2004483 l2004491 w2004513 w2004514 l2004590 l2004591 w2004594 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 p6 g2 g3 g5 w2004495 l2004503 w2004513 l2004590 w2004593 w2004594 hR; omega); (next => clear * - j2 j3 j8 p1 p2 p3 p4 p8 g2 g3 g8 w2004482 l2004490 w2004513 w2004514 l2004590 l2004591 w2004594 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004513 l2004590 w2004594 hR; omega)
    clear A2004592
    have l2004596 := L7 (0) (s 4 + q) (by clear * - hs2004595; omega) (by clear * - m7 hs2004595; omega)
    have l2004597 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs2004595; omega) (by clear * - hs2004595; omega)
    have A2004598 := loc2t (s 1 + q)
    have w2004599 := Wc (s 1) (s 1 + q) (by ring)
    have w2004600 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2004601 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004598 (by clear * - hA m4 m5 m6 m7 m8 hs2004515 hs2004595; omega) (by clear * - m1 m2 m3 hs2004595; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j5 p5 p6 g1 g5 w2004495 l2004503 w2004513 l2004590 w2004600 hR; omega); (next => clear * - j1 j5 p5 p6 g1 g5 w2004495 l2004503 w2004513 l2004590 w2004600 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004594 l2004597 w2004599 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004594 l2004597 w2004599 hR; omega)
    clear A2004598
    have l2004602 := L5 (0) (s 1 + q) (by clear * - hs2004601; omega) (by clear * - hs2004601; omega)
    have l2004603 := L5 (0) (s 1 + q - 1) (by clear * - hs2004601; omega) (by clear * - hs2004601; omega)
    have A2004604 := loc2t (s 8 + q)
    have w2004605 := Wc (s 8) (s 8 + q) (by ring)
    have w2004606 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004604 (by clear * - m7 hs2004484; omega) (by clear * - m8 hs2004515; omega); clear * - j1 j5 j8 p1 p5 p6 p8 g1 g5 g8 w2004495 l2004503 w2004513 l2004590 w2004593 l2004596 w2004605 hR; omega)

theorem sub2004504 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004484 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    (hs2004496 : s 6 + q = (s 0 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004482 := Wc (s 7) (s 7 + q) (by ring)
  have w2004483 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2004490 := L0 (1) (s 7 + q) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
  have l2004491 := L0 (1) (s 7 + q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
  have w2004494 := Wc (s 6) (s 6 + q) (by ring)
  have w2004495 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l2004502 := L0 (1) (s 6 + q) (by clear * - hs2004496; omega) (by clear * - m6 hs2004484; omega)
  have l2004503 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs2004496; omega) (by clear * - hs2004496; omega)
  have A2004505 := loc2u (s 0 - q)
  have w2004506 := Wc (s 0 - q) (s 0) (by ring)
  have w2004507 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs2004508 : s 0 - q = (s 6 - 1 * K) := by clear * - hs2004496; omega
  clear A2004505
  have l2004509 := L6 (-1) (s 0 - q) (by clear * - hs2004508; omega) (by clear * - hs2004484; omega)
  have l2004510 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2004496; omega) (by clear * - hs2004496; omega)
  exact sub2004511 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004484 hs2004496 hs2004508

theorem sub2004609 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004484 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    (hs2004496 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004482 := Wc (s 7) (s 7 + q) (by ring)
  have w2004483 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2004490 := L0 (1) (s 7 + q) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
  have l2004491 := L0 (1) (s 7 + q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
  have w2004494 := Wc (s 6) (s 6 + q) (by ring)
  have w2004495 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l2004607 := L0 (1) (s 6 + q) (by clear * - hs2004496; omega) (by clear * - hs2004496; omega)
  have l2004608 := L0 (1) (s 6 + q - 1) (by clear * - hs2004496; omega) (by clear * - hs2004496; omega)
  have A2004610 := loc2u (s 1 - q)
  have w2004611 := Wc (s 1 - q) (s 1) (by ring)
  have w2004612 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs2004613 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) ∨ s 1 - q = (s 8 - 1 * K) ∨ ((s 9 - 1 * K) < s 1 - q ∧ s 1 - q < (s 0 + 0 * K)) := by have hR := rU_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004610 (by clear * - hs2004484; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p1 p8 g7 g8 w2004483 l2004491 w2004612 hR; omega); (next => clear * - j7 j8 p1 p8 g7 g8 w2004483 l2004491 w2004612 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w2004611 hR; omega); (next => clear * - j1 p1 g1 w2004611 hR; omega)
  clear A2004610
  rcases hs2004613 with hs2004613 | hs2004613 | hs2004613
  ·
    have l2004614 := L7 (-1) (s 1 - q) (by clear * - hs2004484; omega) (by clear * - hs2004613; omega)
    have l2004615 := L7 (-1) (s 1 - q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004613; omega)
    have A2004616 := loc2t (s 4 + q)
    have w2004617 := Wc (s 4) (s 4 + q) (by ring)
    have w2004618 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2004619 : s 4 + q = (s 7 + 0 * K) := by have hR := rT_10_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004616 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 m6 hs2004484; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w2004618 hR; omega); (next => clear * - j4 g4 w2004618 hR; omega); (next => clear * - j2 j3 j6 p2 p3 p4 p6 p7 g2 g3 g6 w2004482 w2004483 l2004490 l2004491 w2004611 l2004614 w2004618 hR; omega); (next => clear * - j2 j3 j6 p2 p3 p4 p6 p7 g2 g3 g6 w2004482 w2004483 l2004490 l2004491 w2004611 l2004614 w2004618 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2004617 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004611 l2004614 w2004618 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004611 l2004614 w2004618 hR; omega); (next => clear * - j2 j3 j5 j6 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 w2004482 w2004483 l2004490 l2004491 w2004611 l2004614 w2004617 w2004618 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w2004611 l2004614 w2004618 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004482 l2004490 w2004611 l2004614 w2004618 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004482 l2004490 w2004611 l2004614 w2004618 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2004483 l2004491 w2004617 hR; omega)
    clear A2004616
    have l2004620 := L7 (0) (s 4 + q) (by clear * - hs2004619; omega) (by clear * - hs2004613 hs2004619; omega)
    have l2004621 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs2004619; omega) (by clear * - hs2004619; omega)
    have A2004622 := loc2t (s 1 + q)
    have w2004623 := Wc (s 1) (s 1 + q) (by ring)
    have w2004624 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2004625 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004622 (by clear * - hA m4 m5 m6 hs2004484 hs2004619; omega) (by clear * - m1 m2 m3 hs2004619; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w2004483 l2004491 w2004624 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2004623 w2004624 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004618 l2004621 w2004623 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004618 l2004621 w2004623 hR; omega)
    clear A2004622
    have l2004626 := L5 (0) (s 1 + q) (by clear * - hs2004625; omega) (by clear * - hs2004625; omega)
    have l2004627 := L5 (0) (s 1 + q - 1) (by clear * - hs2004625; omega) (by clear * - hs2004625; omega)
    have A2004628 := loc2u (s 4 - q)
    have w2004629 := Wc (s 4 - q) (s 4) (by ring)
    have w2004630 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (have hR := rU_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004628 (by clear * - m1 m2 m3 hs2004484; omega) (by clear * - m4 hs2004625; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004611 l2004614 w2004630 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004611 l2004614 w2004630 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w2004623 l2004626 w2004629 w2004630 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w2004611 l2004614 w2004630 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004482 l2004490 w2004611 l2004614 w2004630 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004482 l2004490 w2004611 l2004614 w2004630 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2004623 l2004626 w2004629 hR; omega))
  ·
    have l2004631 := L8 (-1) (s 1 - q) (by clear * - hs2004613; omega) (by clear * - m8 hs2004613; omega)
    have l2004632 := L7 (-1) (s 1 - q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004613; omega)
    have A2004633 := loc2t (s 8 + q)
    have w2004634 := Wc (s 8) (s 8 + q) (by ring)
    have w2004635 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2004636 : s 8 + q = (s 1 + 1 * K) := by clear * - hs2004613; omega
    clear A2004633
    have l2004637 := L1 (1) (s 8 + q) (by clear * - hs2004613; omega) (by clear * - m1 hs2004636; omega)
    have l2004638 := L0 (1) (s 8 + q - 1) (by clear * - m6 m7 hs2004496; omega) (by clear * - hs2004613; omega)
    have A2004639 := loc2u (s 4 - q)
    have w2004640 := Wc (s 4 - q) (s 4) (by ring)
    have w2004641 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2004642 : ((s 9 - 1 * K) < s 4 - q ∧ s 4 - q < (s 0 + 0 * K)) ∨ s 4 - q = (s 1 + 0 * K) ∨ ((s 2 + 0 * K) < s 4 - q ∧ s 4 - q < (s 3 + 0 * K)) := by have hR := rU_18_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004639 (by clear * - m1 m2 m3 hs2004613; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004611 l2004631 w2004641 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004611 l2004631 w2004641 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 p0 g0 g4 w2004640 w2004641 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2004483 l2004491 w2004640 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004641 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004641 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 p4 g4 w2004640 hR; omega); (next => clear * - j4 p4 g4 w2004640 hR; omega)
    clear A2004639
    rcases hs2004642 with hs2004642 | hs2004642 | hs2004642
    ·
      have l2004643 := L9 (-1) (s 4 - q) (by clear * - hs2004642; omega) (by clear * - hs2004642; omega)
      have l2004644 := L9 (-1) (s 4 - q - 1) (by clear * - hs2004642; omega) (by clear * - hs2004642; omega)
      have A2004645 := loc2t (s 1 + q)
      have w2004646 := Wc (s 1) (s 1 + q) (by ring)
      have w2004647 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004645 (by clear * - hs2004496 hs2004642; omega) (by clear * - hq1 hs2004613; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004641 l2004644 w2004646 w2004647 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p6 p0 g0 g2 g3 w2004495 l2004608 w2004641 l2004644 w2004646 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p6 p0 g0 g2 g3 w2004495 l2004608 w2004641 l2004644 w2004646 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p7 p0 g0 g2 g3 w2004483 l2004491 w2004641 l2004644 w2004646 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p7 p0 g0 g2 g3 w2004483 l2004491 w2004641 l2004644 w2004646 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004482 l2004490 w2004641 l2004644 w2004646 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004482 l2004490 w2004641 l2004644 w2004646 hR; omega))
    ·
      have l2004648 := L1 (0) (s 4 - q) (by clear * - hs2004642; omega) (by clear * - m1 hs2004642; omega)
      have l2004649 := L0 (0) (s 4 - q - 1) (by clear * - hs2004496 hs2004642; omega) (by clear * - hs2004642; omega)
      have A2004650 := loc2t (s 1 + q)
      have w2004651 := Wc (s 1) (s 1 + q) (by ring)
      have w2004652 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2004653 : s 1 + q = (s 4 + 0 * K) := by clear * - hs2004642; omega
      clear A2004650
      have l2004654 := L4 (0) (s 1 + q) (by clear * - hs2004642; omega) (by clear * - m4 hs2004642; omega)
      have l2004655 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004642; omega) (by clear * - hs2004642; omega)
      have A2004656 := loc2t (s 4 + q)
      have w2004657 := Wc (s 4) (s 4 + q) (by ring)
      have w2004658 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2004659 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004656 (by clear * - hA m8 m9 hlast hs2004496 hs2004613 hs2004642; omega) (by clear * - m4 m5 m6 hs2004484; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004611 l2004631 w2004658 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004611 l2004631 w2004658 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004640 l2004648 w2004657 w2004658 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2004483 l2004491 w2004657 hR; omega)
      clear A2004656
      have l2004660 := L9 (0) (s 4 + q) (by clear * - hs2004659; omega) (by clear * - hs2004659; omega)
      have l2004661 := L9 (0) (s 4 + q - 1) (by clear * - hs2004659; omega) (by clear * - hs2004659; omega)
      have A2004662 := loc2u (s 7 - q)
      have w2004663 := Wc (s 7 - q) (s 7) (by ring)
      have w2004664 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
      have hs2004665 : ((s 3 + 0 * K) < s 7 - q ∧ s 7 - q < (s 4 + 0 * K)) := by have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004662 (by clear * - m4 m5 m6 hs2004642; omega) (by clear * - m7 m8 hs2004659; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004482 l2004490 w2004658 l2004661 w2004663 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004483 l2004491 w2004658 l2004661 w2004664 hR; omega); (next => clear * - j0 j3 j6 p3 p4 p7 p0 g0 g3 g6 w2004495 l2004608 w2004658 l2004661 w2004664 hR; omega); (next => clear * - j0 j3 j6 p3 p4 p7 p0 g0 g3 g6 w2004495 l2004608 w2004658 l2004661 w2004664 hR; omega); (next => clear * - hR; omega)
      clear A2004662
      have l2004666 := L3 (0) (s 7 - q) (by clear * - hs2004665; omega) (by clear * - hs2004665; omega)
      have l2004667 := L3 (0) (s 7 - q - 1) (by clear * - hs2004665; omega) (by clear * - hs2004665; omega)
      have A2004668 := loc2t (s 0 + q)
      have w2004669 := Wc (s 0) (s 0 + q) (by ring)
      have w2004670 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2004671 : ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) := by clear * - hA hs2004484 hs2004642 hs2004659 hs2004665; omega
      clear A2004668
      have l2004672 := L3 (0) (s 0 + q) (by clear * - hs2004671; omega) (by clear * - hs2004671; omega)
      have l2004673 := L3 (0) (s 0 + q - 1) (by clear * - hs2004671; omega) (by clear * - hs2004671; omega)
      have A2004674 := loc2u (s 8 - q)
      have w2004675 := Wc (s 8 - q) (s 8) (by ring)
      have w2004676 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
      exfalso; (have hR := rU_28_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004674 (by clear * - m7 hs2004665; omega) (by clear * - m8 hs2004659; omega); clear * - j2 j3 p2 p3 g2 g3 w2004611 l2004631 w2004675 hR; omega)
    ·
      have l2004677 := L2 (0) (s 4 - q) (by clear * - hs2004642; omega) (by clear * - hs2004642; omega)
      have l2004678 := L2 (0) (s 4 - q - 1) (by clear * - hs2004642; omega) (by clear * - hs2004642; omega)
      have A2004679 := loc2t (s 1 + q)
      have w2004680 := Wc (s 1) (s 1 + q) (by ring)
      have w2004681 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004679 (by clear * - hA m1 m4 m5 m6 hs2004484 hs2004642; omega) (by clear * - m1 hs2004642; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w2004483 l2004491 w2004640 l2004677 w2004681 hR; omega); (next => clear * - j1 j3 p3 g1 g3 w2004680 w2004681 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2004680 hR; omega))
  ·
    have l2004682 := L9 (-1) (s 1 - q) (by clear * - hs2004613; omega) (by clear * - hs2004613; omega)
    have l2004683 := L9 (-1) (s 1 - q - 1) (by clear * - hs2004613; omega) (by clear * - hs2004613; omega)
    have A2004684 := loc2t (s 4 + q)
    have w2004685 := Wc (s 4) (s 4 + q) (by ring)
    have w2004686 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2004687 : s 4 + q = (s 7 + 0 * K) := by have hR := rT_10_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004684 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 m6 m7 m8 hs2004613; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w2004686 hR; omega); (next => clear * - j4 g4 w2004686 hR; omega); (next => clear * - j2 j3 j6 p1 p2 p3 p4 p6 p7 g2 g3 g6 w2004483 l2004491 w2004611 w2004612 l2004682 l2004683 w2004686 hR; omega); (next => clear * - j2 j3 j6 p1 p2 p3 p4 p6 p7 g2 g3 g6 w2004483 l2004491 w2004611 w2004612 l2004682 l2004683 w2004686 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2004685 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 j5 j6 p1 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 w2004483 l2004491 w2004611 w2004612 l2004682 l2004683 w2004685 w2004686 hR; omega); (next => clear * - j2 j3 j7 p1 p2 p3 p4 g2 g3 g7 w2004483 l2004491 w2004611 w2004612 l2004682 l2004683 w2004686 hR; omega); (next => clear * - j2 j3 j5 j6 p1 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 w2004483 l2004491 w2004611 w2004612 l2004682 l2004683 w2004685 w2004686 hR; omega); (next => clear * - j2 j3 j8 p1 p2 p3 p4 p8 g2 g3 g8 w2004482 l2004490 w2004611 w2004612 l2004682 l2004683 w2004686 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004611 l2004682 w2004686 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004611 l2004682 w2004686 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2004483 l2004491 w2004685 hR; omega)
    clear A2004684
    have l2004688 := L7 (0) (s 4 + q) (by clear * - hs2004687; omega) (by clear * - m7 hs2004687; omega)
    have l2004689 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs2004687; omega) (by clear * - hs2004687; omega)
    have A2004690 := loc2t (s 1 + q)
    have w2004691 := Wc (s 1) (s 1 + q) (by ring)
    have w2004692 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2004693 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004690 (by clear * - hA m4 m5 m6 m7 m8 hs2004613 hs2004687; omega) (by clear * - m1 m2 m3 hs2004687; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w2004483 l2004491 w2004692 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2004691 w2004692 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004686 l2004689 w2004691 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004686 l2004689 w2004691 hR; omega)
    clear A2004690
    have l2004694 := L5 (0) (s 1 + q) (by clear * - hs2004693; omega) (by clear * - hs2004693; omega)
    have l2004695 := L5 (0) (s 1 + q - 1) (by clear * - hs2004693; omega) (by clear * - hs2004693; omega)
    have A2004696 := loc2t (s 8 + q)
    have w2004697 := Wc (s 8) (s 8 + q) (by ring)
    have w2004698 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004696 (by clear * - m6 m7 hs2004496; omega) (by clear * - m8 hs2004613; omega); clear * - j1 j5 j8 p1 p5 p8 g1 g5 g8 w2004685 l2004688 w2004691 l2004694 w2004697 hR; omega)

theorem sub2004492 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2004484 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2004482 := Wc (s 7) (s 7 + q) (by ring)
  have w2004483 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l2004490 := L0 (1) (s 7 + q) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
  have l2004491 := L0 (1) (s 7 + q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
  have A2004493 := loc2t (s 6 + q)
  have w2004494 := Wc (s 6) (s 6 + q) (by ring)
  have w2004495 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs2004496 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) ∨ s 6 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004493 (by clear * - hq1 hq2; omega) (by clear * - m6 hs2004484; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j7 p7 g7 w2004494 hR; omega); (next => clear * - j7 p7 g7 w2004494 hR; omega); (next => clear * - j6 j8 p8 g6 g8 w2004494 w2004495 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2004494 hR; omega); (next => clear * - j0 j7 p7 p0 g0 g7 w2004482 l2004490 w2004494 hR; omega); (next => clear * - j0 j7 p7 p0 g0 g7 w2004482 l2004490 w2004494 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A2004493
  rcases hs2004496 with hs2004496 | hs2004496 | hs2004496
  ·
    have l2004497 := L6 (0) (s 6 + q) (by clear * - hs2004496; omega) (by clear * - hs2004496; omega)
    have l2004498 := L6 (0) (s 6 + q - 1) (by clear * - hs2004496; omega) (by clear * - hs2004496; omega)
    have A2004499 := loc2t (s 1 + q)
    have w2004500 := Wc (s 1) (s 1 + q) (by ring)
    have w2004501 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004499 (by clear * - hA hs2004484 hs2004496; omega) (by clear * - m1 m2 m3 m4 m5 hs2004496; omega); clear * - j1 j7 p1 p7 g1 g7 w2004482 l2004490 w2004500 hR; omega)
  ·
    have l2004502 := L0 (1) (s 6 + q) (by clear * - hs2004496; omega) (by clear * - m6 hs2004484; omega)
    have l2004503 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs2004496; omega) (by clear * - hs2004496; omega)
    exact sub2004504 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004484 hs2004496
  ·
    have l2004607 := L0 (1) (s 6 + q) (by clear * - hs2004496; omega) (by clear * - hs2004496; omega)
    have l2004608 := L0 (1) (s 6 + q - 1) (by clear * - hs2004496; omega) (by clear * - hs2004496; omega)
    exact sub2004609 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004484 hs2004496

theorem sub2004480 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2004481 := loc2t (s 7 + q)
  have w2004482 := Wc (s 7) (s 7 + q) (by ring)
  have w2004483 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs2004484 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) ∨ s 7 + q = (s 4 + 1 * K) ∨ ((s 5 + 1 * K) < s 7 + q ∧ s 7 + q < (s 6 + 1 * K)) := by have hR := rT_16_34 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004481 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w2004483 hR; omega); (next => clear * - j7 g7 w2004483 hR; omega); (next => clear * - j8 p8 g8 w2004482 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w2004483 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 p0 g0 g7 w2004482 w2004483 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 g2 g7 w2004482 w2004483 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 p3 g3 g7 w2004482 w2004483 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2004483 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2004483 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 p7 g7 w2004482 hR; omega); (next => clear * - j7 p7 g7 w2004482 hR; omega)
  clear A2004481
  rcases hs2004484 with hs2004484 | hs2004484 | hs2004484 | hs2004484 | hs2004484 | hs2004484 | hs2004484 | hs2004484
  ·
    have l2004485 := L9 (0) (s 7 + q) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
    have l2004486 := L9 (0) (s 7 + q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
    have A2004487 := loc2u (s 0 - q)
    have w2004488 := Wc (s 0 - q) (s 0) (by ring)
    have w2004489 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004487 (by clear * - hs2004484; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j7 p0 g0 g7 w2004483 l2004486 w2004488 hR; omega); (next => clear * - j0 j8 p8 p0 g0 g8 w2004482 l2004485 w2004488 hR; omega); (next => clear * - j0 j8 p8 p0 g0 g8 w2004482 l2004485 w2004488 hR; omega); (next => clear * - j7 j8 p8 p0 g7 g8 w2004483 l2004486 w2004489 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p8 p9 p0 g7 g8 w2004483 l2004486 w2004488 hR; omega))
  ·
    have l2004490 := L0 (1) (s 7 + q) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
    have l2004491 := L0 (1) (s 7 + q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
    exact sub2004492 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2004484
  ·
    have l2004699 := L1 (1) (s 7 + q) (by clear * - hs2004484; omega) (by clear * - m1 hs2004484; omega)
    have l2004700 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs2004484; omega) (by clear * - hs2004484; omega)
    have A2004701 := loc2u (s 1 - q)
    have w2004702 := Wc (s 1 - q) (s 1) (by ring)
    have w2004703 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2004704 : s 1 - q = (s 7 - 1 * K) := by clear * - hs2004484; omega
    clear A2004701
    have l2004705 := L7 (-1) (s 1 - q) (by clear * - hs2004484; omega) (by clear * - m7 hs2004704; omega)
    have l2004706 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs2004704; omega) (by clear * - hs2004484; omega)
    have A2004707 := loc2t (s 4 + q)
    have w2004708 := Wc (s 4) (s 4 + q) (by ring)
    have w2004709 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2004710 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 7 + 0 * K) ∨ ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by have hR := rT_10_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004707 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 m6 hs2004484; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w2004709 hR; omega); (next => clear * - j4 g4 w2004709 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j6 p6 g4 g6 w2004708 w2004709 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2004708 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004482 l2004699 w2004709 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004482 l2004699 w2004709 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w2004482 l2004699 w2004709 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w2004482 l2004699 w2004709 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 p0 g0 g4 w2004708 w2004709 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2004483 l2004700 w2004708 hR; omega)
    clear A2004707
    rcases hs2004710 with hs2004710 | hs2004710 | hs2004710
    ·
      have l2004711 := L5 (0) (s 4 + q) (by clear * - hs2004710; omega) (by clear * - hs2004710; omega)
      have l2004712 := L5 (0) (s 4 + q - 1) (by clear * - hs2004710; omega) (by clear * - hs2004710; omega)
      have A2004713 := loc2t (s 1 + q)
      have w2004714 := Wc (s 1) (s 1 + q) (by ring)
      have w2004715 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004713 (by clear * - hA m0 m6 m7 m8 m9 hlast hs2004484 hs2004710; omega) (by clear * - m1 m2 m3 hs2004710; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 j6 p1 p2 p3 p4 p6 p7 g2 g3 g6 w2004483 l2004700 w2004709 l2004712 w2004714 w2004715 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004709 l2004712 w2004714 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004709 l2004712 w2004714 hR; omega))
    ·
      have l2004716 := L7 (0) (s 4 + q) (by clear * - hs2004710; omega) (by clear * - m7 hs2004710; omega)
      have l2004717 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs2004710; omega) (by clear * - hs2004710; omega)
      have A2004718 := loc2t (s 1 + q)
      have w2004719 := Wc (s 1) (s 1 + q) (by ring)
      have w2004720 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs2004721 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004718 (by clear * - hA m4 m5 m6 hs2004704 hs2004710; omega) (by clear * - hq1 hs2004704; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w2004483 l2004700 w2004720 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2004719 w2004720 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004709 l2004717 w2004719 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004709 l2004717 w2004719 hR; omega)
      clear A2004718
      have l2004722 := L5 (0) (s 1 + q) (by clear * - hs2004721; omega) (by clear * - hs2004721; omega)
      have l2004723 := L5 (0) (s 1 + q - 1) (by clear * - hs2004721; omega) (by clear * - hs2004721; omega)
      have A2004724 := loc2u (s 4 - q)
      have w2004725 := Wc (s 4 - q) (s 4) (by ring)
      have w2004726 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (have hR := rU_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004724 (by clear * - m1 m2 m3 hs2004704; omega) (by clear * - m4 hs2004721; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004482 l2004699 w2004726 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004482 l2004699 w2004726 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w2004719 l2004722 w2004725 w2004726 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w2004482 l2004699 w2004726 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004719 w2004720 l2004722 l2004723 w2004726 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004719 w2004720 l2004722 l2004723 w2004726 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2004719 l2004722 w2004725 hR; omega))
    ·
      have l2004727 := L9 (0) (s 4 + q) (by clear * - hs2004710; omega) (by clear * - hs2004710; omega)
      have l2004728 := L9 (0) (s 4 + q - 1) (by clear * - hs2004710; omega) (by clear * - hs2004710; omega)
      have A2004729 := loc2t (s 1 + q)
      have w2004730 := Wc (s 1) (s 1 + q) (by ring)
      have w2004731 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_4_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004729 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2004704; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2004731 hR; omega); (next => clear * - j1 g1 w2004731 hR; omega); (next => clear * - j0 j3 p1 p3 p4 p0 g0 g3 w2004709 l2004728 w2004731 hR; omega); (next => clear * - j1 j3 p3 g1 g3 w2004730 w2004731 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2004730 hR; omega); (next => clear * - j0 j2 j3 j8 j9 k9 p1 p2 p3 p4 p8 p9 p0 g2 g3 g8 w2004482 l2004699 w2004709 l2004728 w2004731 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004709 l2004728 w2004730 w2004731 hR; omega); (next => clear * - j0 j4 p1 p0 g0 g4 w2004709 l2004728 w2004731 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004709 l2004728 w2004730 w2004731 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p7 p0 g0 g2 g3 w2004483 l2004700 w2004709 l2004728 w2004730 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p7 p0 g0 g2 g3 w2004483 l2004700 w2004709 l2004728 w2004730 hR; omega))
  ·
    have l2004732 := L1 (1) (s 7 + q) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
    have l2004733 := L1 (1) (s 7 + q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
    have A2004734 := loc2t (s 4 + q)
    have w2004735 := Wc (s 4) (s 4 + q) (by ring)
    have w2004736 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_10_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004734 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 m6 hs2004484; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w2004736 hR; omega); (next => clear * - j4 g4 w2004736 hR; omega); (next => clear * - j2 j3 j6 p2 p3 p4 p6 p7 g2 g3 g6 w2004483 l2004733 w2004736 hR; omega); (next => clear * - j2 j3 j6 p2 p3 p4 p6 p7 g2 g3 g6 w2004483 l2004733 w2004736 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p7 g2 g3 w2004483 l2004733 w2004736 hR; omega); (next => clear * - j2 j3 p2 p3 p4 p7 g2 g3 w2004483 l2004733 w2004736 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004482 l2004732 w2004736 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004482 l2004732 w2004736 hR; omega); (next => clear * - j2 j3 j5 j6 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 w2004483 l2004733 w2004735 w2004736 hR; omega); (next => clear * - j2 j3 j8 p2 p3 p4 p8 g2 g3 g8 w2004482 l2004732 w2004736 hR; omega); (next => clear * - j2 j3 j5 j6 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 w2004483 l2004733 w2004735 w2004736 hR; omega); (next => clear * - j0 j4 p0 g0 g4 w2004735 w2004736 hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 p7 g1 g5 g6 w2004483 l2004733 w2004735 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2004483 l2004733 w2004735 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004736 hR; omega))
  ·
    have l2004737 := L2 (1) (s 7 + q) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
    have l2004738 := L2 (1) (s 7 + q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
    have A2004739 := loc2u (s 4 - q)
    have w2004740 := Wc (s 4 - q) (s 4) (by ring)
    have w2004741 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2004742 : s 4 - q = (s 1 + 0 * K) := by have hR := rU_16_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004739 (by clear * - m3 hs2004484; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w2004483 l2004738 w2004740 w2004741 hR; omega); (next => clear * - j3 j7 p3 p4 g3 g7 w2004483 l2004738 w2004741 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w2004483 l2004738 w2004740 w2004741 hR; omega); (next => clear * - j3 j8 p3 p4 p8 g3 g8 w2004482 l2004737 w2004741 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w2004483 l2004738 w2004740 w2004741 hR; omega); (next => clear * - j0 j4 p0 g0 g4 w2004740 w2004741 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w2004483 l2004738 w2004740 w2004741 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004741 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004741 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2004483 l2004738 w2004740 hR; omega); (next => clear * - j4 p4 g4 w2004740 hR; omega); (next => clear * - j4 p4 g4 w2004740 hR; omega)
    clear A2004739
    have l2004743 := L1 (0) (s 4 - q) (by clear * - hs2004742; omega) (by clear * - m1 hs2004742; omega)
    have l2004744 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2004742; omega) (by clear * - hs2004742; omega)
    have A2004745 := loc2t (s 1 + q)
    have w2004746 := Wc (s 1) (s 1 + q) (by ring)
    have w2004747 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2004748 : s 1 + q = (s 4 + 0 * K) := by clear * - hs2004742; omega
    clear A2004745
    have l2004749 := L4 (0) (s 1 + q) (by clear * - hs2004742; omega) (by clear * - m4 hs2004742; omega)
    have l2004750 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2004742; omega) (by clear * - hs2004742; omega)
    have A2004751 := loc2t (s 4 + q)
    have w2004752 := Wc (s 4) (s 4 + q) (by ring)
    have w2004753 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2004754 : s 4 + q = (s 7 + 0 * K) := by have hR := rT_10_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004751 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2004742; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004740 l2004743 w2004753 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004740 l2004743 w2004753 hR; omega); (next => clear * - j3 j6 p3 p4 p6 p7 g3 g6 w2004483 l2004738 w2004753 hR; omega); (next => clear * - j3 j6 p3 p4 p6 p7 g3 g6 w2004483 l2004738 w2004753 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2004752 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w2004483 l2004738 w2004752 w2004753 hR; omega); (next => clear * - j3 j7 p3 p4 g3 g7 w2004483 l2004738 w2004753 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w2004483 l2004738 w2004752 w2004753 hR; omega); (next => clear * - j3 j8 p3 p4 p8 g3 g8 w2004482 l2004737 w2004753 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w2004483 l2004738 w2004752 w2004753 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w2004740 l2004743 w2004752 w2004753 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w2004483 l2004738 w2004741 l2004744 w2004752 hR; omega)
    clear A2004751
    have l2004755 := L7 (0) (s 4 + q) (by clear * - hs2004754; omega) (by clear * - m7 hs2004754; omega)
    have l2004756 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs2004754; omega) (by clear * - hs2004754; omega)
    have A2004757 := loc2t (s 8 + q)
    have w2004758 := Wc (s 8) (s 8 + q) (by ring)
    have w2004759 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004757 (by clear * - m7 hs2004484; omega) (by clear * - m0 m8 m9 hlast hs2004742; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 j8 p5 p6 p7 p8 g5 g6 g8 w2004483 l2004738 w2004752 l2004755 w2004758 hR; omega); (next => clear * - j3 j5 j6 j8 p3 p5 p6 p7 p8 g3 g5 g6 g8 w2004483 l2004738 w2004752 l2004755 w2004758 hR; omega); (next => clear * - j3 j5 j6 p3 p5 p6 p7 p8 g3 g5 g6 w2004483 l2004738 w2004752 l2004755 w2004759 hR; omega))
  ·
    have l2004760 := L3 (1) (s 7 + q) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
    have l2004761 := L3 (1) (s 7 + q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
    have A2004762 := loc2t (s 1 + q)
    have w2004763 := Wc (s 1) (s 1 + q) (by ring)
    have w2004764 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2004765 : s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004762 (by clear * - m0 m7 m8 m9 hlast hs2004484; omega) (by clear * - hq1 m1 m2 hs2004484; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w2004763 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2004763 w2004764 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p7 g2 g3 w2004483 l2004761 w2004763 hR; omega); (next => clear * - j2 j3 p2 p3 p7 g2 g3 w2004483 l2004761 w2004763 hR; omega)
    clear A2004762
    rcases hs2004765 with hs2004765 | hs2004765 | hs2004765
    ·
      have l2004766 := L4 (0) (s 1 + q) (by clear * - hs2004765; omega) (by clear * - m4 hs2004765; omega)
      have l2004767 := L3 (0) (s 1 + q - 1) (by clear * - m0 m7 m8 m9 hlast hs2004484; omega) (by clear * - hs2004765; omega)
      have A2004768 := loc2t (s 0 + q)
      have w2004769 := Wc (s 0) (s 0 + q) (by ring)
      have w2004770 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2004771 : ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) := by clear * - m0 m7 m8 m9 hlast hs2004484 hs2004765; omega
      clear A2004768
      have l2004772 := L3 (0) (s 0 + q) (by clear * - hs2004771; omega) (by clear * - hs2004771; omega)
      have l2004773 := L3 (0) (s 0 + q - 1) (by clear * - hs2004771; omega) (by clear * - hs2004771; omega)
      have A2004774 := loc2t (s 8 + q)
      have w2004775 := Wc (s 8) (s 8 + q) (by ring)
      have w2004776 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      exfalso; (have hR := rT_28_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004774 (by clear * - m7 hs2004484; omega) (by clear * - m8 m9 hlast hs2004771; omega); clear * - j7 j8 p8 g7 g8 w2004483 l2004761 w2004775 hR; omega)
    ·
      have l2004777 := L4 (0) (s 1 + q) (by clear * - hs2004765; omega) (by clear * - hs2004765; omega)
      have l2004778 := L4 (0) (s 1 + q - 1) (by clear * - hs2004765; omega) (by clear * - hs2004765; omega)
      have A2004779 := loc2t (s 0 + q)
      have w2004780 := Wc (s 0) (s 0 + q) (by ring)
      have w2004781 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2004782 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004779 (by clear * - m7 m8 m9 hlast hs2004484; omega) (by clear * - m0 hs2004765; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j3 p1 p2 p3 g0 g2 g3 w2004763 w2004764 l2004777 l2004778 w2004781 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 g0 g2 g3 w2004763 w2004764 l2004777 l2004778 w2004781 hR; omega); (next => clear * - hR; omega)
      clear A2004779
      have l2004783 := L4 (0) (s 0 + q) (by clear * - hs2004782; omega) (by clear * - hs2004782; omega)
      have l2004784 := L4 (0) (s 0 + q - 1) (by clear * - hs2004782; omega) (by clear * - hs2004782; omega)
      have A2004785 := loc2t (s 8 + q)
      have w2004786 := Wc (s 8) (s 8 + q) (by ring)
      have w2004787 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      exfalso; (have hR := rT_28_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004785 (by clear * - m7 hs2004484; omega) (by clear * - m0 m8 m9 hlast hs2004765; omega); rcases hR with hR | hR | hR; (next => clear * - j7 j8 p8 g7 g8 w2004483 l2004761 w2004786 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004764 l2004778 w2004786 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2004764 l2004778 w2004786 hR; omega))
    ·
      have l2004788 := L5 (0) (s 1 + q) (by clear * - hs2004765; omega) (by clear * - hs2004765; omega)
      have l2004789 := L5 (0) (s 1 + q - 1) (by clear * - hs2004765; omega) (by clear * - hs2004765; omega)
      have A2004790 := loc2t (s 0 + q)
      have w2004791 := Wc (s 0) (s 0 + q) (by ring)
      have w2004792 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2004793 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004790 (by clear * - m7 m8 m9 hlast hs2004484; omega) (by clear * - m0 hs2004765; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 p1 p2 p3 g0 g2 g3 w2004763 w2004764 l2004788 l2004789 w2004792 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 g0 g2 g3 w2004763 w2004764 l2004788 l2004789 w2004792 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2004763 l2004788 w2004791 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j6 j7 k6 p1 p2 p3 p6 p7 g2 g3 g7 w2004482 l2004760 w2004763 w2004764 l2004788 l2004789 w2004792 hR; omega)
      clear A2004790
      have l2004794 := L5 (0) (s 0 + q) (by clear * - hs2004793; omega) (by clear * - m0 hs2004765; omega)
      have l2004795 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs2004793; omega) (by clear * - hs2004793; omega)
      have A2004796 := loc2t (s 2 + q)
      have w2004797 := Wc (s 2) (s 2 + q) (by ring)
      have w2004798 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2004799 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004796 (by clear * - m1 hs2004765; omega) (by clear * - hq1 m2 hs2004484; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j7 p3 p7 g3 g7 w2004482 l2004760 w2004797 hR; omega); (next => clear * - j2 j3 p3 p7 g2 g3 w2004483 l2004761 w2004798 hR; omega)
      clear A2004796
      have l2004800 := L5 (0) (s 2 + q) (by clear * - hs2004799; omega) (by clear * - hs2004799; omega)
      have l2004801 := L5 (0) (s 2 + q - 1) (by clear * - hs2004799; omega) (by clear * - hs2004799; omega)
      have A2004802 := loc2t (s 3 + q)
      have w2004803 := Wc (s 3) (s 3 + q) (by ring)
      have w2004804 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2004805 : s 3 + q = (s 6 + 0 * K) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004802 (by clear * - m1 m2 hs2004765; omega) (by clear * - hq1 hs2004484; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w2004763 l2004788 w2004803 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 p7 g3 g7 w2004482 l2004760 w2004804 hR; omega)
      clear A2004802
      have l2004806 := L6 (0) (s 3 + q) (by clear * - hs2004805; omega) (by clear * - hq1 hs2004484; omega)
      have l2004807 := L5 (0) (s 3 + q - 1) (by clear * - m1 m2 hs2004765; omega) (by clear * - hs2004805; omega)
      have A2004808 := loc2t (s 4 + q)
      have w2004809 := Wc (s 4) (s 4 + q) (by ring)
      have w2004810 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2004811 : s 4 + q = (s 8 + 0 * K) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004808 (by clear * - hs2004484 hs2004805; omega) (by clear * - hq1 m4 hs2004793; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 j5 p2 p3 p5 p7 g2 g3 g5 w2004483 l2004761 w2004763 l2004788 w2004809 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p5 g2 g3 g5 w2004482 l2004760 w2004763 l2004788 w2004809 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p5 g2 g3 g5 w2004482 l2004760 w2004763 l2004788 w2004809 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w2004763 l2004788 w2004809 w2004810 hR; omega); (next => clear * - j7 j8 p4 p8 g7 g8 w2004483 l2004761 w2004810 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2004763 w2004764 l2004788 l2004789 w2004810 hR; omega)
      clear A2004808
      have l2004812 := L8 (0) (s 4 + q) (by clear * - hs2004811; omega) (by clear * - m8 hs2004811; omega)
      have l2004813 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs2004811; omega) (by clear * - hs2004811; omega)
      have A2004814 := loc2t (s 5 + q)
      have w2004815 := Wc (s 5) (s 5 + q) (by ring)
      have w2004816 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004814 (by clear * - m4 hs2004811; omega) (by clear * - hq1 hs2004793; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j2 j3 j6 j7 j9 k6 p1 p2 p3 p6 p7 p9 p0 g2 g3 g7 g9 w2004482 l2004760 w2004763 w2004764 l2004788 l2004789 w2004815 hR; omega); (next => clear * - j0 j2 j3 j6 j7 k6 p1 p2 p3 p6 p7 p0 g2 g3 g7 w2004482 l2004760 w2004763 w2004764 l2004788 l2004789 w2004815 hR; omega); (next => clear * - j0 j2 j3 j6 j7 k6 p1 p2 p3 p6 p7 p0 g2 g3 g7 w2004482 l2004760 w2004763 w2004764 l2004788 l2004789 w2004815 hR; omega))
  ·
    have l2004817 := L4 (1) (s 7 + q) (by clear * - hs2004484; omega) (by clear * - m4 hs2004484; omega)
    have l2004818 := L3 (1) (s 7 + q - 1) (by clear * - m3 hs2004484; omega) (by clear * - hs2004484; omega)
    have A2004819 := loc2t (s 4 + q)
    have w2004820 := Wc (s 4) (s 4 + q) (by ring)
    have w2004821 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2004822 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004819 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2004484; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j4 g4 w2004821 hR; omega); (next => clear * - j4 g4 w2004821 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2004820 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2004820 hR; omega)
    clear A2004819
    have l2004823 := L5 (0) (s 4 + q) (by clear * - hs2004822; omega) (by clear * - hs2004822; omega)
    have l2004824 := L5 (0) (s 4 + q - 1) (by clear * - hs2004822; omega) (by clear * - hs2004822; omega)
    have A2004825 := loc2t (s 1 + q)
    have w2004826 := Wc (s 1) (s 1 + q) (by ring)
    have w2004827 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2004828 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004825 (by clear * - m0 m7 m8 m9 hlast hs2004484; omega) (by clear * - m1 m2 m3 hs2004822; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004821 l2004824 w2004826 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2004821 l2004824 w2004826 hR; omega)
    clear A2004825
    have l2004829 := L4 (0) (s 1 + q) (by clear * - hs2004828; omega) (by clear * - hs2004828; omega)
    have l2004830 := L4 (0) (s 1 + q - 1) (by clear * - hs2004828; omega) (by clear * - hs2004828; omega)
    have A2004831 := loc2t (s 0 + q)
    have w2004832 := Wc (s 0) (s 0 + q) (by ring)
    have w2004833 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2004834 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by clear * - m0 m7 m8 m9 hlast hs2004484 hs2004828; omega
    clear A2004831
    have l2004835 := L4 (0) (s 0 + q) (by clear * - hs2004834; omega) (by clear * - hs2004834; omega)
    have l2004836 := L4 (0) (s 0 + q - 1) (by clear * - hs2004834; omega) (by clear * - hs2004834; omega)
    have A2004837 := loc2t (s 8 + q)
    have w2004838 := Wc (s 8) (s 8 + q) (by ring)
    have w2004839 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_30_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004837 (by clear * - m7 hs2004484; omega) (by clear * - m0 m8 m9 hlast hs2004828; omega); clear * - j0 j9 p1 p9 p0 g0 g9 w2004827 l2004830 w2004838 hR; omega)
  ·
    have l2004840 := L5 (1) (s 7 + q) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
    have l2004841 := L5 (1) (s 7 + q - 1) (by clear * - hs2004484; omega) (by clear * - hs2004484; omega)
    have A2004842 := loc2t (s 4 + q)
    have w2004843 := Wc (s 4) (s 4 + q) (by ring)
    have w2004844 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2004845 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) := by have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004842 (by clear * - m0 m1 m2 m3 m7 m8 m9 hlast hs2004484; omega) (by clear * - hq1 m4 hs2004484; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j6 p6 g4 g6 w2004843 w2004844 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2004843 hR; omega)
    clear A2004842
    have l2004846 := L5 (0) (s 4 + q) (by clear * - hs2004845; omega) (by clear * - hs2004845; omega)
    have l2004847 := L5 (0) (s 4 + q - 1) (by clear * - hs2004845; omega) (by clear * - hs2004845; omega)
    have A2004848 := loc2t (s 0 + q)
    have w2004849 := Wc (s 0) (s 0 + q) (by ring)
    have w2004850 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2004851 : ((s 5 + 0 * K) < s 0 + q ∧ s 0 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m7 m8 m9 hlast hs2004484 hs2004845; omega
    clear A2004848
    have l2004852 := L5 (0) (s 0 + q) (by clear * - hs2004851; omega) (by clear * - hs2004851; omega)
    have l2004853 := L5 (0) (s 0 + q - 1) (by clear * - hs2004851; omega) (by clear * - hs2004851; omega)
    have A2004854 := loc2t (s 1 + q)
    have w2004855 := Wc (s 1) (s 1 + q) (by ring)
    have w2004856 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_12_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2004854 (by clear * - m0 m7 m8 m9 hlast hs2004484; omega) (by clear * - m1 m2 m3 hs2004845; omega); clear * - j2 j3 p2 p3 p4 g2 g3 w2004844 l2004847 w2004855 hR; omega)
theorem sub3004758 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3004759 := loc2t (s 0 + q)
  have w3004760 := Wc (s 0) (s 0 + q) (by ring)
  have w3004761 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3004762 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004759 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g7 g8 g9 w3004761 hR; omega); (next => clear * - j1 p1 g1 w3004760 hR; omega); (next => clear * - j1 p1 g1 w3004760 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 p3 p4 p5 p6 p7 p8 p9 p0 g4 g7 g8 g9 w3004760 w3004761 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k5 k6 p4 p5 p6 p7 p8 p9 p0 g4 g7 g8 g9 w3004760 w3004761 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w3004760 w3004761 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k5 k6 p5 p6 p7 p8 p9 p0 g7 g8 g9 w3004760 w3004761 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j8 j9 k6 p6 p7 p8 p9 p0 g7 g8 g9 w3004760 w3004761 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3004761 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3004760 w3004761 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3004761 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3004760 w3004761 hR; omega); (next => clear * - j9 p9 p0 g9 w3004761 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g7 g8 g9 w3004760 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g4 g7 g8 g9 w3004760 hR; omega)
  clear A3004759
  rcases hs3004762 with hs3004762 | hs3004762 | hs3004762 | hs3004762
  ·
    have l3004763 := L2 (0) (s 0 + q) (by clear * - hs3004762; omega) (by clear * - m2 hs3004762; omega)
    have l3004764 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3004762; omega) (by clear * - hs3004762; omega)
    have A3004765 := loc2t (s 7 + q)
    have w3004766 := Wc (s 7) (s 7 + q) (by ring)
    have w3004767 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3004768 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004765 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3004762; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3004767 hR; omega); (next => clear * - j7 g7 w3004767 hR; omega); (next => clear * - j8 p8 g8 w3004766 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3004767 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3004766 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w3004766 w3004767 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3004761 l3004764 w3004766 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3004761 l3004764 w3004766 hR; omega)
    clear A3004765
    have l3004769 := L0 (1) (s 7 + q) (by clear * - hs3004768; omega) (by clear * - hs3004768; omega)
    have l3004770 := L0 (1) (s 7 + q - 1) (by clear * - hs3004768; omega) (by clear * - hs3004768; omega)
    have A3004771 := loc2t (s 4 + q)
    have w3004772 := Wc (s 4) (s 4 + q) (by ring)
    have w3004773 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3004774 : s 4 + q = (s 7 + 0 * K) := by have hR := rT_10_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004771 (by clear * - hq1 hq2; omega) (by clear * - m4 m5 m6 hs3004768; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w3004773 hR; omega); (next => clear * - j4 g4 w3004773 hR; omega); (next => clear * - j3 j6 p3 p4 p6 p7 g3 g6 w3004760 l3004763 w3004767 l3004770 w3004773 hR; omega); (next => clear * - j3 j6 p3 p4 p6 p7 g3 g6 w3004760 l3004763 w3004767 l3004770 w3004773 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3004772 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w3004760 l3004763 w3004767 l3004770 w3004772 w3004773 hR; omega); (next => clear * - j3 j7 p3 p4 g3 g7 w3004760 l3004763 w3004767 l3004770 w3004773 hR; omega); (next => clear * - j3 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w3004760 l3004763 w3004767 l3004770 w3004772 w3004773 hR; omega); (next => clear * - j3 j8 p3 p4 p8 g3 g8 w3004760 l3004763 w3004766 l3004769 w3004773 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w3004760 l3004763 w3004773 hR; omega); (next => clear * - j0 j3 p3 p4 p0 g0 g3 w3004760 l3004763 w3004773 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w3004767 l3004770 w3004772 hR; omega)
    clear A3004771
    have l3004775 := L7 (0) (s 4 + q) (by clear * - hs3004774; omega) (by clear * - m7 hs3004774; omega)
    have l3004776 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs3004774; omega) (by clear * - hs3004774; omega)
    have A3004777 := loc2t (s 1 + q)
    have w3004778 := Wc (s 1) (s 1 + q) (by ring)
    have w3004779 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004777 (by clear * - hA m4 m5 m6 hs3004768 hs3004774; omega) (by clear * - m1 m2 m3 hs3004774; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w3004767 l3004770 w3004779 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w3004778 w3004779 hR; omega); (next => clear * - j5 j8 j9 p5 p8 p9 p0 g5 g8 g9 w3004761 l3004764 w3004772 l3004775 w3004778 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w3004760 l3004763 w3004773 l3004776 w3004778 hR; omega); (next => clear * - j1 j3 p1 p3 p4 g1 g3 w3004760 l3004763 w3004773 l3004776 w3004778 hR; omega))
  ·
    have l3004780 := L3 (0) (s 0 + q) (by clear * - hs3004762; omega) (by clear * - m3 hs3004762; omega)
    have l3004781 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3004762; omega) (by clear * - hs3004762; omega)
    have A3004782 := loc2t (s 7 + q)
    have w3004783 := Wc (s 7) (s 7 + q) (by ring)
    have w3004784 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3004785 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004782 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs3004762; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w3004784 hR; omega); (next => clear * - j7 g7 w3004784 hR; omega); (next => clear * - j8 p8 g8 w3004783 hR; omega); (next => clear * - j7 j8 p8 g7 g8 w3004784 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w3004783 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w3004783 w3004784 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j8 j9 p2 p8 p9 p0 g2 g8 g9 w3004761 l3004781 w3004783 hR; omega); (next => clear * - j2 j8 j9 p2 p8 p9 p0 g2 g8 g9 w3004761 l3004781 w3004783 hR; omega); (next => clear * - j2 j7 p2 g2 g7 w3004783 w3004784 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3004761 l3004781 w3004783 hR; omega)
    clear A3004782
    have l3004786 := L0 (1) (s 7 + q) (by clear * - hs3004785; omega) (by clear * - hs3004785; omega)
    have l3004787 := L0 (1) (s 7 + q - 1) (by clear * - hs3004785; omega) (by clear * - hs3004785; omega)
    have A3004788 := loc2t (s 1 + q)
    have w3004789 := Wc (s 1) (s 1 + q) (by ring)
    have w3004790 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3004791 : s 1 + q = (s 4 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004788 (by clear * - hs3004762 hs3004785; omega) (by clear * - hq1 m1 m2 hs3004762; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 g2 g3 w3004789 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p1 p5 p6 p7 g5 g6 w3004784 l3004787 w3004790 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w3004789 w3004790 hR; omega); (next => clear * - j2 j8 j9 p1 p2 p8 p9 p0 g2 g8 g9 w3004761 l3004781 w3004783 l3004786 w3004789 w3004790 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w3004789 w3004790 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w3004783 l3004786 w3004789 hR; omega); (next => clear * - j2 j8 j9 p2 p8 p9 p0 g2 g8 g9 w3004761 l3004781 w3004789 hR; omega); (next => clear * - j2 j8 j9 p2 p8 p9 p0 g2 g8 g9 w3004761 l3004781 w3004789 hR; omega); (next => clear * - j2 j9 p2 p9 p0 g2 g9 w3004761 l3004781 w3004789 hR; omega); (next => clear * - j7 j8 p1 p8 g7 g8 w3004784 l3004787 w3004790 hR; omega); (next => clear * - j7 j8 p1 p8 g7 g8 w3004784 l3004787 w3004790 hR; omega); (next => clear * - j8 j9 p1 p8 p9 g8 g9 w3004783 l3004786 w3004790 hR; omega)
    clear A3004788
    have l3004792 := L4 (0) (s 1 + q) (by clear * - hs3004791; omega) (by clear * - m4 hs3004791; omega)
    have l3004793 := L3 (0) (s 1 + q - 1) (by clear * - hs3004762 hs3004785; omega) (by clear * - hs3004791; omega)
    have A3004794 := loc2t (s 4 + q)
    have w3004795 := Wc (s 4) (s 4 + q) (by ring)
    have w3004796 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3004797 : s 4 + q = (s 8 + 0 * K) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004794 (by clear * - hA m1 m2 m3 hs3004785 hs3004791; omega) (by clear * - m4 m5 m6 hs3004785; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j8 j9 p2 p8 p9 p0 g2 g8 g9 w3004761 l3004781 w3004789 l3004792 w3004795 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p4 p8 g7 g8 w3004760 l3004780 w3004784 l3004787 w3004796 hR; omega); (next => clear * - j7 j8 p4 p8 g7 g8 w3004760 l3004780 w3004784 l3004787 w3004796 hR; omega); (next => clear * - j8 j9 p4 p8 p9 g8 g9 w3004760 l3004780 w3004783 l3004786 w3004796 hR; omega); (next => clear * - j0 j2 j3 p2 p3 p4 p0 g0 g2 g3 w3004789 l3004792 w3004795 w3004796 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w3004784 l3004787 w3004795 hR; omega)
    clear A3004794
    have l3004798 := L8 (0) (s 4 + q) (by clear * - hs3004797; omega) (by clear * - m8 hs3004797; omega)
    have l3004799 := L7 (0) (s 4 + q - 1) (by clear * - hA m1 m2 m3 hs3004785 hs3004791; omega) (by clear * - hs3004797; omega)
    have A3004800 := loc2t (s 3 + q)
    have w3004801 := Wc (s 3) (s 3 + q) (by ring)
    have w3004802 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004800 (by clear * - hA m8 m9 hlast hs3004762 hs3004785 hs3004791 hs3004797; omega) (by clear * - m3 hs3004797; omega); clear * - j8 j9 p3 p8 p9 p0 g8 g9 w3004761 l3004781 w3004802 hR; omega)
  ·
    have l3004803 := L5 (0) (s 0 + q) (by clear * - hs3004762; omega) (by clear * - m5 hs3004762; omega)
    have l3004804 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3004762; omega) (by clear * - hs3004762; omega)
    have A3004805 := loc2u (s 0 - q)
    have w3004806 := Wc (s 0 - q) (s 0) (by ring)
    have w3004807 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004805 (by clear * - hq1 hs3004762; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j6 j7 j8 j9 k6 p6 p7 p8 p9 p0 g7 g8 g9 w3004760 l3004803 w3004807 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3004760 l3004803 w3004806 w3004807 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3004760 l3004803 w3004807 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3004760 l3004803 w3004807 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3004807 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3004806 w3004807 hR; omega); (next => clear * - j9 p9 p0 g9 w3004807 hR; omega); (next => clear * - j9 p9 p0 g9 w3004807 hR; omega); (next => clear * - j0 j6 j7 j8 j9 k6 p6 p7 p8 p9 p0 g7 g8 g9 w3004760 l3004803 w3004806 hR; omega))
  ·
    have l3004808 := L6 (0) (s 0 + q) (by clear * - hs3004762; omega) (by clear * - m6 hs3004762; omega)
    have l3004809 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3004762; omega) (by clear * - hs3004762; omega)
    have A3004810 := loc2t (s 5 + q)
    have w3004811 := Wc (s 5) (s 5 + q) (by ring)
    have w3004812 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3004813 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004810 (by clear * - m0 m1 m2 m3 m4 hs3004762; omega) (by clear * - hq1 m5 hs3004762; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p6 g5 g6 w3004812 hR; omega); (next => clear * - j5 j6 p6 g5 g6 w3004812 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3004761 l3004809 w3004811 hR; omega); (next => clear * - j5 j8 p8 g5 g8 w3004811 w3004812 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3004761 l3004809 w3004812 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3004761 l3004809 w3004812 hR; omega); (next => clear * - hR; omega)
    clear A3004810
    have l3004814 := L9 (0) (s 5 + q) (by clear * - hs3004813; omega) (by clear * - hs3004813; omega)
    have l3004815 := L9 (0) (s 5 + q - 1) (by clear * - hs3004813; omega) (by clear * - hs3004813; omega)
    have A3004816 := loc2t (s 6 + q)
    have w3004817 := Wc (s 6) (s 6 + q) (by ring)
    have w3004818 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3004816 (by clear * - m5 hs3004813; omega) (by clear * - hq1 hs3004762; omega); clear * - j5 j6 p6 g5 g6 w3004812 l3004815 w3004817 hR; omega)
theorem sub2283 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2284 := loc2t (s 1 + q)
  have w2285 := Wc (s 1) (s 1 + q) (by ring)
  have w2286 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs2287 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by have hR := rT_4_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2284 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2286 hR; omega); (next => clear * - j1 g1 w2286 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 p3 g1 g3 w2285 w2286 hR; omega); (next => clear * - j2 j3 p2 p3 g2 g3 w2285 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2285 w2286 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g8 g9 w2286 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2285 w2286 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w2286 hR; omega); (next => clear * - j1 j8 p8 g1 g8 w2285 w2286 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2286 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2286 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w2285 hR; omega); (next => clear * - j1 p1 g1 w2285 hR; omega)
  clear A2284
  rcases hs2287 with hs2287 | hs2287 | hs2287 | hs2287 | hs2287 | hs2287
  ·
    have l2288 := L2 (0) (s 1 + q) (by clear * - hs2287; omega) (by clear * - hs2287; omega)
    have l2289 := L2 (0) (s 1 + q - 1) (by clear * - hs2287; omega) (by clear * - hs2287; omega)
    have A2290 := loc2t (s 6 + q)
    have w2291 := Wc (s 6) (s 6 + q) (by ring)
    have w2292 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2293 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) := by have hR := rT_14_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2290 (by clear * - hq1 hq2; omega) (by clear * - m0 m6 m7 m8 m9 hlast hs2287; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w2292 hR; omega); (next => clear * - j6 g6 w2292 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w2291 w2292 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2291 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w2291 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w2291 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w2291 w2292 hR; omega); (next => clear * - j0 j7 j8 j9 p7 p8 p9 p0 g0 g7 g8 g9 w2291 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g8 g9 w2285 w2286 l2288 l2289 w2291 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g8 g9 w2285 w2286 l2288 l2289 w2291 hR; omega); (next => clear * - j1 j6 g1 g6 w2286 l2289 w2291 w2292 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g8 g9 w2286 l2289 w2291 hR; omega)
    clear A2290
    have l2294 := L7 (0) (s 6 + q) (by clear * - hs2293; omega) (by clear * - hs2293; omega)
    have l2295 := L7 (0) (s 6 + q - 1) (by clear * - hs2293; omega) (by clear * - hs2293; omega)
    have A2296 := loc2t (s 3 + q)
    have w2297 := Wc (s 3) (s 3 + q) (by ring)
    have w2298 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2296 (by clear * - hA m0 m3 m4 m5 m8 m9 hlast hs2287 hs2293; omega) (by clear * - m3 m4 m5 hs2293; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j8 j9 k5 p1 p3 p4 p5 p6 p8 p9 p0 g3 g4 g6 g8 g9 w2286 l2289 w2292 l2295 w2297 hR; omega); (next => clear * - j0 j3 j8 j9 p1 p3 p8 p9 p0 g0 g3 g8 g9 w2286 l2289 w2297 hR; omega); (next => clear * - j0 j8 j9 p1 p3 p8 p9 p0 g0 g8 g9 w2286 l2289 w2298 hR; omega))
  ·
    have l2299 := L4 (0) (s 1 + q) (by clear * - hs2287; omega) (by clear * - m4 hs2287; omega)
    have l2300 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2287; omega) (by clear * - hs2287; omega)
    have A2301 := loc2u (s 4 - q)
    have w2302 := Wc (s 4 - q) (s 4) (by ring)
    have w2303 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2304 : s 4 - q = (s 1 + 0 * K) := by clear * - hs2287; omega
    clear A2301
    have l2305 := L1 (0) (s 4 - q) (by clear * - hs2287; omega) (by clear * - m1 hs2287; omega)
    have l2306 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2287; omega) (by clear * - hs2287; omega)
    have A2307 := loc2t (s 6 + q)
    have w2308 := Wc (s 6) (s 6 + q) (by ring)
    have w2309 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2310 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by have hR := rT_14_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2307 (by clear * - hq1 hq2; omega) (by clear * - m0 m6 m7 m8 m9 hlast hs2287; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w2309 hR; omega); (next => clear * - j6 g6 w2309 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w2308 w2309 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2308 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w2308 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w2308 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w2308 w2309 hR; omega); (next => clear * - j0 j7 j8 j9 p7 p8 p9 p0 g0 g7 g8 g9 w2308 hR; omega); (next => clear * - j0 j5 j7 j8 j9 k5 p5 p6 p7 p8 p9 p0 g7 g8 g9 w2285 l2299 w2308 w2309 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j6 p2 g2 g6 w2308 w2309 hR; omega); (next => clear * - j0 j3 j7 j8 j9 k3 p1 p3 p7 p8 p9 p0 g7 g8 g9 w2286 l2300 w2308 hR; omega); (next => clear * - j3 j6 p3 g3 g6 w2308 w2309 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 j9 k5 p1 p4 p5 p6 p7 p8 p9 p0 g4 g6 g7 g8 g9 w2286 l2300 w2308 hR; omega)
    clear A2307
    rcases hs2310 with hs2310 | hs2310
    ·
      have l2311 := L7 (0) (s 6 + q) (by clear * - hs2310; omega) (by clear * - hs2310; omega)
      have l2312 := L7 (0) (s 6 + q - 1) (by clear * - hs2310; omega) (by clear * - hs2310; omega)
      have A2313 := loc2t (s 0 + q)
      have w2314 := Wc (s 0) (s 0 + q) (by ring)
      have w2315 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2316 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_4_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2313 (by clear * - hA m1 m2 m3 m4 m5 m8 m9 hlast hs2287 hs2310; omega) (by clear * - m0 hs2287; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w2314 hR; omega); (next => clear * - j5 j8 j9 p5 p6 p8 p9 p0 g5 g8 g9 w2285 l2299 w2309 l2312 w2315 hR; omega); (next => clear * - j0 j2 j5 j8 j9 k2 p2 p5 p6 p8 p9 p0 g5 g8 g9 w2285 l2299 w2309 l2312 w2314 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j5 j8 j9 k2 k3 p1 p2 p3 p5 p6 p8 p9 p0 g5 g8 g9 w2285 w2286 l2299 l2300 w2309 l2312 w2315 hR; omega)
      clear A2313
      have l2317 := L3 (0) (s 0 + q) (by clear * - hs2316; omega) (by clear * - m0 hs2287; omega)
      have l2318 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2316; omega) (by clear * - hs2316; omega)
      have A2319 := loc2t (s 2 + q)
      have w2320 := Wc (s 2) (s 2 + q) (by ring)
      have w2321 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2319 (by clear * - m1 hs2287; omega) (by clear * - m2 m3 m4 m5 hs2310; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j5 j8 j9 k3 p1 p3 p5 p6 p8 p9 p0 g5 g8 g9 w2286 l2300 w2309 l2312 w2320 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p1 p3 p6 p8 p9 p0 g8 g9 w2286 l2300 w2309 l2312 w2320 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p1 p3 p6 p8 p9 p0 g8 g9 w2286 l2300 w2309 l2312 w2320 hR; omega); (next => clear * - j2 j6 p6 g2 g6 w2320 w2321 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p1 p3 p8 p9 p0 g8 g9 w2286 l2300 w2308 l2311 w2320 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p1 p3 p8 p9 p0 g8 g9 w2286 l2300 w2320 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p1 p3 p8 p9 p0 g8 g9 w2286 l2300 w2320 hR; omega))
    ·
      have l2322 := L1 (1) (s 6 + q) (by clear * - hs2310; omega) (by clear * - hs2310; omega)
      have l2323 := L1 (1) (s 6 + q - 1) (by clear * - hs2310; omega) (by clear * - hs2310; omega)
      have A2324 := loc2t (s 0 + q)
      have w2325 := Wc (s 0) (s 0 + q) (by ring)
      have w2326 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2327 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_4_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2324 (by clear * - m6 m7 m8 m9 hlast hs2310; omega) (by clear * - m0 hs2287; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w2325 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w2308 l2322 w2326 hR; omega); (next => clear * - j0 j2 j7 j8 j9 k2 p2 p7 p8 p9 p0 g7 g8 g9 w2308 l2322 w2325 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j7 j8 j9 k2 k3 p1 p2 p3 p7 p8 p9 p0 g7 g8 g9 w2286 l2300 w2308 l2322 w2326 hR; omega)
      clear A2324
      have l2328 := L3 (0) (s 0 + q) (by clear * - hs2327; omega) (by clear * - m0 hs2287; omega)
      have l2329 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2327; omega) (by clear * - hs2327; omega)
      have A2330 := loc2t (s 2 + q)
      have w2331 := Wc (s 2) (s 2 + q) (by ring)
      have w2332 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2333 : s 2 + q = (s 8 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2330 (by clear * - hs2287 hs2310; omega) (by clear * - hq1 m2 hs2327; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j5 p2 p5 p6 g2 g5 w2309 l2323 w2331 hR; omega); (next => clear * - j0 j3 j7 j8 j9 k3 p1 p3 p6 p7 p8 p9 p0 g7 g8 g9 w2286 l2300 w2308 w2309 l2322 l2323 w2331 hR; omega); (next => clear * - j0 j3 j7 j8 j9 k3 p1 p3 p6 p7 p8 p9 p0 g7 g8 g9 w2286 l2300 w2308 w2309 l2322 l2323 w2331 hR; omega); (next => clear * - j2 j6 p2 g2 g6 w2309 l2323 w2331 hR; omega); (next => clear * - j2 j6 p2 g2 g6 w2309 l2323 w2331 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p1 p3 p8 p9 p0 g8 g9 w2286 l2300 w2331 hR; omega); (next => clear * - j0 j3 j8 j9 k3 p1 p3 p8 p9 p0 g8 g9 w2286 l2300 w2331 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p2 p7 p8 g7 g8 w2308 l2322 w2332 hR; omega); (next => clear * - j7 j8 p2 p7 p8 g7 g8 w2308 l2322 w2332 hR; omega); (next => clear * - j7 j8 j9 p2 p7 p8 p9 g7 g8 g9 w2308 l2322 w2332 hR; omega)
      clear A2330
      have l2334 := L8 (0) (s 2 + q) (by clear * - hs2333; omega) (by clear * - m8 hs2333; omega)
      have l2335 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs2333; omega) (by clear * - hs2333; omega)
      have A2336 := loc2t (s 3 + q)
      have w2337 := Wc (s 3) (s 3 + q) (by ring)
      have w2338 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2336 (by clear * - m2 hs2333; omega) (by clear * - hq1 hs2327; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2286 l2300 w2337 hR; omega); (next => clear * - j0 j2 j3 j7 j8 j9 k2 k3 p1 p2 p3 p7 p8 p9 p0 g7 g8 g9 w2286 l2300 w2308 l2322 w2337 hR; omega); (next => clear * - j0 j2 j3 j7 j8 j9 k2 k3 p1 p2 p3 p7 p8 p9 p0 g7 g8 g9 w2286 l2300 w2308 l2322 w2337 hR; omega))
  ·
    have l2339 := L4 (0) (s 1 + q) (by clear * - hs2287; omega) (by clear * - hs2287; omega)
    have l2340 := L4 (0) (s 1 + q - 1) (by clear * - hs2287; omega) (by clear * - hs2287; omega)
    have A2341 := loc2t (s 6 + q)
    have w2342 := Wc (s 6) (s 6 + q) (by ring)
    have w2343 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_14_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2341 (by clear * - hq1 hq2; omega) (by clear * - m0 m6 m7 m8 m9 hlast hs2287; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w2343 hR; omega); (next => clear * - j6 g6 w2343 hR; omega); (next => clear * - j0 j5 j8 j9 p1 p5 p6 p8 p9 p0 g0 g5 g8 g9 w2286 l2340 w2343 hR; omega); (next => clear * - j6 j8 p8 g6 g8 w2342 w2343 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2342 hR; omega); (next => clear * - j0 j5 j9 p1 p5 p6 p9 p0 g0 g5 g9 w2286 l2340 w2343 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w2286 l2340 w2343 hR; omega); (next => clear * - j0 j5 p1 p5 p6 p0 g0 g5 w2286 l2340 w2343 hR; omega); (next => clear * - j0 j7 j8 j9 p7 p8 p9 p0 g0 g7 g8 g9 w2342 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g8 g9 w2285 w2286 l2339 l2340 w2342 hR; omega); (next => clear * - j1 j5 p5 p6 g1 g5 w2286 l2340 w2343 hR; omega); (next => clear * - j1 j5 p5 p6 g1 g5 w2286 l2340 w2343 hR; omega); (next => clear * - j0 j2 j7 j8 j9 p1 p2 p7 p8 p9 p0 g0 g2 g7 g8 g9 w2285 w2286 l2339 l2340 w2342 hR; omega); (next => clear * - j3 j6 p3 g3 g6 w2342 w2343 hR; omega); (next => clear * - j0 j2 j3 j5 j6 j7 j8 j9 k5 p1 p2 p3 p5 p6 p7 p8 p9 p0 g2 g3 g6 g7 g8 g9 w2285 w2286 l2339 l2340 w2342 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g8 g9 w2286 l2340 w2342 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g8 g9 w2286 l2340 w2342 hR; omega))
  ·
    have l2344 := L5 (0) (s 1 + q) (by clear * - hs2287; omega) (by clear * - hs2287; omega)
    have l2345 := L5 (0) (s 1 + q - 1) (by clear * - hs2287; omega) (by clear * - hs2287; omega)
    have A2346 := loc2t (s 4 + q)
    have w2347 := Wc (s 4) (s 4 + q) (by ring)
    have w2348 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_12_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2346 (by clear * - m1 m2 m3 hs2287; omega) (by clear * - hq1 m4 hs2287; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2285 l2344 w2348 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2285 l2344 w2348 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w2285 l2344 w2347 w2348 hR; omega); (next => clear * - j2 j3 j6 p2 p3 p4 p6 g2 g3 g6 w2285 l2344 w2348 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w2285 l2344 w2347 w2348 hR; omega); (next => clear * - j4 j8 p8 g4 g8 w2347 w2348 hR; omega); (next => clear * - j2 j3 j5 p2 p3 p4 p5 g2 g3 g5 w2285 l2344 w2347 w2348 hR; omega); (next => clear * - j0 j2 j3 j9 p1 p2 p3 p4 p9 p0 g0 g2 g3 g9 w2285 w2286 l2344 l2345 w2348 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2285 w2286 l2344 l2345 w2348 hR; omega); (next => clear * - j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2285 w2286 l2344 l2345 w2348 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w2285 l2344 w2347 hR; omega))
  ·
    have l2349 := L6 (0) (s 1 + q) (by clear * - hs2287; omega) (by clear * - m6 hs2287; omega)
    have l2350 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2287; omega) (by clear * - hs2287; omega)
    have A2351 := loc2t (s 6 + q)
    have w2352 := Wc (s 6) (s 6 + q) (by ring)
    have w2353 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2351 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2287; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w2353 hR; omega); (next => clear * - j6 g6 w2353 hR; omega); (next => clear * - j0 j8 j9 p1 p6 p8 p9 p0 g0 g8 g9 w2286 l2350 w2353 hR; omega); (next => clear * - j6 j8 p8 g6 g8 w2352 w2353 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2352 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w2352 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w2352 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w2352 w2353 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j7 j8 j9 k2 k3 k5 p1 p2 p3 p4 p5 p7 p8 p9 p0 g4 g7 g8 g9 w2285 w2286 l2349 l2350 w2352 hR; omega))
  ·
    have l2354 := L9 (0) (s 1 + q) (by clear * - hs2287; omega) (by clear * - hs2287; omega)
    have l2355 := L9 (0) (s 1 + q - 1) (by clear * - hs2287; omega) (by clear * - hs2287; omega)
    have A2356 := loc2t (s 4 + q)
    have w2357 := Wc (s 4) (s 4 + q) (by ring)
    have w2358 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2359 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2356 (by clear * - m1 m2 m3 hs2287; omega) (by clear * - hq1 m4 m5 m6 m7 m8 hs2287; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2285 l2354 w2358 hR; omega); (next => clear * - j2 j3 p2 p3 p4 g2 g3 w2285 l2354 w2358 hR; omega); (next => clear * - hR; omega)
    clear A2356
    have l2360 := L0 (1) (s 4 + q) (by clear * - hs2359; omega) (by clear * - hs2359; omega)
    have l2361 := L0 (1) (s 4 + q - 1) (by clear * - hs2359; omega) (by clear * - hs2359; omega)
    have A2362 := loc2t (s 5 + q)
    have w2363 := Wc (s 5) (s 5 + q) (by ring)
    have w2364 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2365 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m4 m5 m6 m7 m8 hs2287 hs2359; omega
    clear A2362
    have l2366 := L0 (1) (s 5 + q) (by clear * - hs2365; omega) (by clear * - hs2365; omega)
    have l2367 := L0 (1) (s 5 + q - 1) (by clear * - hs2365; omega) (by clear * - hs2365; omega)
    have A2368 := loc2t (s 6 + q)
    have w2369 := Wc (s 6) (s 6 + q) (by ring)
    have w2370 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2368 (by clear * - m4 m5 hs2359; omega) (by clear * - hq1 m6 m7 m8 hs2287; omega); clear * - j1 j7 j8 j9 p1 p7 p8 p9 g1 g7 g8 g9 w2285 l2354 w2369 hR; omega)

end J10CycleWords
