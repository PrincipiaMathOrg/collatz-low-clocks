import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 7

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
--+++--+-, --+++--++, --+++-+--, --+++-+-+, --+++-++-, --+++-+++, --++++---, --++++--+, --++++-+-, --++++-++, --+++++--, --+++++-+, --++++++-, --+++++++, -+-------, -+------+, -+-----+-, -+-----++, -+----+--, -+----+-+ of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub4580 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4581 := loc2t (s 2 + q)
  have w4582 := Wc (s 2) (s 2 + q) (by ring)
  have w4583 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4584 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j8 p1 p2 p3 p4 p6 p8 p0 g0 g1 g2 g3 g4 g6 g8 w4582 w4583 A4581; rcases A4581 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4581
  rcases hs4584 with hs4584 | hs4584 | hs4584 | hs4584
  ·
    have l4585 := L5 (0) (s 2 + q) (by clear * - hs4584; omega) (by clear * - hs4584; omega)
    have l4586 := L5 (0) (s 2 + q - 1) (by clear * - hs4584; omega) (by clear * - hs4584; omega)
    have A4587 := loc2t (s 0 + q)
    have w4588 := Wc (s 0) (s 0 + q) (by ring)
    have w4589 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4590 : s 0 + q = (s 5 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j2 j3 j4 j5 k5 p2 p3 p4 p5 g2 g3 g4 w4583 hs4584 l4586 w4588 w4589 A4587; rcases A4587 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4587
    have l4591 := L5 (0) (s 0 + q) (by clear * - hs4590; omega) (by clear * - m0 m1 hs4584; omega)
    have l4592 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4590; omega) (by clear * - hs4590; omega)
    have A4593 := loc2t (s 1 + q)
    have w4594 := Wc (s 1) (s 1 + q) (by ring)
    have w4595 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4596 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs4584 hs4590; omega
    clear A4593
    have l4597 := L5 (0) (s 1 + q) (by clear * - hs4596; omega) (by clear * - hs4596; omega)
    have l4598 := L5 (0) (s 1 + q - 1) (by clear * - hs4596; omega) (by clear * - hs4596; omega)
    have A4599 := loc2t (s 3 + q)
    have w4600 := Wc (s 3) (s 3 + q) (by ring)
    have w4601 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j2 j3 j4 j5 j6 j8 k5 p2 p3 p4 p5 p6 p8 p0 g2 g3 g4 g6 g8 w4583 hs4584 l4586 w4588 l4591 w4600 w4601 A4599; rcases A4599 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4602 := L6 (0) (s 2 + q) (by clear * - hs4584; omega) (by clear * - hs4584; omega)
    have l4603 := L6 (0) (s 2 + q - 1) (by clear * - hs4584; omega) (by clear * - hs4584; omega)
    have A4604 := loc2t (s 7 + q)
    have w4605 := Wc (s 7) (s 7 + q) (by ring)
    have w4606 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs4607 : s 7 + q = (s 3 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j8 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g3 g4 g8 w4582 w4583 hs4584 l4602 l4603 w4605 w4606 A4604; rcases A4604 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4604
    have l4608 := L3 (1) (s 7 + q) (by clear * - hs4607; omega) (by clear * - m3 hs4607; omega)
    have l4609 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs4607; omega) (by clear * - hs4607; omega)
    have A4610 := loc2t (s 0 + q)
    have w4611 := Wc (s 0) (s 0 + q) (by ring)
    have w4612 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4613 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m7 m8 hlast j0 j1 j4 j5 j6 j8 k5 k6 p1 p2 p4 p5 p6 p8 p0 g1 g4 g8 w4583 l4603 w4605 hs4607 l4608 w4611 w4612 A4610; rcases A4610 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4610
    have l4614 := L6 (0) (s 0 + q) (by clear * - hs4613; omega) (by clear * - hq1 m0 m1 m2 hs4607; omega)
    have l4615 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4613; omega) (by clear * - hs4613; omega)
    have A4616 := loc2t (s 1 + q)
    have w4617 := Wc (s 1) (s 1 + q) (by ring)
    have w4618 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4619 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 hs4584 hs4613; omega
    clear A4616
    have l4620 := L6 (0) (s 1 + q) (by clear * - hs4619; omega) (by clear * - hs4619; omega)
    have l4621 := L6 (0) (s 1 + q - 1) (by clear * - hs4619; omega) (by clear * - hs4619; omega)
    have A4622 := loc2t (s 3 + q)
    have w4623 := Wc (s 3) (s 3 + q) (by ring)
    have w4624 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m7 j0 j1 j4 j5 j6 j8 k5 k6 p1 p2 p4 p5 p6 p8 p0 g1 g4 g8 w4583 l4603 w4605 hs4607 l4608 hs4613 hs4619 w4623 A4622; rcases A4622 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4625 := L7 (0) (s 2 + q) (by clear * - hs4584; omega) (by clear * - m7 hs4584; omega)
    have l4626 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs4584; omega) (by clear * - hs4584; omega)
    have A4627 := loc2t (s 0 + q)
    have w4628 := Wc (s 0) (s 0 + q) (by ring)
    have w4629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4630 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA j0 j1 j3 j4 j5 j6 j8 k5 k6 p1 p2 p3 p4 p5 p6 p8 p0 g1 g3 g4 g8 w4582 w4583 l4625 l4626 w4628 w4629 A4627; rcases A4627 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4627
    have l4631 := L6 (0) (s 0 + q) (by clear * - hs4630; omega) (by clear * - m0 m1 hs4584; omega)
    have l4632 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4630; omega) (by clear * - hs4630; omega)
    have A4633 := loc2t (s 1 + q)
    have w4634 := Wc (s 1) (s 1 + q) (by ring)
    have w4635 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4636 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 hs4584 hs4630; omega
    clear A4633
    have l4637 := L6 (0) (s 1 + q) (by clear * - hs4636; omega) (by clear * - hs4636; omega)
    have l4638 := L6 (0) (s 1 + q - 1) (by clear * - hs4636; omega) (by clear * - hs4636; omega)
    have A4639 := loc2t (s 3 + q)
    have w4640 := Wc (s 3) (s 3 + q) (by ring)
    have w4641 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4642 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 j0 j1 j3 j4 j5 j6 j8 k5 k6 p1 p2 p3 p4 p5 p6 p8 p0 g1 g3 g4 g8 w4582 w4583 l4625 l4626 hs4630 hs4636 w4640 w4641 A4639; rcases A4639 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4639
    have l4643 := L7 (0) (s 3 + q) (by clear * - hs4642; omega) (by clear * - hs4642; omega)
    have l4644 := L7 (0) (s 3 + q - 1) (by clear * - hs4642; omega) (by clear * - hs4642; omega)
    have A4645 := loc2t (s 4 + q)
    have w4646 := Wc (s 4) (s 4 + q) (by ring)
    have w4647 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 j3 j4 j8 p3 p4 p8 g3 g4 g8 w4582 l4625 hs4630 hs4636 hs4642 w4646 A4645; rcases A4645 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4648 := L0 (1) (s 2 + q) (by clear * - hs4584; omega) (by clear * - hs4584; omega)
    have l4649 := L0 (1) (s 2 + q - 1) (by clear * - hs4584; omega) (by clear * - hs4584; omega)
    have A4650 := loc2t (s 3 + q)
    have w4651 := Wc (s 3) (s 3 + q) (by ring)
    have w4652 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 w4583 hs4584 l4649 w4651 A4650; rcases A4650 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4653 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4654 := loc2t (s 0 + q)
  have w4655 := Wc (s 0) (s 0 + q) (by ring)
  have w4656 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4657 : s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g7 g8 w4655 w4656 A4654; rcases A4654 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4654
  rcases hs4657 with hs4657 | hs4657
  ·
    have l4658 := L5 (0) (s 0 + q) (by clear * - hs4657; omega) (by clear * - m5 hs4657; omega)
    have l4659 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4657; omega) (by clear * - hs4657; omega)
    have A4660 := loc2u (s 0 - q)
    have w4661 := Wc (s 0 - q) (s 0) (by ring)
    have w4662 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 hA m5 m6 m7 j0 j1 j2 j3 j4 j7 k1 p1 p2 p3 p4 p7 p0 g2 g3 g4 g7 w4655 w4656 hs4657 l4658 l4659 w4661 w4662 A4660; rcases A4660 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4663 := L6 (0) (s 0 + q) (by clear * - hs4657; omega) (by clear * - m6 hs4657; omega)
    have l4664 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4657; omega) (by clear * - hs4657; omega)
    have A4665 := loc2t (s 1 + q)
    have w4666 := Wc (s 1) (s 1 + q) (by ring)
    have w4667 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4668 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j7 j8 p1 p7 p8 g1 g7 g8 w4655 hs4657 l4663 w4666 A4665; rcases A4665 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4665
    have l4669 := L6 (0) (s 1 + q) (by clear * - hs4668; omega) (by clear * - hs4668; omega)
    have l4670 := L6 (0) (s 1 + q - 1) (by clear * - hs4668; omega) (by clear * - hs4668; omega)
    have A4671 := loc2t (s 5 + q)
    have w4672 := Wc (s 5) (s 5 + q) (by ring)
    have w4673 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4674 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 j5 j7 j8 p7 p8 p0 g5 g7 g8 w4656 hs4657 l4664 hs4668 w4673 A4671; rcases A4671 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4671
    have l4675 := L8 (0) (s 5 + q) (by clear * - hs4674; omega) (by clear * - hs4674; omega)
    have l4676 := L8 (0) (s 5 + q - 1) (by clear * - hs4674; omega) (by clear * - hs4674; omega)
    have A4677 := loc2t (s 6 + q)
    have w4678 := Wc (s 6) (s 6 + q) (by ring)
    have w4679 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m7 j2 j3 j4 p2 p3 p4 p5 g2 g3 g4 hs4657 w4666 hs4668 l4669 w4673 hs4674 l4676 w4678 A4677; rcases A4677 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4680 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4681 := loc2t (s 2 + q)
  have w4682 := Wc (s 2) (s 2 + q) (by ring)
  have w4683 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4684 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 k5 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g3 g4 g7 g8 w4682 w4683 A4681; rcases A4681 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4681
  rcases hs4684 with hs4684 | hs4684
  ·
    have l4685 := L5 (0) (s 2 + q) (by clear * - hs4684; omega) (by clear * - hs4684; omega)
    have l4686 := L5 (0) (s 2 + q - 1) (by clear * - hs4684; omega) (by clear * - hs4684; omega)
    have A4687 := loc2t (s 0 + q)
    have w4688 := Wc (s 0) (s 0 + q) (by ring)
    have w4689 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4690 : s 0 + q = (s 5 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j2 j3 j4 j5 k5 p2 p3 p4 p5 g2 g3 g4 w4683 hs4684 l4686 w4688 w4689 A4687; rcases A4687 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4687
    have l4691 := L5 (0) (s 0 + q) (by clear * - hs4690; omega) (by clear * - m0 m1 hs4684; omega)
    have l4692 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4690; omega) (by clear * - hs4690; omega)
    have A4693 := loc2t (s 1 + q)
    have w4694 := Wc (s 1) (s 1 + q) (by ring)
    have w4695 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4696 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs4684 hs4690; omega
    clear A4693
    have l4697 := L5 (0) (s 1 + q) (by clear * - hs4696; omega) (by clear * - hs4696; omega)
    have l4698 := L5 (0) (s 1 + q - 1) (by clear * - hs4696; omega) (by clear * - hs4696; omega)
    have A4699 := loc2t (s 3 + q)
    have w4700 := Wc (s 3) (s 3 + q) (by ring)
    have w4701 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j2 j3 j4 j5 j7 j8 k5 p2 p3 p4 p5 p7 p8 p0 g2 g3 g4 g7 g8 w4683 hs4684 l4686 w4688 l4691 w4700 w4701 A4699; rcases A4699 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4702 := L0 (1) (s 2 + q) (by clear * - hs4684; omega) (by clear * - hs4684; omega)
    have l4703 := L0 (1) (s 2 + q - 1) (by clear * - hs4684; omega) (by clear * - hs4684; omega)
    have A4704 := loc2t (s 3 + q)
    have w4705 := Wc (s 3) (s 3 + q) (by ring)
    have w4706 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 w4683 hs4684 l4703 w4705 A4704; rcases A4704 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4707 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4708 := loc2t (s 0 + q)
  have w4709 := Wc (s 0) (s 0 + q) (by ring)
  have w4710 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4711 : s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g6 g8 w4709 w4710 A4708; rcases A4708 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4708
  rcases hs4711 with hs4711 | hs4711
  ·
    have l4712 := L5 (0) (s 0 + q) (by clear * - hs4711; omega) (by clear * - m5 hs4711; omega)
    have l4713 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4711; omega) (by clear * - hs4711; omega)
    have A4714 := loc2u (s 0 - q)
    have w4715 := Wc (s 0 - q) (s 0) (by ring)
    have w4716 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs4717 : s 0 - q = (s 7 - 1 * K) := by clear * - hq1 hA m5 m6 m7 j0 j1 j2 j3 j4 k1 p1 p2 p3 p4 p0 g2 g3 g4 w4709 w4710 hs4711 l4712 l4713 w4715 w4716 A4714; rcases A4714 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4714
    have l4718 := L7 (-1) (s 0 - q) (by clear * - hs4717; omega) (by clear * - m7 hs4717; omega)
    have l4719 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs4717; omega) (by clear * - hs4717; omega)
    have A4720 := loc2t (s 5 + q)
    have w4721 := Wc (s 5) (s 5 + q) (by ring)
    have w4722 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4723 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 k1 p1 p2 p3 p4 p0 g2 g3 g4 w4709 w4710 hs4711 l4712 l4713 hs4717 w4721 A4720; rcases A4720 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4720
    have l4724 := L7 (0) (s 5 + q) (by clear * - hs4723; omega) (by clear * - hs4723; omega)
    have l4725 := L7 (0) (s 5 + q - 1) (by clear * - hs4723; omega) (by clear * - hs4723; omega)
    have A4726 := loc2t (s 1 + q)
    have w4727 := Wc (s 1) (s 1 + q) (by ring)
    have w4728 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m8 hlast j2 j3 j4 j6 p1 p2 p3 p4 p5 p6 g2 g3 g4 g6 hs4711 w4715 l4718 w4722 hs4723 l4725 w4727 w4728 A4726; rcases A4726 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4729 := L7 (0) (s 0 + q) (by clear * - hs4711; omega) (by clear * - m7 hs4711; omega)
    have l4730 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs4711; omega) (by clear * - hs4711; omega)
    have A4731 := loc2t (s 1 + q)
    have w4732 := Wc (s 1) (s 1 + q) (by ring)
    have w4733 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4734 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j7 j8 k7 p1 p7 p8 g1 g8 w4710 hs4711 l4730 w4732 A4731; rcases A4731 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4731
    have l4735 := L7 (0) (s 1 + q) (by clear * - hs4734; omega) (by clear * - hs4734; omega)
    have l4736 := L7 (0) (s 1 + q - 1) (by clear * - hs4734; omega) (by clear * - hs4734; omega)
    have A4737 := loc2t (s 4 + q)
    have w4738 := Wc (s 4) (s 4 + q) (by ring)
    have w4739 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4740 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j2 j3 p2 p3 p4 g2 g3 hs4711 w4732 hs4734 l4735 w4739 A4737; rcases A4737 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4737
    have l4741 := L8 (0) (s 4 + q) (by clear * - hs4740; omega) (by clear * - hs4740; omega)
    have l4742 := L8 (0) (s 4 + q - 1) (by clear * - hs4740; omega) (by clear * - hs4740; omega)
    have A4743 := loc2t (s 2 + q)
    have w4744 := Wc (s 2) (s 2 + q) (by ring)
    have w4745 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4746 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j3 j4 p3 p4 g3 g4 hs4711 hs4734 w4738 l4741 w4744 A4743; rcases A4743 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4743
    have l4747 := L7 (0) (s 2 + q) (by clear * - hs4746; omega) (by clear * - hs4746; omega)
    have l4748 := L7 (0) (s 2 + q - 1) (by clear * - hs4746; omega) (by clear * - hs4746; omega)
    have A4749 := loc2t (s 3 + q)
    have w4750 := Wc (s 3) (s 3 + q) (by ring)
    have w4751 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4752 : s 3 + q = (s 8 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j2 j3 j4 p2 p3 p4 g2 g3 g4 hs4711 w4732 hs4734 l4735 w4738 l4741 w4750 w4751 A4749; rcases A4749 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4749
    have l4753 := L8 (0) (s 3 + q) (by clear * - hs4752; omega) (by clear * - m3 hs4740; omega)
    have l4754 := L7 (0) (s 3 + q - 1) (by clear * - m1 m2 hs4734; omega) (by clear * - hs4752; omega)
    have A4755 := loc2t (s 5 + q)
    have w4756 := Wc (s 5) (s 5 + q) (by ring)
    have w4757 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j1 j6 j7 k7 p1 p6 p7 p0 g1 g6 hs4711 w4732 hs4734 l4735 hs4740 w4756 A4755; rcases A4755 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4758 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4759 := loc2t (s 0 + q)
  have w4760 := Wc (s 0) (s 0 + q) (by ring)
  have w4761 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4762 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g6 g7 w4760 w4761 A4759; rcases A4759 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4759
  have l4763 := L5 (0) (s 0 + q) (by clear * - hs4762; omega) (by clear * - m5 hs4762; omega)
  have l4764 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4762; omega) (by clear * - hs4762; omega)
  have A4765 := loc2t (s 1 + q)
  have w4766 := Wc (s 1) (s 1 + q) (by ring)
  have w4767 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4768 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j2 j3 j4 j6 j7 p1 p2 p3 p4 p6 p7 p0 g1 g2 g3 g4 g6 g7 w4760 w4761 hs4762 l4763 l4764 w4766 A4765; rcases A4765 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4765
  have l4769 := L5 (0) (s 1 + q) (by clear * - hs4768; omega) (by clear * - hs4768; omega)
  have l4770 := L5 (0) (s 1 + q - 1) (by clear * - hs4768; omega) (by clear * - hs4768; omega)
  have A4771 := loc2t (s 4 + q)
  have w4772 := Wc (s 4) (s 4 + q) (by ring)
  have w4773 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs4774 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m6 m7 j0 j1 j2 j3 j4 j5 j8 k5 p1 p2 p3 p4 p5 p8 p0 g1 g2 g3 g4 g8 hs4762 w4766 hs4768 l4769 w4772 w4773 A4771; rcases A4771 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4771
  have l4775 := L6 (0) (s 4 + q) (by clear * - hs4774; omega) (by clear * - hs4774; omega)
  have l4776 := L6 (0) (s 4 + q - 1) (by clear * - hs4774; omega) (by clear * - hs4774; omega)
  have A4777 := loc2t (s 2 + q)
  have w4778 := Wc (s 2) (s 2 + q) (by ring)
  have w4779 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4780 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m7 m8 hlast j3 j4 p3 p4 g3 g4 hs4768 w4772 hs4774 l4775 w4778 A4777; rcases A4777 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4777
  have l4781 := L5 (0) (s 2 + q) (by clear * - hs4780; omega) (by clear * - hs4780; omega)
  have l4782 := L5 (0) (s 2 + q - 1) (by clear * - hs4780; omega) (by clear * - hs4780; omega)
  have A4783 := loc2t (s 3 + q)
  have w4784 := Wc (s 3) (s 3 + q) (by ring)
  have w4785 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs4786 : s 3 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m7 m8 hlast j2 j3 j4 p2 p3 p4 g2 g3 g4 w4766 hs4768 l4769 w4772 hs4774 l4775 w4784 w4785 A4783; rcases A4783 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4783
  have l4787 := L6 (0) (s 3 + q) (by clear * - hs4786; omega) (by clear * - m3 hs4774; omega)
  have l4788 := L5 (0) (s 3 + q - 1) (by clear * - m1 m2 hs4768; omega) (by clear * - hs4786; omega)
  have A4789 := loc2t (s 5 + q)
  have w4790 := Wc (s 5) (s 5 + q) (by ring)
  have w4791 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m3 m4 j0 j2 j3 j4 j5 j8 k5 p2 p3 p4 p5 p8 p0 g2 g3 g4 g8 w4760 hs4762 l4763 w4766 l4769 w4772 hs4774 l4775 w4790 A4789; rcases A4789 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4792 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4793 := loc2t (s 0 + q)
  have w4794 := Wc (s 0) (s 0 + q) (by ring)
  have w4795 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4796 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g6 g7 g8 w4794 w4795 A4793; rcases A4793 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4793
  have l4797 := L5 (0) (s 0 + q) (by clear * - hs4796; omega) (by clear * - m5 hs4796; omega)
  have l4798 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4796; omega) (by clear * - hs4796; omega)
  have A4799 := loc2t (s 1 + q)
  have w4800 := Wc (s 1) (s 1 + q) (by ring)
  have w4801 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4802 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j1 j5 j6 j7 j8 k5 p1 p5 p6 p7 p8 g1 g6 g7 g8 w4795 hs4796 l4798 w4800 A4799; rcases A4799 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4799
  have l4803 := L5 (0) (s 1 + q) (by clear * - hs4802; omega) (by clear * - hs4802; omega)
  have l4804 := L5 (0) (s 1 + q - 1) (by clear * - hs4802; omega) (by clear * - hs4802; omega)
  have A4805 := loc2t (s 5 + q)
  have w4806 := Wc (s 5) (s 5 + q) (by ring)
  have w4807 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 m4 j0 j2 j3 j4 j5 j7 k5 p2 p3 p4 p5 p7 p0 g2 g3 g4 g7 w4794 hs4796 l4797 w4800 hs4802 l4803 w4806 w4807 A4805; rcases A4805 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4808 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4809 := loc2t (s 2 + q)
  have w4810 := Wc (s 2) (s 2 + q) (by ring)
  have w4811 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4812 : ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g3 g4 g5 g7 g8 w4810 w4811 A4809; rcases A4809 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4809
  have l4813 := L0 (1) (s 2 + q) (by clear * - hs4812; omega) (by clear * - hs4812; omega)
  have l4814 := L0 (1) (s 2 + q - 1) (by clear * - hs4812; omega) (by clear * - hs4812; omega)
  have A4815 := loc2t (s 3 + q)
  have w4816 := Wc (s 3) (s 3 + q) (by ring)
  have w4817 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 w4811 hs4812 l4814 w4816 A4815; rcases A4815 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4818 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4819 := loc2t (s 0 + q)
  have w4820 := Wc (s 0) (s 0 + q) (by ring)
  have w4821 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4822 : s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g5 g8 w4820 w4821 A4819; rcases A4819 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4819
  rcases hs4822 with hs4822 | hs4822
  ·
    have l4823 := L6 (0) (s 0 + q) (by clear * - hs4822; omega) (by clear * - m6 hs4822; omega)
    have l4824 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4822; omega) (by clear * - hs4822; omega)
    have A4825 := loc2t (s 6 + q)
    have w4826 := Wc (s 6) (s 6 + q) (by ring)
    have w4827 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m6 m7 j0 j1 j2 j3 j4 j5 k1 p1 p2 p3 p4 p5 p6 p0 g2 g3 g4 g5 w4820 w4821 hs4822 l4823 l4824 w4826 w4827 A4825; rcases A4825 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4828 := L7 (0) (s 0 + q) (by clear * - hs4822; omega) (by clear * - m7 hs4822; omega)
    have l4829 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs4822; omega) (by clear * - hs4822; omega)
    have A4830 := loc2t (s 1 + q)
    have w4831 := Wc (s 1) (s 1 + q) (by ring)
    have w4832 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4833 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j7 j8 k7 p1 p7 p8 g1 g8 w4821 hs4822 l4829 w4831 A4830; rcases A4830 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4830
    have l4834 := L7 (0) (s 1 + q) (by clear * - hs4833; omega) (by clear * - hs4833; omega)
    have l4835 := L7 (0) (s 1 + q - 1) (by clear * - hs4833; omega) (by clear * - hs4833; omega)
    have A4836 := loc2t (s 4 + q)
    have w4837 := Wc (s 4) (s 4 + q) (by ring)
    have w4838 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4839 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j2 j3 p2 p3 p4 g2 g3 hs4822 w4831 hs4833 l4834 w4838 A4836; rcases A4836 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4836
    have l4840 := L8 (0) (s 4 + q) (by clear * - hs4839; omega) (by clear * - hs4839; omega)
    have l4841 := L8 (0) (s 4 + q - 1) (by clear * - hs4839; omega) (by clear * - hs4839; omega)
    have A4842 := loc2t (s 2 + q)
    have w4843 := Wc (s 2) (s 2 + q) (by ring)
    have w4844 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4845 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j3 j4 p3 p4 g3 g4 hs4822 hs4833 w4837 l4840 w4843 A4842; rcases A4842 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4842
    have l4846 := L7 (0) (s 2 + q) (by clear * - hs4845; omega) (by clear * - hs4845; omega)
    have l4847 := L7 (0) (s 2 + q - 1) (by clear * - hs4845; omega) (by clear * - hs4845; omega)
    have A4848 := loc2t (s 3 + q)
    have w4849 := Wc (s 3) (s 3 + q) (by ring)
    have w4850 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4851 : s 3 + q = (s 8 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j2 j3 j4 p2 p3 p4 g2 g3 g4 hs4822 w4831 l4834 w4837 l4840 hs4845 w4849 w4850 A4848; rcases A4848 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4848
    have l4852 := L8 (0) (s 3 + q) (by clear * - hs4851; omega) (by clear * - m3 hs4839; omega)
    have l4853 := L7 (0) (s 3 + q - 1) (by clear * - m1 m2 hs4833; omega) (by clear * - hs4851; omega)
    have A4854 := loc2t (s 5 + q)
    have w4855 := Wc (s 5) (s 5 + q) (by ring)
    have w4856 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m4 m5 m6 j4 j5 p4 p5 g4 g5 hs4822 hs4833 w4838 hs4839 l4841 hs4845 w4855 A4854; rcases A4854 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4857 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4858 := loc2t (s 0 + q)
  have w4859 := Wc (s 0) (s 0 + q) (by ring)
  have w4860 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4861 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g5 g7 w4859 w4860 A4858; rcases A4858 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4858
  have l4862 := L6 (0) (s 0 + q) (by clear * - hs4861; omega) (by clear * - m6 hs4861; omega)
  have l4863 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4861; omega) (by clear * - hs4861; omega)
  have A4864 := loc2t (s 1 + q)
  have w4865 := Wc (s 1) (s 1 + q) (by ring)
  have w4866 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4867 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j2 j3 j4 j5 j8 p2 p3 p4 p5 p8 p0 g2 g3 g4 g5 g8 w4860 hs4861 l4863 w4865 A4864; rcases A4864 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4864
  have l4868 := L6 (0) (s 1 + q) (by clear * - hs4867; omega) (by clear * - hs4867; omega)
  have l4869 := L6 (0) (s 1 + q - 1) (by clear * - hs4867; omega) (by clear * - hs4867; omega)
  have A4870 := loc2t (s 2 + q)
  have w4871 := Wc (s 2) (s 2 + q) (by ring)
  have w4872 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4873 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 j0 j1 j3 j4 j5 j6 j8 k6 p1 p3 p4 p5 p6 p8 p0 g1 g3 g4 g5 g8 hs4861 w4865 hs4867 l4868 w4871 A4870; rcases A4870 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4870
  have l4874 := L6 (0) (s 2 + q) (by clear * - hs4873; omega) (by clear * - hs4873; omega)
  have l4875 := L6 (0) (s 2 + q - 1) (by clear * - hs4873; omega) (by clear * - hs4873; omega)
  have A4876 := loc2t (s 3 + q)
  have w4877 := Wc (s 3) (s 3 + q) (by ring)
  have w4878 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - m1 m2 m3 m4 m5 m7 m8 hlast j0 j2 j3 j4 j5 j6 j8 k6 p2 p3 p4 p5 p6 p8 p0 g2 g3 g4 g5 g8 w4859 hs4861 l4862 w4865 hs4867 l4868 w4877 A4876; rcases A4876 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4879 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4880 := loc2t (s 0 + q)
  have w4881 := Wc (s 0) (s 0 + q) (by ring)
  have w4882 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4883 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g5 g7 g8 w4881 w4882 A4880; rcases A4880 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4880
  have l4884 := L6 (0) (s 0 + q) (by clear * - hs4883; omega) (by clear * - m6 hs4883; omega)
  have l4885 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4883; omega) (by clear * - hs4883; omega)
  have A4886 := loc2t (s 1 + q)
  have w4887 := Wc (s 1) (s 1 + q) (by ring)
  have w4888 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4889 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 p0 g1 g2 g3 g4 g5 g7 w4881 w4882 hs4883 l4884 l4885 w4887 A4886; rcases A4886 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4886
  have l4890 := L6 (0) (s 1 + q) (by clear * - hs4889; omega) (by clear * - hs4889; omega)
  have l4891 := L6 (0) (s 1 + q - 1) (by clear * - hs4889; omega) (by clear * - hs4889; omega)
  have A4892 := loc2t (s 4 + q)
  have w4893 := Wc (s 4) (s 4 + q) (by ring)
  have w4894 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs4895 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 k6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g3 g4 g5 w4881 hs4883 l4884 w4887 hs4889 l4890 w4893 w4894 A4892; rcases A4892 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4892
  have l4896 := L7 (0) (s 4 + q) (by clear * - hs4895; omega) (by clear * - hs4895; omega)
  have l4897 := L7 (0) (s 4 + q - 1) (by clear * - hs4895; omega) (by clear * - hs4895; omega)
  have A4898 := loc2t (s 2 + q)
  have w4899 := Wc (s 2) (s 2 + q) (by ring)
  have w4900 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4901 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m8 hlast j3 j4 p3 p4 g3 g4 hs4883 hs4889 w4893 hs4895 l4896 w4899 A4898; rcases A4898 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4898
  have l4902 := L6 (0) (s 2 + q) (by clear * - hs4901; omega) (by clear * - hs4901; omega)
  have l4903 := L6 (0) (s 2 + q - 1) (by clear * - hs4901; omega) (by clear * - hs4901; omega)
  have A4904 := loc2t (s 3 + q)
  have w4905 := Wc (s 3) (s 3 + q) (by ring)
  have w4906 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs4907 : s 3 + q = (s 7 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m8 hlast j2 j3 j4 p2 p3 p4 g2 g3 g4 hs4883 w4887 l4890 w4893 hs4895 l4896 hs4901 w4905 w4906 A4904; rcases A4904 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4904
  have l4908 := L7 (0) (s 3 + q) (by clear * - hs4907; omega) (by clear * - m3 hs4895; omega)
  have l4909 := L6 (0) (s 3 + q - 1) (by clear * - m1 m2 hs4889; omega) (by clear * - hs4907; omega)
  have A4910 := loc2t (s 5 + q)
  have w4911 := Wc (s 5) (s 5 + q) (by ring)
  have w4912 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs4913 : s 5 + q = (s 8 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 m5 j0 j1 j4 j5 j6 k6 p1 p5 p6 p0 g1 g4 g5 hs4883 w4887 hs4889 l4890 w4894 hs4895 l4897 w4911 w4912 A4910; rcases A4910 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4910
  have l4914 := L8 (0) (s 5 + q) (by clear * - hs4913; omega) (by clear * - hq1 m5 hs4883; omega)
  have l4915 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs4895; omega) (by clear * - hs4913; omega)
  have A4916 := loc2t (s 6 + q)
  have w4917 := Wc (s 6) (s 6 + q) (by ring)
  have w4918 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  exfalso; (clear * - hq1 m4 m5 j0 j1 j2 j3 j4 j5 j6 k6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g3 g4 g5 hs4883 w4887 hs4889 l4890 w4893 hs4895 l4896 hs4901 w4917 A4916; rcases A4916 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4919 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4920 := loc2t (s 0 + q)
  have w4921 := Wc (s 0) (s 0 + q) (by ring)
  have w4922 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g5 g6 g8 w4921 w4922 A4920; rcases A4920 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4923 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4924 := loc2t (s 0 + q)
  have w4925 := Wc (s 0) (s 0 + q) (by ring)
  have w4926 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4927 : s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g5 g6 g8 w4925 w4926 A4924; rcases A4924 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4924
  have l4928 := L7 (0) (s 0 + q) (by clear * - hs4927; omega) (by clear * - m7 hs4927; omega)
  have l4929 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs4927; omega) (by clear * - hs4927; omega)
  have A4930 := loc2t (s 1 + q)
  have w4931 := Wc (s 1) (s 1 + q) (by ring)
  have w4932 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4933 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j2 j3 j4 j5 j6 p2 p3 p4 p5 p6 p0 g2 g3 g4 g5 g6 w4926 hs4927 l4929 w4931 A4930; rcases A4930 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4930
  have l4934 := L7 (0) (s 1 + q) (by clear * - hs4933; omega) (by clear * - hs4933; omega)
  have l4935 := L7 (0) (s 1 + q - 1) (by clear * - hs4933; omega) (by clear * - hs4933; omega)
  have A4936 := loc2t (s 2 + q)
  have w4937 := Wc (s 2) (s 2 + q) (by ring)
  have w4938 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4939 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 k7 p3 p4 p5 p6 p7 p0 g3 g4 g5 g6 w4925 hs4927 l4928 hs4933 w4937 A4936; rcases A4936 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4936
  have l4940 := L7 (0) (s 2 + q) (by clear * - hs4939; omega) (by clear * - hs4939; omega)
  have l4941 := L7 (0) (s 2 + q - 1) (by clear * - hs4939; omega) (by clear * - hs4939; omega)
  have A4942 := loc2t (s 3 + q)
  have w4943 := Wc (s 3) (s 3 + q) (by ring)
  have w4944 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - m1 m2 m3 m4 m5 m6 m8 hlast j0 j2 j3 j4 j5 j6 j7 k7 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g5 g6 w4925 hs4927 l4928 w4931 hs4933 l4934 w4943 A4942; rcases A4942 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4945 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4946 := loc2t (s 0 + q)
  have w4947 := Wc (s 0) (s 0 + q) (by ring)
  have w4948 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g5 g6 g7 w4947 w4948 A4946; rcases A4946 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4949 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4950 := loc2t (s 0 + q)
  have w4951 := Wc (s 0) (s 0 + q) (by ring)
  have w4952 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g5 g6 g7 g8 w4951 w4952 A4950; rcases A4950 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4953 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4954 := loc2t (s 1 + q)
  have w4955 := Wc (s 1) (s 1 + q) (by ring)
  have w4956 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j3 j4 j5 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g2 g3 g4 g5 g6 g7 g8 w4955 w4956 A4954; rcases A4954 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4957 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4958 := loc2t (s 1 + q)
  have w4959 := Wc (s 1) (s 1 + q) (by ring)
  have w4960 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4961 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g3 g4 g5 g6 g7 w4959 w4960 A4958; rcases A4958 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4958
  rcases hs4961 with hs4961 | hs4961 | hs4961
  ·
    have l4962 := L2 (0) (s 1 + q) (by clear * - hs4961; omega) (by clear * - hs4961; omega)
    have l4963 := L2 (0) (s 1 + q - 1) (by clear * - hs4961; omega) (by clear * - hs4961; omega)
    have A4964 := loc2t (s 7 + q)
    have w4965 := Wc (s 7) (s 7 + q) (by ring)
    have w4966 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs4967 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 j6 p1 p3 p4 p5 p6 p7 p0 g0 g1 g3 g4 g5 g6 w4960 hs4961 l4963 w4965 w4966 A4964; rcases A4964 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4964
    have l4968 := L7 (0) (s 7 + q) (by clear * - hs4967; omega) (by clear * - hs4967; omega)
    have l4969 := L7 (0) (s 7 + q - 1) (by clear * - hs4967; omega) (by clear * - hs4967; omega)
    have A4970 := loc2t (s 3 + q)
    have w4971 := Wc (s 3) (s 3 + q) (by ring)
    have w4972 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m4 m5 m6 m8 hlast j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 hs4961 hs4967 w4971 A4970; rcases A4970 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4973 := L8 (0) (s 1 + q) (by clear * - hs4961; omega) (by clear * - m8 hlast hs4961; omega)
    have l4974 := L7 (0) (s 1 + q - 1) (by clear * - m7 hs4961; omega) (by clear * - hs4961; omega)
    have A4975 := loc2t (s 0 + q)
    have w4976 := Wc (s 0) (s 0 + q) (by ring)
    have w4977 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g5 g6 g7 w4959 w4960 l4973 l4974 w4976 w4977 A4975; rcases A4975 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4978 := L8 (0) (s 1 + q) (by clear * - hs4961; omega) (by clear * - hs4961; omega)
    have l4979 := L8 (0) (s 1 + q - 1) (by clear * - hs4961; omega) (by clear * - hs4961; omega)
    have A4980 := loc2t (s 4 + q)
    have w4981 := Wc (s 4) (s 4 + q) (by ring)
    have w4982 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 j4 p1 p2 p3 p4 g2 g3 g4 w4959 w4960 hs4961 l4978 l4979 w4981 A4980; rcases A4980 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4983 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4984 := loc2t (s 1 + q)
  have w4985 := Wc (s 1) (s 1 + q) (by ring)
  have w4986 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4987 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j8 p1 p2 p3 p4 p5 p6 p8 p0 g0 g1 g2 g3 g4 g5 g6 g8 w4985 w4986 A4984; rcases A4984 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4984
  rcases hs4987 with hs4987 | hs4987 | hs4987
  ·
    have l4988 := L2 (0) (s 1 + q) (by clear * - hs4987; omega) (by clear * - hs4987; omega)
    have l4989 := L2 (0) (s 1 + q - 1) (by clear * - hs4987; omega) (by clear * - hs4987; omega)
    have A4990 := loc2t (s 6 + q)
    have w4991 := Wc (s 6) (s 6 + q) (by ring)
    have w4992 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs4993 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 j7 p1 p3 p4 p5 p6 p7 p0 g0 g1 g3 g4 g5 g7 w4986 hs4987 l4989 w4991 w4992 A4990; rcases A4990 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4990
    have l4994 := L6 (0) (s 6 + q) (by clear * - hs4993; omega) (by clear * - hs4993; omega)
    have l4995 := L6 (0) (s 6 + q - 1) (by clear * - hs4993; omega) (by clear * - hs4993; omega)
    have A4996 := loc2t (s 3 + q)
    have w4997 := Wc (s 3) (s 3 + q) (by ring)
    have w4998 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m4 m5 m7 m8 hlast j4 j5 j6 p4 p5 p6 g4 g5 g6 hs4987 hs4993 w4997 A4996; rcases A4996 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4999 := L7 (0) (s 1 + q) (by clear * - hs4987; omega) (by clear * - m7 hs4987; omega)
    have l5000 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs4987; omega) (by clear * - hs4987; omega)
    have A5001 := loc2t (s 4 + q)
    have w5002 := Wc (s 4) (s 4 + q) (by ring)
    have w5003 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs5004 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 j5 j6 p1 p2 p3 p4 p5 p6 g2 g3 g5 g6 w4985 w4986 hs4987 l4999 l5000 w5002 w5003 A5001; rcases A5001 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5001
    have l5005 := L8 (0) (s 4 + q) (by clear * - hs5004; omega) (by clear * - hs5004; omega)
    have l5006 := L8 (0) (s 4 + q - 1) (by clear * - hs5004; omega) (by clear * - hs5004; omega)
    have A5007 := loc2t (s 0 + q)
    have w5008 := Wc (s 0) (s 0 + q) (by ring)
    have w5009 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5010 : s 0 + q = (s 5 + 0 * K) := by clear * - m0 m4 m5 m6 m7 j3 j4 j5 j6 p1 p3 p4 p5 p6 p0 g3 g4 g5 g6 w4986 hs4987 l5000 w5003 hs5004 l5006 w5008 w5009 A5007; rcases A5007 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5007
    have l5011 := L5 (0) (s 0 + q) (by clear * - hs5010; omega) (by clear * - m5 hs5010; omega)
    have l5012 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs5010; omega) (by clear * - hs5010; omega)
    have A5013 := loc2t (s 2 + q)
    have w5014 := Wc (s 2) (s 2 + q) (by ring)
    have w5015 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5016 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j3 j4 p3 p4 g3 g4 hs4987 w5002 hs5004 l5005 w5014 A5013; rcases A5013 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5013
    have l5017 := L7 (0) (s 2 + q) (by clear * - hs5016; omega) (by clear * - hs5016; omega)
    have l5018 := L7 (0) (s 2 + q - 1) (by clear * - hs5016; omega) (by clear * - hs5016; omega)
    have A5019 := loc2t (s 3 + q)
    have w5020 := Wc (s 3) (s 3 + q) (by ring)
    have w5021 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs5022 : s 3 + q = (s 8 + 0 * K) := by clear * - m0 m2 m3 m4 m5 m6 j2 j3 j4 p2 p3 p4 g2 g3 g4 w4985 hs4987 l4999 w5002 hs5004 l5005 hs5016 w5020 w5021 A5019; rcases A5019 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5019
    have l5023 := L8 (0) (s 3 + q) (by clear * - hs5022; omega) (by clear * - m3 hs5004; omega)
    have l5024 := L7 (0) (s 3 + q - 1) (by clear * - m2 hs5016; omega) (by clear * - hs5022; omega)
    have A5025 := loc2t (s 5 + q)
    have w5026 := Wc (s 5) (s 5 + q) (by ring)
    have w5027 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m4 m5 m6 j4 j5 p5 g4 g5 hs4987 w5003 hs5004 l5006 hs5010 hs5016 hs5022 w5026 A5025; rcases A5025 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5028 := L8 (0) (s 1 + q) (by clear * - hs4987; omega) (by clear * - hs4987; omega)
    have l5029 := L8 (0) (s 1 + q - 1) (by clear * - hs4987; omega) (by clear * - hs4987; omega)
    have A5030 := loc2t (s 4 + q)
    have w5031 := Wc (s 4) (s 4 + q) (by ring)
    have w5032 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 j4 p1 p2 p3 p4 g2 g3 g4 w4985 w4986 hs4987 l5028 l5029 w5031 A5030; rcases A5030 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5033 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5034 := loc2t (s 7 + q)
  have w5035 := Wc (s 7) (s 7 + q) (by ring)
  have w5036 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs5037 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 1 + 1 * K) ∨ ((s 5 + 1 * K) < s 7 + q ∧ s 7 + q < (s 6 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 j4 j5 j6 j7 j8 p2 p3 p4 p5 p6 p7 p8 g2 g3 g4 g5 g6 g7 g8 w5035 w5036 A5034; rcases A5034 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5034
  rcases hs5037 with hs5037 | hs5037 | hs5037
  ·
    have l5038 := L0 (1) (s 7 + q) (by clear * - hs5037; omega) (by clear * - hs5037; omega)
    have l5039 := L0 (1) (s 7 + q - 1) (by clear * - hs5037; omega) (by clear * - hs5037; omega)
    have A5040 := loc2t (s 1 + q)
    have w5041 := Wc (s 1) (s 1 + q) (by ring)
    have w5042 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5043 : s 1 + q = (s 8 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p7 g2 g3 g4 g5 g6 w5035 w5036 hs5037 l5038 l5039 w5041 w5042 A5040; rcases A5040 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5040
    have l5044 := L8 (0) (s 1 + q) (by clear * - hs5043; omega) (by clear * - m8 hlast hs5043; omega)
    have l5045 := L7 (0) (s 1 + q - 1) (by clear * - m7 hs5043; omega) (by clear * - hs5043; omega)
    have A5046 := loc2t (s 0 + q)
    have w5047 := Wc (s 0) (s 0 + q) (by ring)
    have w5048 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA j2 j3 j4 j5 j6 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g5 g6 w5036 l5039 w5041 l5044 w5047 w5048 A5046; rcases A5046 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5049 := L1 (1) (s 7 + q) (by clear * - hs5037; omega) (by clear * - m1 hs5037; omega)
    have l5050 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs5037; omega) (by clear * - hs5037; omega)
    have A5051 := loc2t (s 0 + q)
    have w5052 := Wc (s 0) (s 0 + q) (by ring)
    have w5053 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m4 m5 m6 j2 j3 j4 j5 j6 j8 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g5 g6 g8 w5035 w5036 hs5037 l5049 l5050 w5052 w5053 A5051; rcases A5051 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5054 := L5 (1) (s 7 + q) (by clear * - hs5037; omega) (by clear * - hs5037; omega)
    have l5055 := L5 (1) (s 7 + q - 1) (by clear * - hs5037; omega) (by clear * - hs5037; omega)
    have A5056 := loc2t (s 0 + q)
    have w5057 := Wc (s 0) (s 0 + q) (by ring)
    have w5058 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m7 m8 hlast j7 j8 p7 p8 p0 g7 g8 w5036 hs5037 l5055 w5058 A5056; rcases A5056 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5059 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5060 := loc2t (s 1 + q)
  have w5061 := Wc (s 1) (s 1 + q) (by ring)
  have w5062 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs5063 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g3 g4 g5 g7 g8 w5061 w5062 A5060; rcases A5060 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5060
  rcases hs5063 with hs5063 | hs5063 | hs5063
  ·
    have l5064 := L2 (0) (s 1 + q) (by clear * - hs5063; omega) (by clear * - hs5063; omega)
    have l5065 := L2 (0) (s 1 + q - 1) (by clear * - hs5063; omega) (by clear * - hs5063; omega)
    have A5066 := loc2t (s 5 + q)
    have w5067 := Wc (s 5) (s 5 + q) (by ring)
    have w5068 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs5069 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j7 j8 p1 p3 p4 p5 p7 p8 p0 g0 g1 g3 g4 g7 g8 w5062 hs5063 l5065 w5067 w5068 A5066; rcases A5066 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5066
    have l5070 := L5 (0) (s 5 + q) (by clear * - hs5069; omega) (by clear * - hs5069; omega)
    have l5071 := L5 (0) (s 5 + q - 1) (by clear * - hs5069; omega) (by clear * - hs5069; omega)
    have A5072 := loc2t (s 3 + q)
    have w5073 := Wc (s 3) (s 3 + q) (by ring)
    have w5074 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m4 m6 m7 m8 hlast j4 j5 p4 p5 g4 g5 hs5063 hs5069 w5073 A5072; rcases A5072 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5075 := L6 (0) (s 1 + q) (by clear * - hs5063; omega) (by clear * - m6 hs5063; omega)
    have l5076 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs5063; omega) (by clear * - hs5063; omega)
    have A5077 := loc2t (s 6 + q)
    have w5078 := Wc (s 6) (s 6 + q) (by ring)
    have w5079 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j7 j8 p1 p6 p7 p8 p0 g0 g7 g8 w5062 hs5063 l5076 w5078 w5079 A5077; rcases A5077 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5080 := L8 (0) (s 1 + q) (by clear * - hs5063; omega) (by clear * - hs5063; omega)
    have l5081 := L8 (0) (s 1 + q - 1) (by clear * - hs5063; omega) (by clear * - hs5063; omega)
    have A5082 := loc2t (s 4 + q)
    have w5083 := Wc (s 4) (s 4 + q) (by ring)
    have w5084 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 j4 p1 p2 p3 p4 g2 g3 g4 w5061 w5062 hs5063 l5080 l5081 w5083 A5082; rcases A5082 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5085 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5086 := loc2t (s 1 + q)
  have w5087 := Wc (s 1) (s 1 + q) (by ring)
  have w5088 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs5089 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) ∨ s 1 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 g1 g2 g3 g4 g5 g7 w5087 w5088 A5086; rcases A5086 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5086
  rcases hs5089 with hs5089 | hs5089 | hs5089 | hs5089 | hs5089 | hs5089
  ·
    have l5090 := L2 (0) (s 1 + q) (by clear * - hs5089; omega) (by clear * - hs5089; omega)
    have l5091 := L2 (0) (s 1 + q - 1) (by clear * - hs5089; omega) (by clear * - hs5089; omega)
    have A5092 := loc2t (s 6 + q)
    have w5093 := Wc (s 6) (s 6 + q) (by ring)
    have w5094 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs5095 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 j6 j7 k7 p1 p3 p4 p5 p6 p7 p0 g0 g1 g3 g4 g5 g6 w5088 hs5089 l5091 w5093 w5094 A5092; rcases A5092 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5092
    have l5096 := L7 (0) (s 6 + q) (by clear * - hs5095; omega) (by clear * - hs5095; omega)
    have l5097 := L7 (0) (s 6 + q - 1) (by clear * - hs5095; omega) (by clear * - hs5095; omega)
    have A5098 := loc2t (s 3 + q)
    have w5099 := Wc (s 3) (s 3 + q) (by ring)
    have w5100 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m4 m5 m8 hlast j3 j4 j5 p4 p5 p6 g3 g4 g5 hs5089 w5093 w5094 hs5095 l5096 l5097 w5100 A5098; rcases A5098 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5101 := L6 (0) (s 1 + q) (by clear * - hs5089; omega) (by clear * - m6 hs5089; omega)
    have l5102 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs5089; omega) (by clear * - hs5089; omega)
    have A5103 := loc2t (s 6 + q)
    have w5104 := Wc (s 6) (s 6 + q) (by ring)
    have w5105 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs5106 : s 6 + q = (s 8 + 0 * K) := by clear * - hq1 hA m0 m6 m7 m8 hlast j2 j3 j4 j5 p1 p2 p3 p4 p5 p6 g2 g3 g4 g5 w5087 w5088 hs5089 l5101 l5102 w5104 w5105 A5103; rcases A5103 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5103
    have l5107 := L8 (0) (s 6 + q) (by clear * - hs5106; omega) (by clear * - m8 hlast hs5106; omega)
    have l5108 := L7 (0) (s 6 + q - 1) (by clear * - m7 hs5106; omega) (by clear * - hs5106; omega)
    have A5109 := loc2t (s 0 + q)
    have w5110 := Wc (s 0) (s 0 + q) (by ring)
    have w5111 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m6 m7 m8 hlast j0 j2 j3 j4 j5 j7 k7 p2 p3 p4 p5 p6 p7 g2 g3 g4 g5 w5087 hs5089 l5101 w5105 l5108 w5110 w5111 A5109; rcases A5109 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5112 := L6 (0) (s 1 + q) (by clear * - hs5089; omega) (by clear * - hs5089; omega)
    have l5113 := L6 (0) (s 1 + q - 1) (by clear * - hs5089; omega) (by clear * - hs5089; omega)
    have A5114 := loc2t (s 4 + q)
    have w5115 := Wc (s 4) (s 4 + q) (by ring)
    have w5116 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs5117 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j2 j3 j4 j7 j8 k7 p1 p2 p3 p4 p7 p8 p0 g2 g3 g4 g8 w5087 w5088 hs5089 l5112 l5113 w5115 w5116 A5114; rcases A5114 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5114
    have l5118 := L7 (0) (s 4 + q) (by clear * - hs5117; omega) (by clear * - hs5117; omega)
    have l5119 := L7 (0) (s 4 + q - 1) (by clear * - hs5117; omega) (by clear * - hs5117; omega)
    have A5120 := loc2t (s 0 + q)
    have w5121 := Wc (s 0) (s 0 + q) (by ring)
    have w5122 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5123 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 m5 j0 j2 j3 j4 j5 j7 k7 p1 p2 p3 p4 p5 p7 g2 g3 g4 g5 w5087 w5088 hs5089 l5112 l5113 w5115 l5118 w5121 w5122 A5120; rcases A5120 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5120
    have l5124 := L2 (0) (s 0 + q) (by clear * - hs5123; omega) (by clear * - m2 hs5123; omega)
    have l5125 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs5123; omega) (by clear * - hs5123; omega)
    have A5126 := loc2t (s 2 + q)
    have w5127 := Wc (s 2) (s 2 + q) (by ring)
    have w5128 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5129 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m8 hlast j3 j4 p3 p4 g3 g4 hs5089 w5115 hs5117 l5118 hs5123 w5127 A5126; rcases A5126 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5126
    have l5130 := L6 (0) (s 2 + q) (by clear * - hs5129; omega) (by clear * - hs5129; omega)
    have l5131 := L6 (0) (s 2 + q - 1) (by clear * - hs5129; omega) (by clear * - hs5129; omega)
    have A5132 := loc2t (s 3 + q)
    have w5133 := Wc (s 3) (s 3 + q) (by ring)
    have w5134 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs5135 : s 3 + q = (s 7 + 0 * K) := by clear * - m2 m3 m4 m5 m8 hlast j1 j3 j4 p1 p3 p4 g1 g3 g4 w5087 l5112 w5115 hs5117 l5118 w5121 hs5123 l5124 hs5129 w5133 w5134 A5132; rcases A5132 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5132
    have l5136 := L7 (0) (s 3 + q) (by clear * - hs5135; omega) (by clear * - m3 hs5117; omega)
    have l5137 := L6 (0) (s 3 + q - 1) (by clear * - m1 m2 hs5089; omega) (by clear * - hs5135; omega)
    have A5138 := loc2t (s 5 + q)
    have w5139 := Wc (s 5) (s 5 + q) (by ring)
    have w5140 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m4 m5 m8 hlast j0 j1 j3 j4 j5 j7 k7 p1 p3 p4 p5 p7 p0 g1 g3 g4 g5 w5087 l5112 w5116 hs5117 l5119 w5121 hs5123 l5124 hs5129 w5139 A5138; rcases A5138 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5141 := L7 (0) (s 1 + q) (by clear * - hs5089; omega) (by clear * - hs5089; omega)
    have l5142 := L7 (0) (s 1 + q - 1) (by clear * - hs5089; omega) (by clear * - hs5089; omega)
    have A5143 := loc2t (s 3 + q)
    have w5144 := Wc (s 3) (s 3 + q) (by ring)
    have w5145 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs5146 : ((s 0 + 1 * K) < s 3 + q ∧ s 3 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j2 j3 j8 p2 p3 p8 g2 g3 g8 w5087 hs5089 l5141 w5144 w5145 A5143; rcases A5143 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5143
    have l5147 := L0 (1) (s 3 + q) (by clear * - hs5146; omega) (by clear * - hs5146; omega)
    have l5148 := L0 (1) (s 3 + q - 1) (by clear * - hs5146; omega) (by clear * - hs5146; omega)
    have A5149 := loc2t (s 0 + q)
    have w5150 := Wc (s 0) (s 0 + q) (by ring)
    have w5151 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5152 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 m3 m4 m5 m6 m8 hlast j1 j8 p1 p8 p0 g1 g8 w5087 hs5089 l5141 hs5146 w5150 w5151 A5149; rcases A5149 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5149
    have l5153 := L2 (0) (s 0 + q) (by clear * - hs5152; omega) (by clear * - hq1 hs5146; omega)
    have l5154 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs5152; omega) (by clear * - hs5152; omega)
    have A5155 := loc2t (s 2 + q)
    have w5156 := Wc (s 2) (s 2 + q) (by ring)
    have w5157 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5158 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j1 j8 p1 p3 p8 g1 g8 w5087 hs5089 l5141 w5145 l5148 hs5152 w5156 A5155; rcases A5155 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5155
    have l5159 := L7 (0) (s 2 + q) (by clear * - hs5158; omega) (by clear * - hs5158; omega)
    have l5160 := L7 (0) (s 2 + q - 1) (by clear * - hs5158; omega) (by clear * - hs5158; omega)
    have A5161 := loc2t (s 4 + q)
    have w5162 := Wc (s 4) (s 4 + q) (by ring)
    have w5163 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m4 m5 m6 m8 hlast j1 j3 j4 p1 p3 p4 g1 g3 g4 hs5089 w5145 hs5146 l5148 w5162 A5161; rcases A5161 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5164 := L8 (0) (s 1 + q) (by clear * - hs5089; omega) (by clear * - m8 hlast hs5089; omega)
    have l5165 := L7 (0) (s 1 + q - 1) (by clear * - m7 hs5089; omega) (by clear * - hs5089; omega)
    have A5166 := loc2t (s 4 + q)
    have w5167 := Wc (s 4) (s 4 + q) (by ring)
    have w5168 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs5169 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 p2 p3 p4 g2 g3 w5087 hs5089 l5164 w5168 A5166; rcases A5166 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5166
    have l5170 := L0 (1) (s 4 + q) (by clear * - hs5169; omega) (by clear * - hs5169; omega)
    have l5171 := L0 (1) (s 4 + q - 1) (by clear * - hs5169; omega) (by clear * - hs5169; omega)
    have A5172 := loc2t (s 0 + q)
    have w5173 := Wc (s 0) (s 0 + q) (by ring)
    have w5174 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5175 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m1 m4 m5 m6 m7 m8 hlast j2 j3 j4 p2 p3 p4 p0 g2 g3 g4 w5087 l5164 w5167 hs5169 l5170 w5173 w5174 A5172; rcases A5172 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5172
    have l5176 := L3 (0) (s 0 + q) (by clear * - hs5175; omega) (by clear * - hq1 hs5169; omega)
    have l5177 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs5175; omega) (by clear * - hs5175; omega)
    have A5178 := loc2t (s 2 + q)
    have w5179 := Wc (s 2) (s 2 + q) (by ring)
    have w5180 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5181 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 hs5089 hs5175; omega
    clear A5178
    have l5182 := L8 (0) (s 2 + q) (by clear * - hs5181; omega) (by clear * - hs5181; omega)
    have l5183 := L8 (0) (s 2 + q - 1) (by clear * - hs5181; omega) (by clear * - hs5181; omega)
    have A5184 := loc2t (s 3 + q)
    have w5185 := Wc (s 3) (s 3 + q) (by ring)
    have w5186 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m4 m5 m6 m7 j2 j3 p2 p3 g2 g3 w5087 hs5089 l5164 hs5169 hs5175 hs5181 w5185 A5184; rcases A5184 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5187 := L8 (0) (s 1 + q) (by clear * - hs5089; omega) (by clear * - hs5089; omega)
    have l5188 := L8 (0) (s 1 + q - 1) (by clear * - hs5089; omega) (by clear * - hs5089; omega)
    have A5189 := loc2t (s 4 + q)
    have w5190 := Wc (s 4) (s 4 + q) (by ring)
    have w5191 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 j4 p1 p2 p3 p4 g2 g3 g4 w5087 w5088 hs5089 l5187 l5188 w5190 A5189; rcases A5189 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
