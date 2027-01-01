import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 6

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
--++-----, --++----+, --++---+-, --++---++, --++--+--, --++--+-+, --++--++-, --++--+++, --++-+---, --++-+--+, --++-+-+-, --++-+-++, --++-++--, --++-++-+, --++-+++-, --++-++++, --+++----, --+++---+ of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub3629 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3630 := loc2t (s 2 + q)
  have w3631 := Wc (s 2) (s 2 + q) (by ring)
  have w3632 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs3633 : ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j6 j7 j8 p1 p2 p4 p5 p6 p7 p8 p0 g0 g1 g2 g4 g5 g6 g7 g8 w3631 w3632 A3630; rcases A3630 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3630
  have l3634 := L0 (1) (s 2 + q) (by clear * - hs3633; omega) (by clear * - hs3633; omega)
  have l3635 := L0 (1) (s 2 + q - 1) (by clear * - hs3633; omega) (by clear * - hs3633; omega)
  have A3636 := loc2t (s 3 + q)
  have w3637 := Wc (s 3) (s 3 + q) (by ring)
  have w3638 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j4 j5 j6 j7 j8 p2 p4 p5 p6 p7 p8 p0 g0 g2 g4 g5 g6 g7 g8 w3631 hs3633 l3634 w3637 A3636; rcases A3636 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3639 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3640 := loc2t (s 3 + q)
  have w3641 := Wc (s 3) (s 3 + q) (by ring)
  have w3642 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs3643 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 3 + q ∧ s 3 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 k1 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g5 g6 g7 w3641 w3642 A3640; rcases A3640 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3640
  rcases hs3643 with hs3643 | hs3643 | hs3643 | hs3643
  ·
    have l3644 := L4 (0) (s 3 + q) (by clear * - hs3643; omega) (by clear * - hs3643; omega)
    have l3645 := L4 (0) (s 3 + q - 1) (by clear * - hs3643; omega) (by clear * - hs3643; omega)
    have A3646 := loc2t (s 1 + q)
    have w3647 := Wc (s 1) (s 1 + q) (by ring)
    have w3648 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3649 : ((s 1 + 0 * K) < s 1 + q ∧ s 1 + q < (s 2 + 0 * K)) := by clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 w3641 hs3643 l3644 w3647 A3646; rcases A3646 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3646
    have l3650 := L1 (0) (s 1 + q) (by clear * - hs3649; omega) (by clear * - hs3649; omega)
    have l3651 := L1 (0) (s 1 + q - 1) (by clear * - hs3649; omega) (by clear * - hs3649; omega)
    have A3652 := loc2t (s 0 + q)
    have w3653 := Wc (s 0) (s 0 + q) (by ring)
    have w3654 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m2 m3 m5 m6 m7 m8 hlast j0 j1 p1 g0 g1 hs3643 hs3649 w3654 A3652; rcases A3652 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3655 := L8 (0) (s 3 + q) (by clear * - hs3643; omega) (by clear * - m8 hlast hs3643; omega)
    have l3656 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs3643; omega) (by clear * - hs3643; omega)
    have A3657 := loc2t (s 2 + q)
    have w3658 := Wc (s 2) (s 2 + q) (by ring)
    have w3659 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3660 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m8 hlast j2 j4 j5 j6 j7 p3 p4 p5 p6 p7 g2 g4 g5 g6 g7 w3642 hs3643 l3656 w3659 A3657; rcases A3657 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3657
    have l3661 := L7 (0) (s 2 + q) (by clear * - hs3660; omega) (by clear * - hs3660; omega)
    have l3662 := L7 (0) (s 2 + q - 1) (by clear * - hs3660; omega) (by clear * - hs3660; omega)
    have A3663 := loc2t (s 6 + q)
    have w3664 := Wc (s 6) (s 6 + q) (by ring)
    have w3665 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3666 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m3 m4 m5 m6 m8 hlast j2 j4 j5 j7 p2 p3 p4 p5 p6 p7 g2 g4 g5 g7 w3641 w3642 hs3643 l3655 l3656 hs3660 w3664 w3665 A3663; rcases A3663 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3663
    have l3667 := L0 (1) (s 6 + q) (by clear * - hs3666; omega) (by clear * - hs3666; omega)
    have l3668 := L0 (1) (s 6 + q - 1) (by clear * - hs3666; omega) (by clear * - hs3666; omega)
    have A3669 := loc2t (s 0 + q)
    have w3670 := Wc (s 0) (s 0 + q) (by ring)
    have w3671 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3672 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m2 m3 m4 m5 m6 j2 j4 j5 j6 p2 p4 p5 p6 p0 g2 g4 g5 g6 w3641 l3655 hs3660 w3664 hs3666 l3667 w3670 w3671 A3669; rcases A3669 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3669
    have l3673 := L5 (0) (s 0 + q) (by clear * - hs3672; omega) (by clear * - hq1 hs3666; omega)
    have l3674 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3672; omega) (by clear * - hs3672; omega)
    have A3675 := loc2t (s 1 + q)
    have w3676 := Wc (s 1) (s 1 + q) (by ring)
    have w3677 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3678 : s 1 + q = (s 7 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j2 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g2 g4 g5 g6 g7 w3642 l3656 hs3660 w3665 l3668 w3676 w3677 A3675; rcases A3675 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3675
    have l3679 := L7 (0) (s 1 + q) (by clear * - hs3678; omega) (by clear * - m1 hs3660; omega)
    have l3680 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs3678; omega) (by clear * - hs3678; omega)
    have A3681 := loc2t (s 4 + q)
    have w3682 := Wc (s 4) (s 4 + q) (by ring)
    have w3683 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3684 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 hs3643 hs3672; omega
    clear A3681
    have l3685 := L8 (0) (s 4 + q) (by clear * - hs3684; omega) (by clear * - hs3684; omega)
    have l3686 := L8 (0) (s 4 + q - 1) (by clear * - hs3684; omega) (by clear * - hs3684; omega)
    have A3687 := loc2t (s 5 + q)
    have w3688 := Wc (s 5) (s 5 + q) (by ring)
    have w3689 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m6 j4 j5 j6 j7 p4 p5 p6 p7 g4 g5 g6 g7 w3641 l3655 hs3660 hs3666 hs3672 w3688 A3687; rcases A3687 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3690 := L8 (0) (s 3 + q) (by clear * - hs3643; omega) (by clear * - hs3643; omega)
    have l3691 := L8 (0) (s 3 + q - 1) (by clear * - hs3643; omega) (by clear * - hs3643; omega)
    have A3692 := loc2t (s 8 + q)
    have w3693 := Wc (s 8) (s 8 + q) (by ring)
    have w3694 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs3695 : s 8 + q = (s 2 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j1 j4 j5 j6 j7 p1 p3 p4 p5 p6 p7 p8 g1 g4 g5 g6 g7 w3641 w3642 hs3643 l3690 l3691 w3693 w3694 A3692; rcases A3692 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3692
    have l3696 := L2 (1) (s 8 + q) (by clear * - hs3695; omega) (by clear * - hq1 hs3643; omega)
    have l3697 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs3695; omega) (by clear * - hs3695; omega)
    have A3698 := loc2t (s 2 + q)
    have w3699 := Wc (s 2) (s 2 + q) (by ring)
    have w3700 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 p8 g4 g5 g6 g7 w3641 w3642 hs3643 l3690 l3691 w3694 hs3695 l3697 w3699 w3700 A3698; rcases A3698 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3701 := L0 (1) (s 3 + q) (by clear * - hs3643; omega) (by clear * - hs3643; omega)
    have l3702 := L0 (1) (s 3 + q - 1) (by clear * - hs3643; omega) (by clear * - hs3643; omega)
    have A3703 := loc2t (s 0 + q)
    have w3704 := Wc (s 0) (s 0 + q) (by ring)
    have w3705 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3641 hs3643 l3701 w3705 A3703; rcases A3703 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3706 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3707 := loc2t (s 2 + q)
  have w3708 := Wc (s 2) (s 2 + q) (by ring)
  have w3709 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs3710 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j6 j8 p1 p2 p3 p5 p6 p8 p0 g0 g1 g2 g3 g5 g6 g8 w3708 w3709 A3707; rcases A3707 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3707
  rcases hs3710 with hs3710 | hs3710 | hs3710 | hs3710 | hs3710
  ·
    have l3711 := L4 (0) (s 2 + q) (by clear * - hs3710; omega) (by clear * - hs3710; omega)
    have l3712 := L4 (0) (s 2 + q - 1) (by clear * - hs3710; omega) (by clear * - hs3710; omega)
    have A3713 := loc2t (s 0 + q)
    have w3714 := Wc (s 0) (s 0 + q) (by ring)
    have w3715 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3716 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 g1 g2 g3 w3709 hs3710 l3712 w3714 w3715 A3713; rcases A3713 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3713
    have l3717 := L4 (0) (s 0 + q) (by clear * - hs3716; omega) (by clear * - m0 m1 hs3710; omega)
    have l3718 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3716; omega) (by clear * - hs3716; omega)
    have A3719 := loc2t (s 1 + q)
    have w3720 := Wc (s 1) (s 1 + q) (by ring)
    have w3721 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3722 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs3710 hs3716; omega
    clear A3719
    have l3723 := L4 (0) (s 1 + q) (by clear * - hs3722; omega) (by clear * - hs3722; omega)
    have l3724 := L4 (0) (s 1 + q - 1) (by clear * - hs3722; omega) (by clear * - hs3722; omega)
    have A3725 := loc2t (s 3 + q)
    have w3726 := Wc (s 3) (s 3 + q) (by ring)
    have w3727 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j8 k4 p1 p2 p3 p4 p5 p6 p8 p0 g1 g2 g3 g5 g6 g8 w3709 l3712 hs3716 hs3722 w3726 w3727 A3725; rcases A3725 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3728 := L5 (0) (s 2 + q) (by clear * - hs3710; omega) (by clear * - hs3710; omega)
    have l3729 := L5 (0) (s 2 + q - 1) (by clear * - hs3710; omega) (by clear * - hs3710; omega)
    have A3730 := loc2t (s 7 + q)
    have w3731 := Wc (s 7) (s 7 + q) (by ring)
    have w3732 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j1 j2 j3 j6 j8 p1 p2 p3 p6 p7 p8 p0 g0 g1 g2 g3 g6 g8 w3708 w3709 hs3710 l3728 l3729 w3731 w3732 A3730; rcases A3730 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3733 := L6 (0) (s 2 + q) (by clear * - hs3710; omega) (by clear * - hs3710; omega)
    have l3734 := L6 (0) (s 2 + q - 1) (by clear * - hs3710; omega) (by clear * - hs3710; omega)
    have A3735 := loc2t (s 3 + q)
    have w3736 := Wc (s 3) (s 3 + q) (by ring)
    have w3737 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3738 : s 3 + q = (s 7 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j2 j4 j5 j6 j8 p2 p3 p4 p5 p6 p8 p0 g0 g2 g4 g5 g6 g8 w3708 hs3710 l3733 w3736 w3737 A3735; rcases A3735 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3735
    have l3739 := L7 (0) (s 3 + q) (by clear * - hs3738; omega) (by clear * - m7 hs3738; omega)
    have l3740 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs3710; omega) (by clear * - hs3738; omega)
    have A3741 := loc2t (s 7 + q)
    have w3742 := Wc (s 7) (s 7 + q) (by ring)
    have w3743 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m3 m4 m5 m7 m8 hlast j0 j1 j8 k1 p1 p2 p7 p8 p0 g1 g8 w3708 w3709 hs3710 l3733 l3734 hs3738 w3742 w3743 A3741; rcases A3741 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3744 := L7 (0) (s 2 + q) (by clear * - hs3710; omega) (by clear * - m7 hs3710; omega)
    have l3745 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs3710; omega) (by clear * - hs3710; omega)
    have A3746 := loc2t (s 3 + q)
    have w3747 := Wc (s 3) (s 3 + q) (by ring)
    have w3748 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3749 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j8 p1 p3 p8 p0 g0 g1 g3 g8 w3708 hs3710 l3744 w3747 A3746; rcases A3746 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3746
    have l3750 := L7 (0) (s 3 + q) (by clear * - hs3749; omega) (by clear * - hs3749; omega)
    have l3751 := L7 (0) (s 3 + q - 1) (by clear * - hs3749; omega) (by clear * - hs3749; omega)
    have A3752 := loc2t (s 7 + q)
    have w3753 := Wc (s 7) (s 7 + q) (by ring)
    have w3754 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m3 m4 m5 m6 m8 hlast j0 j1 j8 p1 p2 p7 p8 p0 g0 g1 g8 w3709 hs3710 l3745 hs3749 w3753 w3754 A3752; rcases A3752 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3755 := L0 (1) (s 2 + q) (by clear * - hs3710; omega) (by clear * - hs3710; omega)
    have l3756 := L0 (1) (s 2 + q - 1) (by clear * - hs3710; omega) (by clear * - hs3710; omega)
    have A3757 := loc2t (s 3 + q)
    have w3758 := Wc (s 3) (s 3 + q) (by ring)
    have w3759 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 w3709 hs3710 l3756 w3758 A3757; rcases A3757 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3760 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3761 := loc2t (s 0 + q)
  have w3762 := Wc (s 0) (s 0 + q) (by ring)
  have w3763 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3764 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j6 j7 j8 k1 k6 p1 p2 p3 p6 p7 p8 p0 g1 g2 g3 g7 g8 w3762 w3763 A3761; rcases A3761 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3761
  rcases hs3764 with hs3764 | hs3764 | hs3764 | hs3764 | hs3764 | hs3764 | hs3764 | hs3764
  ·
    have l3765 := L0 (0) (s 0 + q) (by clear * - hs3764; omega) (by clear * - hs3764; omega)
    have l3766 := L0 (0) (s 0 + q - 1) (by clear * - hs3764; omega) (by clear * - hs3764; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3763 l3766; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3763 l3766; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3763 l3766; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3763 l3766; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3763 l3766; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3763 l3766; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w3763 l3766; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3763 l3766; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3763 l3766; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T13
  ·
    have l3767 := L1 (0) (s 0 + q) (by clear * - hs3764; omega) (by clear * - m1 hs3764; omega)
    have l3768 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs3764; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3763 l3768; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3763 l3768; omega
    have e2 : v 2 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k5 k6 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3762 w3763 l3767 l3768; omega
    have e3 : v 3 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k5 k6 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3762 w3763 l3767 l3768; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3763 l3768; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3763 l3768; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w3763 l3768; omega
    have e7 : v 7 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k5 k6 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3762 w3763 l3767 l3768; omega
    have e8 : v 8 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k5 k6 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3762 w3763 l3767 l3768; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T13
  ·
    have l3769 := L2 (0) (s 0 + q) (by clear * - hs3764; omega) (by clear * - hs3764; omega)
    have l3770 := L2 (0) (s 0 + q - 1) (by clear * - hs3764; omega) (by clear * - hs3764; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3762 w3763 l3769 l3770; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3762 w3763 l3769 l3770; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 k1 p1 p2 g2 w3762 w3763 l3769 l3770; omega
    have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k6 p3 p4 p5 p6 p7 p8 p0 g3 g7 g8 w3762 w3763 l3769 l3770; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3762 w3763 l3769 l3770; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3762 w3763 l3769 l3770; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w3762 w3763 l3769 l3770; omega
    have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k6 p3 p4 p5 p6 p7 p8 p0 g3 g7 g8 w3762 w3763 l3769 l3770; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k6 p3 p4 p5 p6 p7 p8 p0 g3 g7 g8 w3762 w3763 l3769 l3770; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T13
  ·
    have l3771 := L4 (0) (s 0 + q) (by clear * - hs3764; omega) (by clear * - m4 hs3764; omega)
    have l3772 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3764; omega) (by clear * - hs3764; omega)
    have A3773 := loc2u (s 0 - q)
    have w3774 := Wc (s 0 - q) (s 0) (by ring)
    have w3775 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3776 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 j0 j5 j6 j8 p5 p6 p8 p0 g0 g5 g6 g8 w3762 hs3764 l3771 w3775 A3773; rcases A3773 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3773
    rcases hs3776 with hs3776 | hs3776 | hs3776
    ·
      have l3777 := L4 (-1) (s 0 - q) (by clear * - hs3776; omega) (by clear * - hs3776; omega)
      have l3778 := L4 (-1) (s 0 - q - 1) (by clear * - hs3776; omega) (by clear * - hs3776; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w3762 l3771 w3775 l3778; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3762 l3771 w3775 l3778; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3762 w3763 l3771 l3772 w3775 l3778; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3762 w3763 l3771 l3772 w3775 l3778; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3762 l3771 w3775 l3778; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3762 l3771 w3775 l3778; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w3762 l3771 w3775 l3778; omega
      have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k6 p5 p6 p7 p8 p0 g7 g8 w3762 l3771 w3775 l3778; omega
      have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k6 p5 p6 p7 p8 p0 g7 g8 w3762 l3771 w3775 l3778; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T13
    ·
      have l3779 := L5 (-1) (s 0 - q) (by clear * - hs3776; omega) (by clear * - m5 hs3776; omega)
      have l3780 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs3776; omega) (by clear * - hs3776; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w3762 l3771 w3775 l3780; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3762 l3771 w3775 l3780; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3762 w3763 l3771 l3772 w3775 l3780; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3762 w3763 l3771 l3772 w3775 l3780; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3762 l3771 w3775 l3780; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3762 l3771 w3775 l3780; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w3762 l3771 w3775 l3780; omega
      have e7 : v 7 = 1 := by clear * - j0 j6 j7 j8 k6 p6 p7 p8 p0 g7 g8 w3762 l3771 w3774 w3775 l3779 l3780; omega
      have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k6 p6 p7 p8 p0 g7 g8 w3762 l3771 w3774 w3775 l3779 l3780; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T13
    ·
      have l3781 := L8 (-1) (s 0 - q) (by clear * - hs3776; omega) (by clear * - hs3776; omega)
      have l3782 := L8 (-1) (s 0 - q - 1) (by clear * - hs3776; omega) (by clear * - hs3776; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w3774 l3781; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w3774 l3781; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w3763 l3772 w3774 l3781; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w3763 l3772 w3774 l3781; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w3774 l3781; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w3774 l3781; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w3774 l3781; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3774 l3781; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3774 l3781; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T13
  ·
    have l3783 := L4 (0) (s 0 + q) (by clear * - hs3764; omega) (by clear * - hs3764; omega)
    have l3784 := L4 (0) (s 0 + q - 1) (by clear * - hs3764; omega) (by clear * - hs3764; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3762 w3763 l3783 l3784; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3762 w3763 l3783 l3784; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k4 p1 p2 p3 p4 g2 g3 w3762 w3763 l3783 l3784; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k4 p1 p2 p3 p4 g2 g3 w3762 w3763 l3783 l3784; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3762 w3763 l3783 l3784; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3762 w3763 l3783 l3784; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w3762 w3763 l3783 l3784; omega
    have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k6 p5 p6 p7 p8 p0 g7 g8 w3762 w3763 l3783 l3784; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k6 p5 p6 p7 p8 p0 g7 g8 w3762 w3763 l3783 l3784; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T13
  ·
    have l3785 := L5 (0) (s 0 + q) (by clear * - hs3764; omega) (by clear * - m5 hs3764; omega)
    have l3786 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3764; omega) (by clear * - hs3764; omega)
    have A3787 := loc2t (s 4 + q)
    have w3788 := Wc (s 4) (s 4 + q) (by ring)
    have w3789 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3790 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j4 j5 j6 j8 p5 p6 p8 p0 g4 g5 g6 g8 w3763 hs3764 l3786 w3789 A3787; rcases A3787 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3787
    have l3791 := L8 (0) (s 4 + q) (by clear * - hs3790; omega) (by clear * - hs3790; omega)
    have l3792 := L8 (0) (s 4 + q - 1) (by clear * - hs3790; omega) (by clear * - hs3790; omega)
    have A3793 := loc2t (s 5 + q)
    have w3794 := Wc (s 5) (s 5 + q) (by ring)
    have w3795 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j4 j5 p5 g4 g5 hs3764 w3789 hs3790 l3792 w3794 A3793; rcases A3793 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3796 := L6 (0) (s 0 + q) (by clear * - hs3764; omega) (by clear * - m6 hs3764; omega)
    have l3797 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3764; omega) (by clear * - hs3764; omega)
    have A3798 := loc2t (s 1 + q)
    have w3799 := Wc (s 1) (s 1 + q) (by ring)
    have w3800 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3801 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j7 j8 p1 p7 p8 g1 g7 g8 w3762 hs3764 l3796 w3799 A3798; rcases A3798 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3798
    have l3802 := L6 (0) (s 1 + q) (by clear * - hs3801; omega) (by clear * - hs3801; omega)
    have l3803 := L6 (0) (s 1 + q - 1) (by clear * - hs3801; omega) (by clear * - hs3801; omega)
    have A3804 := loc2t (s 3 + q)
    have w3805 := Wc (s 3) (s 3 + q) (by ring)
    have w3806 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j4 j5 j7 j8 p4 p5 p7 p8 p0 g4 g5 g7 g8 w3763 hs3764 l3797 hs3801 w3805 A3804; rcases A3804 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3807 := L8 (0) (s 0 + q) (by clear * - hs3764; omega) (by clear * - hs3764; omega)
    have l3808 := L8 (0) (s 0 + q - 1) (by clear * - hs3764; omega) (by clear * - hs3764; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w3762 l3807; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w3762 l3807; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3762 l3807; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3762 l3807; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w3762 l3807; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w3762 l3807; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w3762 l3807; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3762 l3807; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g7 g8 w3762 l3807; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T13
theorem sub3809 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3810 := loc2t (s 2 + q)
  have w3811 := Wc (s 2) (s 2 + q) (by ring)
  have w3812 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs3813 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j7 j8 p1 p2 p3 p5 p7 p8 p0 g0 g1 g2 g3 g5 g7 g8 w3811 w3812 A3810; rcases A3810 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3810
  rcases hs3813 with hs3813 | hs3813 | hs3813 | hs3813
  ·
    have l3814 := L4 (0) (s 2 + q) (by clear * - hs3813; omega) (by clear * - hs3813; omega)
    have l3815 := L4 (0) (s 2 + q - 1) (by clear * - hs3813; omega) (by clear * - hs3813; omega)
    have A3816 := loc2t (s 0 + q)
    have w3817 := Wc (s 0) (s 0 + q) (by ring)
    have w3818 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3819 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 g1 g2 g3 w3812 hs3813 l3815 w3817 w3818 A3816; rcases A3816 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3816
    have l3820 := L4 (0) (s 0 + q) (by clear * - hs3819; omega) (by clear * - m0 m1 hs3813; omega)
    have l3821 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3819; omega) (by clear * - hs3819; omega)
    have A3822 := loc2t (s 1 + q)
    have w3823 := Wc (s 1) (s 1 + q) (by ring)
    have w3824 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3825 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs3813 hs3819; omega
    clear A3822
    have l3826 := L4 (0) (s 1 + q) (by clear * - hs3825; omega) (by clear * - hs3825; omega)
    have l3827 := L4 (0) (s 1 + q - 1) (by clear * - hs3825; omega) (by clear * - hs3825; omega)
    have A3828 := loc2t (s 3 + q)
    have w3829 := Wc (s 3) (s 3 + q) (by ring)
    have w3830 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m5 m6 m7 j0 j1 j2 j3 j4 j5 j7 j8 k4 p1 p2 p3 p4 p5 p7 p8 p0 g1 g2 g3 g5 g7 g8 w3812 hs3813 l3815 hs3819 w3829 w3830 A3828; rcases A3828 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3831 := L5 (0) (s 2 + q) (by clear * - hs3813; omega) (by clear * - hs3813; omega)
    have l3832 := L5 (0) (s 2 + q - 1) (by clear * - hs3813; omega) (by clear * - hs3813; omega)
    have A3833 := loc2t (s 6 + q)
    have w3834 := Wc (s 6) (s 6 + q) (by ring)
    have w3835 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3836 : s 6 + q = (s 3 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j1 j5 j7 j8 k5 p1 p2 p5 p6 p7 p8 p0 g0 g1 g7 g8 w3811 w3812 hs3813 l3831 l3832 w3834 w3835 A3833; rcases A3833 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3833
    have l3837 := L3 (1) (s 6 + q) (by clear * - hs3836; omega) (by clear * - m3 hs3836; omega)
    have l3838 := L2 (1) (s 6 + q - 1) (by clear * - m2 hs3836; omega) (by clear * - hs3836; omega)
    have A3839 := loc2t (s 0 + q)
    have w3840 := Wc (s 0) (s 0 + q) (by ring)
    have w3841 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3842 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m6 m7 m8 hlast j0 j1 j4 j5 j7 j8 k4 k5 p1 p2 p4 p5 p7 p8 p0 g1 g7 g8 w3812 l3832 w3834 hs3836 l3837 w3840 w3841 A3839; rcases A3839 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3839
    have l3843 := L5 (0) (s 0 + q) (by clear * - hs3842; omega) (by clear * - hq1 m0 m1 m2 hs3836; omega)
    have l3844 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3842; omega) (by clear * - hs3842; omega)
    have A3845 := loc2t (s 1 + q)
    have w3846 := Wc (s 1) (s 1 + q) (by ring)
    have w3847 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3848 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 hs3836 hs3842; omega
    clear A3845
    have l3849 := L5 (0) (s 1 + q) (by clear * - hs3848; omega) (by clear * - hs3848; omega)
    have l3850 := L5 (0) (s 1 + q - 1) (by clear * - hs3848; omega) (by clear * - hs3848; omega)
    have A3851 := loc2t (s 3 + q)
    have w3852 := Wc (s 3) (s 3 + q) (by ring)
    have w3853 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m4 m6 m7 m8 hlast j0 j1 j4 j5 j7 j8 k4 k5 p1 p2 p4 p5 p7 p8 p0 g1 g7 g8 w3812 l3832 w3834 hs3836 l3837 hs3848 w3852 A3851; rcases A3851 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3854 := L6 (0) (s 2 + q) (by clear * - hs3813; omega) (by clear * - m6 hs3813; omega)
    have l3855 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs3813; omega) (by clear * - hs3813; omega)
    have A3856 := loc2t (s 0 + q)
    have w3857 := Wc (s 0) (s 0 + q) (by ring)
    have w3858 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3859 : s 0 + q = (s 5 + 0 * K) := by clear * - hA m0 m1 m6 m7 m8 hlast j0 j1 j3 j4 j5 j7 j8 k4 k5 p1 p2 p3 p4 p5 p7 p8 p0 g1 g3 g7 g8 w3811 w3812 hs3813 l3854 l3855 w3857 w3858 A3856; rcases A3856 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3856
    have l3860 := L5 (0) (s 0 + q) (by clear * - hs3859; omega) (by clear * - m0 m1 hs3813; omega)
    have l3861 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3859; omega) (by clear * - hs3859; omega)
    have A3862 := loc2t (s 1 + q)
    have w3863 := Wc (s 1) (s 1 + q) (by ring)
    have w3864 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3865 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs3813 hs3859; omega
    clear A3862
    have l3866 := L5 (0) (s 1 + q) (by clear * - hs3865; omega) (by clear * - hs3865; omega)
    have l3867 := L5 (0) (s 1 + q - 1) (by clear * - hs3865; omega) (by clear * - hs3865; omega)
    have A3868 := loc2t (s 3 + q)
    have w3869 := Wc (s 3) (s 3 + q) (by ring)
    have w3870 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3871 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 j0 j1 j3 j4 j5 j7 j8 k4 k5 p1 p2 p3 p4 p5 p7 p8 p0 g1 g3 g7 g8 w3811 w3812 l3854 l3855 hs3859 hs3865 w3869 w3870 A3868; rcases A3868 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3868
    have l3872 := L6 (0) (s 3 + q) (by clear * - hs3871; omega) (by clear * - hs3871; omega)
    have l3873 := L6 (0) (s 3 + q - 1) (by clear * - hs3871; omega) (by clear * - hs3871; omega)
    have A3874 := loc2t (s 4 + q)
    have w3875 := Wc (s 4) (s 4 + q) (by ring)
    have w3876 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - m0 m3 m4 m7 m8 hlast j0 j1 j3 j5 j7 j8 k5 p1 p2 p3 p4 p5 p7 p8 p0 g1 g3 g7 g8 w3811 w3812 l3854 l3855 hs3865 hs3871 w3875 w3876 A3874; rcases A3874 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3877 := L0 (1) (s 2 + q) (by clear * - hs3813; omega) (by clear * - hs3813; omega)
    have l3878 := L0 (1) (s 2 + q - 1) (by clear * - hs3813; omega) (by clear * - hs3813; omega)
    have A3879 := loc2t (s 3 + q)
    have w3880 := Wc (s 3) (s 3 + q) (by ring)
    have w3881 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 w3812 hs3813 l3878 w3880 A3879; rcases A3879 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3882 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3883 := loc2t (s 0 + q)
  have w3884 := Wc (s 0) (s 0 + q) (by ring)
  have w3885 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3886 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3884 w3885 A3883; rcases A3883 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3883
  rcases hs3886 with hs3886 | hs3886 | hs3886 | hs3886 | hs3886 | hs3886 | hs3886 | hs3886 | hs3886
  ·
    have l3887 := L0 (0) (s 0 + q) (by clear * - hs3886; omega) (by clear * - hs3886; omega)
    have l3888 := L0 (0) (s 0 + q - 1) (by clear * - hs3886; omega) (by clear * - hs3886; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3885 l3888; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3885 l3888; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3885 l3888; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3885 l3888; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3885 l3888; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3885 l3888; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3885 l3888; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3885 l3888; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3885 l3888; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
  ·
    have l3889 := L1 (0) (s 0 + q) (by clear * - hs3886; omega) (by clear * - m1 hs3886; omega)
    have l3890 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs3886; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3885 l3890; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3885 l3890; omega
    have e2 : v 2 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k5 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3884 w3885 l3889 l3890; omega
    have e3 : v 3 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k5 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3884 w3885 l3889 l3890; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3885 l3890; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3885 l3890; omega
    have e6 : v 6 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k5 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3884 w3885 l3889 l3890; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3885 l3890; omega
    have e8 : v 8 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k5 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3884 w3885 l3889 l3890; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
  ·
    have l3891 := L2 (0) (s 0 + q) (by clear * - hs3886; omega) (by clear * - hs3886; omega)
    have l3892 := L2 (0) (s 0 + q - 1) (by clear * - hs3886; omega) (by clear * - hs3886; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3884 w3885 l3891 l3892; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3884 w3885 l3891 l3892; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 k1 p1 p2 g2 w3884 w3885 l3891 l3892; omega
    have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p0 g3 g6 g8 w3884 w3885 l3891 l3892; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3884 w3885 l3891 l3892; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3884 w3885 l3891 l3892; omega
    have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p0 g3 g6 g8 w3884 w3885 l3891 l3892; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3884 w3885 l3891 l3892; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p0 g3 g6 g8 w3884 w3885 l3891 l3892; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
  ·
    have l3893 := L4 (0) (s 0 + q) (by clear * - hs3886; omega) (by clear * - m4 hs3886; omega)
    have l3894 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3886; omega) (by clear * - hs3886; omega)
    have A3895 := loc2u (s 0 - q)
    have w3896 := Wc (s 0 - q) (s 0) (by ring)
    have w3897 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3898 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j5 j8 p5 p8 p0 g0 g5 g8 w3884 hs3886 l3893 w3897 A3895; rcases A3895 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3895
    rcases hs3898 with hs3898 | hs3898 | hs3898 | hs3898 | hs3898
    ·
      have l3899 := L4 (-1) (s 0 - q) (by clear * - hs3898; omega) (by clear * - hs3898; omega)
      have l3900 := L4 (-1) (s 0 - q - 1) (by clear * - hs3898; omega) (by clear * - hs3898; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w3884 l3893 w3897 l3900; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3884 l3893 w3897 l3900; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3884 w3885 l3893 l3894 w3897 l3900; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3884 w3885 l3893 l3894 w3897 l3900; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3884 l3893 w3897 l3900; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3884 l3893 w3897 l3900; omega
      have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w3884 l3893 w3897 l3900; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3884 l3893 w3897 l3900; omega
      have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w3884 l3893 w3897 l3900; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
    ·
      have l3901 := L5 (-1) (s 0 - q) (by clear * - hs3898; omega) (by clear * - m5 hs3898; omega)
      have l3902 := L4 (-1) (s 0 - q - 1) (by clear * - hq1 hs3886; omega) (by clear * - hs3898; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w3884 l3893 w3897 l3902; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3884 l3893 w3897 l3902; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3884 w3885 l3893 l3894 w3897 l3902; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3884 w3885 l3893 l3894 w3897 l3902; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3884 l3893 w3897 l3902; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3884 l3893 w3897 l3902; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w3884 l3893 w3896 w3897 l3901 l3902; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3884 l3893 w3897 l3902; omega
      have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w3884 l3893 w3896 w3897 l3901 l3902; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
    ·
      have l3903 := L6 (-1) (s 0 - q) (by clear * - hs3898; omega) (by clear * - hs3898; omega)
      have l3904 := L6 (-1) (s 0 - q - 1) (by clear * - hs3898; omega) (by clear * - hs3898; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w3896 w3897 l3903 l3904; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3896 w3897 l3903 l3904; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3885 l3894 w3896 w3897 l3903 l3904; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3885 l3894 w3896 w3897 l3903 l3904; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3896 w3897 l3903 l3904; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3896 w3897 l3903 l3904; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k5 p1 p2 p3 p4 p5 p6 g2 g3 g6 w3896 w3897 l3903 l3904; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3896 w3897 l3903 l3904; omega
      have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w3896 w3897 l3903 l3904; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
    ·
      have l3905 := L7 (-1) (s 0 - q) (by clear * - hs3898; omega) (by clear * - m7 hs3898; omega)
      have l3906 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3898; omega) (by clear * - hs3898; omega)
      have A3907 := loc2t (s 4 + q)
      have w3908 := Wc (s 4) (s 4 + q) (by ring)
      have w3909 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3910 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j8 k1 p1 p2 p3 p4 p8 p0 g2 g3 g8 w3884 hs3886 l3893 hs3898 w3908 w3909 A3907; rcases A3907 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3907
      rcases hs3910 with hs3910 | hs3910
      ·
        have l3911 := L7 (0) (s 4 + q) (by clear * - hs3910; omega) (by clear * - hs3910; omega)
        have l3912 := L7 (0) (s 4 + q - 1) (by clear * - hs3910; omega) (by clear * - hs3910; omega)
        have A3913 := loc2t (s 2 + q)
        have w3914 := Wc (s 2) (s 2 + q) (by ring)
        have w3915 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
        have hs3916 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j2 j3 j7 p3 p4 p7 g2 g3 g7 hs3898 w3908 w3909 hs3910 l3911 l3912 w3914 w3915 A3913; rcases A3913 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A3913
        have l3917 := L5 (0) (s 2 + q) (by clear * - hs3916; omega) (by clear * - hs3916; omega)
        have l3918 := L5 (0) (s 2 + q - 1) (by clear * - hs3916; omega) (by clear * - hs3916; omega)
        have A3919 := loc2t (s 5 + q)
        have w3920 := Wc (s 5) (s 5 + q) (by ring)
        have w3921 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        exfalso; (clear * - hA m0 m1 m4 m6 j2 j3 j8 p3 p4 p8 g2 g3 g8 hs3886 hs3898 w3909 l3912 w3915 hs3916 l3918 w3920 A3919; rcases A3919 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
      ·
        have l3922 := L8 (0) (s 4 + q) (by clear * - hs3910; omega) (by clear * - hs3910; omega)
        have l3923 := L8 (0) (s 4 + q - 1) (by clear * - hs3910; omega) (by clear * - hs3910; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w3884 l3893 w3908 l3922; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w3884 l3893 w3908 l3922; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w3884 w3885 l3893 l3894 w3908 l3922; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w3884 w3885 l3893 l3894 w3908 l3922; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w3884 l3893 w3908 l3922; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w3884 l3893 w3908 l3922; omega
        have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w3884 l3893 w3908 l3922; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w3884 l3893 w3908 l3922; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w3884 l3893 w3896 l3905 w3908 l3922; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
    ·
      have l3924 := L8 (-1) (s 0 - q) (by clear * - hs3898; omega) (by clear * - hs3898; omega)
      have l3925 := L8 (-1) (s 0 - q - 1) (by clear * - hs3898; omega) (by clear * - hs3898; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w3896 l3924; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w3896 l3924; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w3885 l3894 w3896 l3924; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w3885 l3894 w3896 l3924; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w3896 l3924; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w3896 l3924; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3896 l3924; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w3896 l3924; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3896 l3924; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
  ·
    have l3926 := L4 (0) (s 0 + q) (by clear * - hs3886; omega) (by clear * - hs3886; omega)
    have l3927 := L4 (0) (s 0 + q - 1) (by clear * - hs3886; omega) (by clear * - hs3886; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3884 w3885 l3926 l3927; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3884 w3885 l3926 l3927; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k4 p1 p2 p3 p4 g2 g3 w3884 w3885 l3926 l3927; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k4 p1 p2 p3 p4 g2 g3 w3884 w3885 l3926 l3927; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3884 w3885 l3926 l3927; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3884 w3885 l3926 l3927; omega
    have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w3884 w3885 l3926 l3927; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3884 w3885 l3926 l3927; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w3884 w3885 l3926 l3927; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
  ·
    have l3928 := L5 (0) (s 0 + q) (by clear * - hs3886; omega) (by clear * - m5 hs3886; omega)
    have l3929 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3886; omega) (by clear * - hs3886; omega)
    have A3930 := loc2u (s 0 - q)
    have w3931 := Wc (s 0 - q) (s 0) (by ring)
    have w3932 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3933 : ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w3884 hs3886 l3928 w3932 A3930; rcases A3930 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3930
    rcases hs3933 with hs3933 | hs3933 | hs3933
    ·
      have l3934 := L6 (-1) (s 0 - q) (by clear * - hs3933; omega) (by clear * - hs3933; omega)
      have l3935 := L6 (-1) (s 0 - q - 1) (by clear * - hs3933; omega) (by clear * - hs3933; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w3931 w3932 l3934 l3935; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3931 w3932 l3934 l3935; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k5 p1 p2 p3 p4 p5 p6 g2 g3 g6 w3931 w3932 l3934 l3935; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k5 p1 p2 p3 p4 p5 p6 g2 g3 g6 w3931 w3932 l3934 l3935; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3931 w3932 l3934 l3935; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3931 w3932 l3934 l3935; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 g6 w3884 l3928 w3931 l3934; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3931 w3932 l3934 l3935; omega
      have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w3931 w3932 l3934 l3935; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
    ·
      have l3936 := L7 (-1) (s 0 - q) (by clear * - hs3933; omega) (by clear * - m7 hs3933; omega)
      have l3937 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs3933; omega) (by clear * - hs3933; omega)
      have A3938 := loc2t (s 5 + q)
      have w3939 := Wc (s 5) (s 5 + q) (by ring)
      have w3940 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3941 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w3884 hs3886 l3928 hs3933 w3939 A3938; rcases A3938 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3938
      have l3942 := L7 (0) (s 5 + q) (by clear * - hs3941; omega) (by clear * - hs3941; omega)
      have l3943 := L7 (0) (s 5 + q - 1) (by clear * - hs3941; omega) (by clear * - hs3941; omega)
      have A3944 := loc2t (s 1 + q)
      have w3945 := Wc (s 1) (s 1 + q) (by ring)
      have w3946 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs3947 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 j0 j1 j5 j6 k5 p1 p5 p6 g1 g6 w3885 hs3886 l3929 hs3933 hs3941 w3945 A3944; rcases A3944 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3944
      rcases hs3947 with hs3947 | hs3947 | hs3947
      ·
        have l3948 := L5 (0) (s 1 + q) (by clear * - hs3947; omega) (by clear * - hs3947; omega)
        have l3949 := L5 (0) (s 1 + q - 1) (by clear * - hs3947; omega) (by clear * - hs3947; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p5 g0 g1 w3885 l3929 w3939 w3940 l3942 l3943 w3945 l3948; omega
        have e1 : v 1 = -1 := by clear * - j1 p1 g1 w3884 l3928 w3945 l3948; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 p5 g1 g2 g3 w3885 l3929 w3939 w3940 l3942 l3943 w3945 l3948; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 p5 g1 g2 g3 w3885 l3929 w3939 w3940 l3942 l3943 w3945 l3948; omega
        have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p5 g1 g4 w3885 l3929 w3939 w3940 l3942 l3943 w3945 l3948; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p5 g1 g5 w3885 l3929 w3939 w3940 l3942 l3943 w3945 l3948; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j6 j7 k7 p1 p5 p6 p7 g1 g6 w3885 l3929 w3939 w3940 l3942 l3943 w3945 l3948; omega
        have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p5 g1 g7 w3885 l3929 w3939 w3940 l3942 l3943 w3945 l3948; omega
        have e8 : v 8 = 1 := by clear * - j8 p5 p8 p0 g8 w3885 l3929 w3940 l3943; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
      ·
        have l3950 := L7 (0) (s 1 + q) (by clear * - hs3947; omega) (by clear * - m1 m2 m3 m4 hs3941; omega)
        have l3951 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs3947; omega) (by clear * - hs3947; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w3932 l3937 w3946 l3951; omega
        have e1 : v 1 = -1 := by clear * - j0 k1 p1 g1 w3932 l3937 w3946 l3951; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 p5 g1 g2 g3 w3885 l3929 w3940 l3943 w3945 l3950; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 p5 g1 g2 g3 w3885 l3929 w3940 l3943 w3945 l3950; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p1 g4 w3932 l3937 w3946 l3951; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w3932 l3937 w3946 l3951; omega
        have e6 : v 6 = 1 := by clear * - j6 p1 p6 g6 w3884 l3928 w3946 l3951; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w3932 l3937 w3946 l3951; omega
        have e8 : v 8 = 1 := by clear * - j8 p5 p8 p0 g8 w3885 l3929 w3940 l3943; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
      ·
        have l3952 := L7 (0) (s 1 + q) (by clear * - hs3947; omega) (by clear * - hs3947; omega)
        have l3953 := L7 (0) (s 1 + q - 1) (by clear * - hs3947; omega) (by clear * - hs3947; omega)
        have e0 : v 0 = -1 := by clear * - j0 j1 p1 p5 g0 g1 w3885 l3929 w3940 l3943 w3945 l3952; omega
        have e1 : v 1 = -1 := by clear * - j0 j1 k1 p1 p5 g1 w3885 l3929 w3940 l3943 w3945 l3952; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 p5 g1 g2 g3 w3885 l3929 w3940 l3943 w3945 l3952; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 p5 g1 g2 g3 w3885 l3929 w3940 l3943 w3945 l3952; omega
        have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p5 g1 g4 w3885 l3929 w3940 l3943 w3945 l3952; omega
        have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p5 g1 g5 w3885 l3929 w3940 l3943 w3945 l3952; omega
        have e6 : v 6 = 1 := by clear * - j0 j1 j6 j7 k7 p1 p5 p6 p7 g1 g6 w3884 w3885 l3928 l3929 w3940 l3943 w3945 l3952; omega
        have e7 : v 7 = -1 := by clear * - j0 j1 k7 p1 p5 g1 g7 w3885 l3929 w3940 l3943 w3945 l3952; omega
        have e8 : v 8 = 1 := by clear * - j8 p5 p8 p0 g8 w3885 l3929 w3940 l3943; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
    ·
      have l3954 := L8 (-1) (s 0 - q) (by clear * - hs3933; omega) (by clear * - hs3933; omega)
      have l3955 := L8 (-1) (s 0 - q - 1) (by clear * - hs3933; omega) (by clear * - hs3933; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w3931 l3954; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w3931 l3954; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3931 l3954; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3931 l3954; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w3931 l3954; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w3931 l3954; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w3884 l3928 w3931 l3954; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w3931 l3954; omega
      have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w3884 l3928 w3931 l3954; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
  ·
    have l3956 := L6 (0) (s 0 + q) (by clear * - hs3886; omega) (by clear * - hs3886; omega)
    have l3957 := L6 (0) (s 0 + q - 1) (by clear * - hs3886; omega) (by clear * - hs3886; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3884 w3885 l3956 l3957; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3884 w3885 l3956 l3957; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k5 p1 p2 p3 p4 p5 p6 g2 g3 g6 w3884 w3885 l3956 l3957; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k5 p1 p2 p3 p4 p5 p6 g2 g3 g6 w3884 w3885 l3956 l3957; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3884 w3885 l3956 l3957; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3884 w3885 l3956 l3957; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k5 p1 p2 p3 p4 p5 p6 g2 g3 g6 w3884 w3885 l3956 l3957; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3884 w3885 l3956 l3957; omega
    have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w3884 w3885 l3956 l3957; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
  ·
    have l3958 := L7 (0) (s 0 + q) (by clear * - hs3886; omega) (by clear * - m7 hs3886; omega)
    have l3959 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3886; omega) (by clear * - hs3886; omega)
    have A3960 := loc2t (s 1 + q)
    have w3961 := Wc (s 1) (s 1 + q) (by ring)
    have w3962 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3963 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 p1 p0 g0 g1 hs3886 w3961 A3960; rcases A3960 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3960
    have l3964 := L7 (0) (s 1 + q) (by clear * - hs3963; omega) (by clear * - hs3963; omega)
    have l3965 := L7 (0) (s 1 + q - 1) (by clear * - hs3963; omega) (by clear * - hs3963; omega)
    have A3966 := loc2t (s 4 + q)
    have w3967 := Wc (s 4) (s 4 + q) (by ring)
    have w3968 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3969 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j2 j3 p2 p3 p4 g2 g3 hs3886 w3961 hs3963 l3964 w3968 A3966; rcases A3966 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3966
    have l3970 := L8 (0) (s 4 + q) (by clear * - hs3969; omega) (by clear * - hs3969; omega)
    have l3971 := L8 (0) (s 4 + q - 1) (by clear * - hs3969; omega) (by clear * - hs3969; omega)
    have A3972 := loc2t (s 5 + q)
    have w3973 := Wc (s 5) (s 5 + q) (by ring)
    have w3974 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j4 j5 p5 g4 g5 hs3886 hs3963 w3968 hs3969 l3971 w3973 A3972; rcases A3972 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3975 := L8 (0) (s 0 + q) (by clear * - hs3886; omega) (by clear * - hs3886; omega)
    have l3976 := L8 (0) (s 0 + q - 1) (by clear * - hs3886; omega) (by clear * - hs3886; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w3884 l3975; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w3884 l3975; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3884 l3975; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3884 l3975; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w3884 l3975; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w3884 l3975; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3884 l3975; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w3884 l3975; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g8 w3884 l3975; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T14
theorem sub3977 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A3978 := loc2t (s 0 + q)
  have w3979 := Wc (s 0) (s 0 + q) (by ring)
  have w3980 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3981 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j6 j7 j8 k1 k8 p1 p2 p3 p6 p7 p8 p0 g1 g2 g3 g6 g7 g8 w3979 w3980 A3978; rcases A3978 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3978
  rcases hs3981 with hs3981 | hs3981 | hs3981 | hs3981 | hs3981 | hs3981 | hs3981 | hs3981 | hs3981
  ·
    have l3982 := L0 (0) (s 0 + q) (by clear * - hs3981; omega) (by clear * - hs3981; omega)
    have l3983 := L0 (0) (s 0 + q - 1) (by clear * - hs3981; omega) (by clear * - hs3981; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3980 l3983; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3980 l3983; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3980 l3983; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3980 l3983; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3980 l3983; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3980 l3983; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3980 l3983; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3980 l3983; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w3980 l3983; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T15
  ·
    have l3984 := L1 (0) (s 0 + q) (by clear * - hs3981; omega) (by clear * - m1 hs3981; omega)
    have l3985 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs3981; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3980 l3985; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3980 l3985; omega
    have e2 : v 2 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k5 k8 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3979 w3980 l3984 l3985; omega
    have e3 : v 3 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k5 k8 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3979 w3980 l3984 l3985; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3980 l3985; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3980 l3985; omega
    have e6 : v 6 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k5 k8 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3979 w3980 l3984 l3985; omega
    have e7 : v 7 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k5 k8 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3979 w3980 l3984 l3985; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w3980 l3985; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T15
  ·
    have l3986 := L2 (0) (s 0 + q) (by clear * - hs3981; omega) (by clear * - hs3981; omega)
    have l3987 := L2 (0) (s 0 + q - 1) (by clear * - hs3981; omega) (by clear * - hs3981; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3979 w3980 l3986 l3987; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3979 w3980 l3986 l3987; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 k1 p1 p2 g2 w3979 w3980 l3986 l3987; omega
    have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k8 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 w3979 w3980 l3986 l3987; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3979 w3980 l3986 l3987; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3979 w3980 l3986 l3987; omega
    have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k8 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 w3979 w3980 l3986 l3987; omega
    have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k8 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 w3979 w3980 l3986 l3987; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w3979 w3980 l3986 l3987; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T15
  ·
    have l3988 := L4 (0) (s 0 + q) (by clear * - hs3981; omega) (by clear * - m4 hs3981; omega)
    have l3989 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3981; omega) (by clear * - hs3981; omega)
    have A3990 := loc2u (s 0 - q)
    have w3991 := Wc (s 0 - q) (s 0) (by ring)
    have w3992 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3993 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j5 j8 p5 p8 p0 g0 g5 g8 w3979 hs3981 l3988 w3991 w3992 A3990; rcases A3990 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3990
    rcases hs3993 with hs3993 | hs3993 | hs3993 | hs3993 | hs3993
    ·
      have l3994 := L4 (-1) (s 0 - q) (by clear * - hs3993; omega) (by clear * - hs3993; omega)
      have l3995 := L4 (-1) (s 0 - q - 1) (by clear * - hs3993; omega) (by clear * - hs3993; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w3979 l3988 w3992 l3995; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3979 l3988 w3992 l3995; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3979 w3980 l3988 l3989 w3992 l3995; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3979 w3980 l3988 l3989 w3992 l3995; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3979 l3988 w3992 l3995; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3979 l3988 w3992 l3995; omega
      have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w3979 l3988 w3992 l3995; omega
      have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w3979 l3988 w3992 l3995; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w3979 l3988 w3992 l3995; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T15
    ·
      have l3996 := L5 (-1) (s 0 - q) (by clear * - hs3993; omega) (by clear * - m5 hs3993; omega)
      have l3997 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs3993; omega) (by clear * - hs3993; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w3979 l3988 w3992 l3997; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3979 l3988 w3992 l3997; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3979 w3980 l3988 l3989 w3992 l3997; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3979 w3980 l3988 l3989 w3992 l3997; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3979 l3988 w3992 l3997; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3979 l3988 w3992 l3997; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 k8 p6 p7 p8 p0 g6 g7 w3979 l3988 w3991 w3992 l3996 l3997; omega
      have e7 : v 7 = 1 := by clear * - j0 j6 j7 j8 k8 p6 p7 p8 p0 g6 g7 w3979 l3988 w3991 w3992 l3996 l3997; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w3979 l3988 w3992 l3997; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T15
    ·
      have l3998 := L6 (-1) (s 0 - q) (by clear * - hs3993; omega) (by clear * - hs3993; omega)
      have l3999 := L6 (-1) (s 0 - q - 1) (by clear * - hs3993; omega) (by clear * - hs3993; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w3991 w3992 l3998 l3999; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3991 w3992 l3998 l3999; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3980 l3989 w3991 w3992 l3998 l3999; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w3980 l3989 w3991 w3992 l3998 l3999; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3991 w3992 l3998 l3999; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3991 w3992 l3998 l3999; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k5 p1 p2 p3 p4 p5 p6 g2 g3 g6 w3991 w3992 l3998 l3999; omega
      have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w3991 w3992 l3998 l3999; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w3991 w3992 l3998 l3999; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T15
    ·
      have l4000 := L8 (-1) (s 0 - q) (by clear * - hs3993; omega) (by clear * - hq1 hq2; omega)
      have l4001 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs3993; omega) (by clear * - hs3993; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w3991 l4000; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w3991 l4000; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w3980 l3989 w3991 l4000; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w3980 l3989 w3991 l4000; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w3991 l4000; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w3991 l4000; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g6 g7 w3991 w3992 l4000 l4001; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g6 g7 w3991 w3992 l4000 l4001; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w3991 l4000; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T15
    ·
      have l4002 := L8 (-1) (s 0 - q) (by clear * - hs3993; omega) (by clear * - hs3993; omega)
      have l4003 := L8 (-1) (s 0 - q - 1) (by clear * - hs3993; omega) (by clear * - hs3993; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w3991 l4002; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w3991 l4002; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w3980 l3989 w3991 l4002; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w3980 l3989 w3991 l4002; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w3991 l4002; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w3991 l4002; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3991 l4002; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3991 l4002; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w3991 l4002; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T15
  ·
    have l4004 := L4 (0) (s 0 + q) (by clear * - hs3981; omega) (by clear * - hs3981; omega)
    have l4005 := L4 (0) (s 0 + q - 1) (by clear * - hs3981; omega) (by clear * - hs3981; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3979 w3980 l4004 l4005; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3979 w3980 l4004 l4005; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k4 p1 p2 p3 p4 g2 g3 w3979 w3980 l4004 l4005; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k4 p1 p2 p3 p4 g2 g3 w3979 w3980 l4004 l4005; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3979 w3980 l4004 l4005; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3979 w3980 l4004 l4005; omega
    have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w3979 w3980 l4004 l4005; omega
    have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w3979 w3980 l4004 l4005; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w3979 w3980 l4004 l4005; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T15
  ·
    have l4006 := L5 (0) (s 0 + q) (by clear * - hs3981; omega) (by clear * - m5 hs3981; omega)
    have l4007 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3981; omega) (by clear * - hs3981; omega)
    have A4008 := loc2t (s 1 + q)
    have w4009 := Wc (s 1) (s 1 + q) (by ring)
    have w4010 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4011 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j6 j7 p1 p6 p7 p0 g0 g1 g6 g7 w3979 hs3981 l4006 w4009 A4008; rcases A4008 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4008
    have l4012 := L5 (0) (s 1 + q) (by clear * - hs4011; omega) (by clear * - hs4011; omega)
    have l4013 := L5 (0) (s 1 + q - 1) (by clear * - hs4011; omega) (by clear * - hs4011; omega)
    have A4014 := loc2t (s 5 + q)
    have w4015 := Wc (s 5) (s 5 + q) (by ring)
    have w4016 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4017 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m6 m7 j0 j1 j6 j8 p1 p6 p8 p0 g0 g1 g6 g8 hs3981 w4009 hs4011 l4012 w4015 A4014; rcases A4014 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4014
    have l4018 := L5 (0) (s 5 + q) (by clear * - hs4017; omega) (by clear * - hs4017; omega)
    have l4019 := L5 (0) (s 5 + q - 1) (by clear * - hs4017; omega) (by clear * - hs4017; omega)
    have e0 : v 0 = -1 := by clear * - j0 j1 p1 p5 g0 g1 w3980 l4007 w4009 l4012 w4016 l4019; omega
    have e1 : v 1 = -1 := by clear * - j1 p1 g1 w3979 l4006 w4009 l4012; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 p5 g1 g2 g3 w3980 l4007 w4009 l4012 w4016 l4019; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 p5 g1 g2 g3 w3980 l4007 w4009 l4012 w4016 l4019; omega
    have e4 : v 4 = -1 := by clear * - j0 j1 k4 p1 p5 g1 g4 w3980 l4007 w4009 l4012 w4016 l4019; omega
    have e5 : v 5 = -1 := by clear * - j0 j1 k5 p1 p5 g1 g5 w3980 l4007 w4009 l4012 w4016 l4019; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j6 j7 j8 k8 p1 p5 p6 p7 p8 p0 g1 g6 g7 w3980 l4007 w4009 l4012 w4016 l4019; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j6 j7 j8 k8 p1 p5 p6 p7 p8 p0 g1 g6 g7 w3980 l4007 w4009 l4012 w4016 l4019; omega
    have e8 : v 8 = -1 := by clear * - j0 j1 k8 p1 p5 g1 g8 w3980 l4007 w4009 l4012 w4016 l4019; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T15
  ·
    have l4020 := L6 (0) (s 0 + q) (by clear * - hs3981; omega) (by clear * - hs3981; omega)
    have l4021 := L6 (0) (s 0 + q - 1) (by clear * - hs3981; omega) (by clear * - hs3981; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w3979 w3980 l4020 l4021; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w3979 w3980 l4020 l4021; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k5 p1 p2 p3 p4 p5 p6 g2 g3 g6 w3979 w3980 l4020 l4021; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k5 p1 p2 p3 p4 p5 p6 g2 g3 g6 w3979 w3980 l4020 l4021; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3979 w3980 l4020 l4021; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3979 w3980 l4020 l4021; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k5 p1 p2 p3 p4 p5 p6 g2 g3 g6 w3979 w3980 l4020 l4021; omega
    have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w3979 w3980 l4020 l4021; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w3979 w3980 l4020 l4021; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T15
  ·
    have l4022 := L8 (0) (s 0 + q) (by clear * - hs3981; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast; omega)
    have l4023 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs3981; omega) (by clear * - hs3981; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w3979 l4022; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w3979 l4022; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g6 g7 w3979 w3980 l4022 l4023; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g6 g7 w3979 w3980 l4022 l4023; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w3979 l4022; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w3979 l4022; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g6 g7 w3979 w3980 l4022 l4023; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k1 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g6 g7 w3979 w3980 l4022 l4023; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w3979 l4022; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T15
  ·
    have l4024 := L8 (0) (s 0 + q) (by clear * - hs3981; omega) (by clear * - hs3981; omega)
    have l4025 := L8 (0) (s 0 + q - 1) (by clear * - hs3981; omega) (by clear * - hs3981; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w3979 l4024; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w3979 l4024; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3979 l4024; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3979 l4024; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w3979 l4024; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w3979 l4024; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3979 l4024; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 w3979 l4024; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w3979 l4024; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T15
theorem sub4026 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4027 := loc2t (s 0 + q)
  have w4028 := Wc (s 0) (s 0 + q) (by ring)
  have w4029 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4030 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g6 g7 g8 w4028 w4029 A4027; rcases A4027 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4027
  rcases hs4030 with hs4030 | hs4030
  ·
    have l4031 := L4 (0) (s 0 + q) (by clear * - hs4030; omega) (by clear * - m4 hs4030; omega)
    have l4032 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4030; omega) (by clear * - hs4030; omega)
    have A4033 := loc2u (s 0 - q)
    have w4034 := Wc (s 0 - q) (s 0) (by ring)
    have w4035 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 j0 j5 j6 j7 j8 k5 p5 p6 p7 p8 p0 g6 g7 g8 w4028 hs4030 l4031 w4034 w4035 A4033; rcases A4033 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4036 := L5 (0) (s 0 + q) (by clear * - hs4030; omega) (by clear * - m5 hs4030; omega)
    have l4037 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4030; omega) (by clear * - hs4030; omega)
    have A4038 := loc2t (s 1 + q)
    have w4039 := Wc (s 1) (s 1 + q) (by ring)
    have w4040 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4041 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j6 j7 j8 p1 p6 p7 p8 g1 g6 g7 g8 w4028 hs4030 l4036 w4039 A4038; rcases A4038 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4038
    have l4042 := L5 (0) (s 1 + q) (by clear * - hs4041; omega) (by clear * - hs4041; omega)
    have l4043 := L5 (0) (s 1 + q - 1) (by clear * - hs4041; omega) (by clear * - hs4041; omega)
    have A4044 := loc2t (s 4 + q)
    have w4045 := Wc (s 4) (s 4 + q) (by ring)
    have w4046 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4047 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 j4 j6 j7 j8 p6 p7 p8 p0 g4 g6 g7 g8 w4029 hs4030 l4037 hs4041 w4046 A4044; rcases A4044 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4044
    have l4048 := L8 (0) (s 4 + q) (by clear * - hs4047; omega) (by clear * - hs4047; omega)
    have l4049 := L8 (0) (s 4 + q - 1) (by clear * - hs4047; omega) (by clear * - hs4047; omega)
    have A4050 := loc2t (s 5 + q)
    have w4051 := Wc (s 5) (s 5 + q) (by ring)
    have w4052 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m6 m7 j6 j7 j8 p6 p7 p8 g6 g7 g8 hs4030 hs4041 hs4047 w4051 A4050; rcases A4050 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4053 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4054 := loc2t (s 2 + q)
  have w4055 := Wc (s 2) (s 2 + q) (by ring)
  have w4056 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4057 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 j8 k4 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g2 g3 g6 g7 g8 w4055 w4056 A4054; rcases A4054 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4054
  rcases hs4057 with hs4057 | hs4057
  ·
    have l4058 := L4 (0) (s 2 + q) (by clear * - hs4057; omega) (by clear * - hs4057; omega)
    have l4059 := L4 (0) (s 2 + q - 1) (by clear * - hs4057; omega) (by clear * - hs4057; omega)
    have A4060 := loc2t (s 0 + q)
    have w4061 := Wc (s 0) (s 0 + q) (by ring)
    have w4062 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4063 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 g1 g2 g3 w4056 hs4057 l4059 w4061 w4062 A4060; rcases A4060 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4060
    have l4064 := L4 (0) (s 0 + q) (by clear * - hs4063; omega) (by clear * - m0 m1 hs4057; omega)
    have l4065 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4063; omega) (by clear * - hs4063; omega)
    have A4066 := loc2t (s 1 + q)
    have w4067 := Wc (s 1) (s 1 + q) (by ring)
    have w4068 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4069 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs4057 hs4063; omega
    clear A4066
    have l4070 := L4 (0) (s 1 + q) (by clear * - hs4069; omega) (by clear * - hs4069; omega)
    have l4071 := L4 (0) (s 1 + q - 1) (by clear * - hs4069; omega) (by clear * - hs4069; omega)
    have A4072 := loc2t (s 3 + q)
    have w4073 := Wc (s 3) (s 3 + q) (by ring)
    have w4074 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 j8 k4 p1 p2 p3 p4 p6 p7 p8 p0 g1 g2 g3 g6 g7 g8 w4056 hs4057 l4059 w4061 hs4063 l4064 w4073 w4074 A4072; rcases A4072 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4075 := L0 (1) (s 2 + q) (by clear * - hs4057; omega) (by clear * - hs4057; omega)
    have l4076 := L0 (1) (s 2 + q - 1) (by clear * - hs4057; omega) (by clear * - hs4057; omega)
    have A4077 := loc2t (s 3 + q)
    have w4078 := Wc (s 3) (s 3 + q) (by ring)
    have w4079 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 w4056 hs4057 l4076 w4078 A4077; rcases A4077 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4100 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs4084 : s 0 + q = (s 4 + 0 * K))
    (hs4097 : s 4 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w4082 := Wc (s 0) (s 0 + q) (by ring)
  have w4083 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l4091 := L4 (0) (s 0 + q) (by clear * - hs4084; omega) (by clear * - m4 hs4084; omega)
  have l4092 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4084; omega) (by clear * - hs4084; omega)
  have w4095 := Wc (s 4 - q) (s 4) (by ring)
  have w4096 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l4098 := L0 (0) (s 4 - q) (by clear * - hs4084; omega) (by clear * - m0 hs4084; omega)
  have l4099 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs4084; omega) (by clear * - hs4084; omega)
  have A4101 := loc2u (s 0 - q)
  have w4102 := Wc (s 0 - q) (s 0) (by ring)
  have w4103 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs4104 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k1 k4 p1 p2 p3 p4 p5 p8 p0 g2 g3 g5 g8 hs4084 w4102 w4103 A4101; rcases A4101 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4101
  rcases hs4104 with hs4104 | hs4104 | hs4104 | hs4104 | hs4104
  ·
    have l4105 := L4 (-1) (s 0 - q) (by clear * - hs4104; omega) (by clear * - hs4104; omega)
    have l4106 := L4 (-1) (s 0 - q - 1) (by clear * - hs4104; omega) (by clear * - hs4104; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w4082 l4091 w4103 l4106; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w4082 l4091 w4103 l4106; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w4082 w4083 l4091 l4092 w4103 l4106; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w4082 w4083 l4091 l4092 w4103 l4106; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w4082 l4091 w4103 l4106; omega
    have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w4082 l4091 w4103 l4106; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w4082 l4091 w4103 l4106; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w4082 l4091 w4103 l4106; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w4082 l4091 w4103 l4106; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16
  ·
    have l4107 := L6 (-1) (s 0 - q) (by clear * - hs4104; omega) (by clear * - m6 hs4104; omega)
    have l4108 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs4104; omega) (by clear * - hs4104; omega)
    have A4109 := loc2t (s 6 + q)
    have w4110 := Wc (s 6) (s 6 + q) (by ring)
    have w4111 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs4112 : s 6 + q = (s 0 + 1 * K) := by clear * - hs4104; omega
    clear A4109
    have l4113 := L0 (1) (s 6 + q) (by clear * - hs4104; omega) (by clear * - m0 hs4104; omega)
    have l4114 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs4104; omega) (by clear * - hs4104; omega)
    have A4115 := loc2t (s 4 + q)
    have w4116 := Wc (s 4) (s 4 + q) (by ring)
    have w4117 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4118 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ s 4 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j7 k1 p1 p2 p3 p4 p7 g2 g3 g7 w4083 hs4084 l4092 w4102 l4107 hs4112 w4117 A4115; rcases A4115 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4115
    rcases hs4118 with hs4118 | hs4118 | hs4118
    ·
      have l4119 := L6 (0) (s 4 + q) (by clear * - hs4118; omega) (by clear * - hs4118; omega)
      have l4120 := L6 (0) (s 4 + q - 1) (by clear * - hs4118; omega) (by clear * - hs4118; omega)
      have A4121 := loc2t (s 1 + q)
      have w4122 := Wc (s 1) (s 1 + q) (by ring)
      have w4123 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m4 m7 m8 hlast j0 j1 j2 j3 p1 p2 p3 p4 g0 g1 g2 g3 hs4084 w4103 l4108 hs4112 w4116 w4117 hs4118 l4119 l4120 w4122 A4121; rcases A4121 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l4124 := L7 (0) (s 4 + q) (by clear * - hs4118; omega) (by clear * - m7 hs4118; omega)
      have l4125 := L6 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs4084 hs4104; omega) (by clear * - hs4118; omega)
      have A4126 := loc2t (s 1 + q)
      have w4127 := Wc (s 1) (s 1 + q) (by ring)
      have w4128 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs4129 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m7 j1 j2 j3 j5 p1 p2 p3 p4 p5 g1 g2 g3 g5 w4082 hs4084 l4091 hs4112 w4117 hs4118 l4125 w4127 A4126; rcases A4126 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A4126
      have l4130 := L4 (0) (s 1 + q) (by clear * - hs4129; omega) (by clear * - hs4129; omega)
      have l4131 := L4 (0) (s 1 + q - 1) (by clear * - hs4129; omega) (by clear * - hs4129; omega)
      have A4132 := loc2t (s 2 + q)
      have w4133 := Wc (s 2) (s 2 + q) (by ring)
      have w4134 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs4135 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - m1 m2 m3 m5 m7 j0 j1 j2 j3 j4 k4 p1 p3 p4 g1 g2 g3 hs4084 w4103 l4108 hs4112 w4117 hs4118 l4125 w4127 hs4129 l4130 w4133 w4134 A4132; rcases A4132 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A4132
      have l4136 := L4 (0) (s 2 + q) (by clear * - hs4135; omega) (by clear * - hs4135; omega)
      have l4137 := L4 (0) (s 2 + q - 1) (by clear * - hs4135; omega) (by clear * - hs4135; omega)
      have A4138 := loc2t (s 5 + q)
      have w4139 := Wc (s 5) (s 5 + q) (by ring)
      have w4140 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs4141 : s 5 + q = (s 8 + 0 * K) := by clear * - m0 m2 m5 m6 m7 j0 j1 j2 j3 j4 j6 j7 k4 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g6 g7 hs4084 hs4104 hs4118 w4127 l4130 hs4135 w4139 w4140 A4138; rcases A4138 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A4138
      have l4142 := L8 (0) (s 5 + q) (by clear * - hs4141; omega) (by clear * - m5 hs4104; omega)
      have l4143 := L7 (0) (s 5 + q - 1) (by clear * - hs4118 hs4135; omega) (by clear * - hs4141; omega)
      have A4144 := loc2t (s 7 + q)
      have w4145 := Wc (s 7) (s 7 + q) (by ring)
      have w4146 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs4147 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by clear * - hA m5 m8 hlast j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 p0 g1 g2 g3 hs4084 hs4104 w4116 hs4118 l4124 w4127 hs4129 l4130 hs4135 w4145 A4144; rcases A4144 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A4144
      have l4148 := L2 (1) (s 7 + q) (by clear * - hs4147; omega) (by clear * - hs4147; omega)
      have l4149 := L2 (1) (s 7 + q - 1) (by clear * - hs4147; omega) (by clear * - hs4147; omega)
      have A4150 := loc2t (s 3 + q)
      have w4151 := Wc (s 3) (s 3 + q) (by ring)
      have w4152 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs4153 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hA m3 m5 j3 j6 p6 g3 g6 hs4084 hs4112 hs4118 hs4129 hs4135 hs4141 hs4147 w4151 w4152 A4150; rcases A4150 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A4150
      have l4154 := L6 (0) (s 3 + q) (by clear * - hs4153; omega) (by clear * - hs4153; omega)
      have l4155 := L6 (0) (s 3 + q - 1) (by clear * - hs4153; omega) (by clear * - hs4153; omega)
      have A4156 := loc2t (s 8 + q)
      have w4157 := Wc (s 8) (s 8 + q) (by ring)
      have w4158 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs4159 : s 8 + q = (s 3 + 1 * K) := by clear * - hA m5 j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 p8 p0 g1 g2 g3 hs4084 hs4104 w4116 l4124 w4127 l4130 hs4135 hs4141 w4157 w4158 A4156; rcases A4156 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A4156
      have l4160 := L3 (1) (s 8 + q) (by clear * - hs4159; omega) (by clear * - m3 hs4159; omega)
      have l4161 := L2 (1) (s 8 + q - 1) (by clear * - m7 hs4147; omega) (by clear * - hs4159; omega)
      have A4162 := loc2u (s 1 - q)
      have w4163 := Wc (s 1 - q) (s 1) (by ring)
      have w4164 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      exfalso; (clear * - hA m0 m1 m8 hlast j2 j3 p2 p3 p4 g2 g3 hs4084 hs4104 w4117 l4125 hs4135 hs4141 hs4153 hs4159 w4163 A4162; rcases A4162 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l4165 := L8 (0) (s 4 + q) (by clear * - hs4118; omega) (by clear * - hs4118; omega)
      have l4166 := L8 (0) (s 4 + q - 1) (by clear * - hs4118; omega) (by clear * - hs4118; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w4082 l4091 w4116 l4165; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w4082 l4091 w4116 l4165; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w4082 w4083 l4091 l4092 w4116 l4165; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w4082 w4083 l4091 l4092 w4116 l4165; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w4082 l4091 w4116 l4165; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 p0 g5 w4103 l4108 w4116 l4165; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w4082 l4091 w4116 l4165; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w4082 l4091 w4116 l4165; omega
      have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w4082 l4091 w4116 l4165; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16
  ·
    have l4167 := L6 (-1) (s 0 - q) (by clear * - hs4104; omega) (by clear * - hs4104; omega)
    have l4168 := L6 (-1) (s 0 - q - 1) (by clear * - hs4104; omega) (by clear * - hs4104; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w4102 w4103 l4167 l4168; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w4102 w4103 l4167 l4168; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w4083 l4092 w4102 w4103 l4167 l4168; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 g2 g3 w4083 l4092 w4102 w4103 l4167 l4168; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w4102 w4103 l4167 l4168; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k6 p1 p2 p3 p4 p5 p6 g2 g3 g5 w4102 w4103 l4167 l4168; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w4102 w4103 l4167 l4168; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w4102 w4103 l4167 l4168; omega
    have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w4102 w4103 l4167 l4168; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16
  ·
    have l4169 := L7 (-1) (s 0 - q) (by clear * - hs4104; omega) (by clear * - m7 hs4104; omega)
    have l4170 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs4104; omega) (by clear * - hs4104; omega)
    have A4171 := loc2t (s 4 + q)
    have w4172 := Wc (s 4) (s 4 + q) (by ring)
    have w4173 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4174 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j4 j8 p8 g4 g8 hs4084 hs4104 w4172 w4173 A4171; rcases A4171 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4171
    rcases hs4174 with hs4174 | hs4174
    ·
      have l4175 := L7 (0) (s 4 + q) (by clear * - hs4174; omega) (by clear * - hs4174; omega)
      have l4176 := L7 (0) (s 4 + q - 1) (by clear * - hs4174; omega) (by clear * - hs4174; omega)
      have A4177 := loc2t (s 1 + q)
      have w4178 := Wc (s 1) (s 1 + q) (by ring)
      have w4179 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 j2 j3 j6 j7 j8 p2 p3 p4 p6 p7 p8 g2 g3 g6 g7 g8 hs4084 hs4104 w4172 w4173 l4175 l4176 w4178 A4177; rcases A4177 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l4180 := L8 (0) (s 4 + q) (by clear * - hs4174; omega) (by clear * - hs4174; omega)
      have l4181 := L8 (0) (s 4 + q - 1) (by clear * - hs4174; omega) (by clear * - hs4174; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w4082 l4091 w4172 l4180; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w4082 l4091 w4172 l4180; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w4082 w4083 l4091 l4092 w4172 l4180; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w4082 w4083 l4091 l4092 w4172 l4180; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w4082 l4091 w4172 l4180; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w4082 l4091 w4172 l4180; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w4082 l4091 w4172 l4180; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w4082 l4091 w4172 l4180; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w4082 l4091 w4102 l4169 w4172 l4180; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16
  ·
    have l4182 := L8 (-1) (s 0 - q) (by clear * - hs4104; omega) (by clear * - hs4104; omega)
    have l4183 := L8 (-1) (s 0 - q - 1) (by clear * - hs4104; omega) (by clear * - hs4104; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w4102 l4182; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w4102 l4182; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w4083 l4092 w4102 l4182; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k1 p1 p2 p3 p0 g2 g3 w4083 l4092 w4102 l4182; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w4102 l4182; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4102 l4182; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w4102 l4182; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w4102 l4182; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4102 l4182; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16

theorem sub4093 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs4084 : s 0 + q = (s 4 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w4082 := Wc (s 0) (s 0 + q) (by ring)
  have w4083 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l4091 := L4 (0) (s 0 + q) (by clear * - hs4084; omega) (by clear * - m4 hs4084; omega)
  have l4092 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4084; omega) (by clear * - hs4084; omega)
  have A4094 := loc2u (s 4 - q)
  have w4095 := Wc (s 4 - q) (s 4) (by ring)
  have w4096 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs4097 : s 4 - q = (s 0 + 0 * K) := by clear * - hs4084; omega
  clear A4094
  have l4098 := L0 (0) (s 4 - q) (by clear * - hs4084; omega) (by clear * - m0 hs4084; omega)
  have l4099 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs4084; omega) (by clear * - hs4084; omega)
  exact sub4100 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs4084 hs4097

theorem sub4080 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4081 := loc2t (s 0 + q)
  have w4082 := Wc (s 0) (s 0 + q) (by ring)
  have w4083 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4084 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k1 k4 p1 p2 p3 p4 p5 p8 p0 g1 g2 g3 g5 g8 w4082 w4083 A4081; rcases A4081 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4081
  rcases hs4084 with hs4084 | hs4084 | hs4084 | hs4084 | hs4084 | hs4084 | hs4084 | hs4084 | hs4084
  ·
    have l4085 := L0 (0) (s 0 + q) (by clear * - hs4084; omega) (by clear * - hs4084; omega)
    have l4086 := L0 (0) (s 0 + q - 1) (by clear * - hs4084; omega) (by clear * - hs4084; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w4083 l4086; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w4083 l4086; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4083 l4086; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4083 l4086; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w4083 l4086; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4083 l4086; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w4083 l4086; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w4083 l4086; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4083 l4086; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16
  ·
    have l4087 := L1 (0) (s 0 + q) (by clear * - hs4084; omega) (by clear * - m1 hs4084; omega)
    have l4088 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs4084; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w4083 l4088; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w4083 l4088; omega
    have e2 : v 2 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k6 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4082 w4083 l4087 l4088; omega
    have e3 : v 3 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k6 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4082 w4083 l4087 l4088; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w4083 l4088; omega
    have e5 : v 5 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k6 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4082 w4083 l4087 l4088; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w4083 l4088; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w4083 l4088; omega
    have e8 : v 8 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k4 k6 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4082 w4083 l4087 l4088; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16
  ·
    have l4089 := L2 (0) (s 0 + q) (by clear * - hs4084; omega) (by clear * - hs4084; omega)
    have l4090 := L2 (0) (s 0 + q - 1) (by clear * - hs4084; omega) (by clear * - hs4084; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w4082 w4083 l4089 l4090; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w4082 w4083 l4089 l4090; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 k1 p1 p2 g2 w4082 w4083 l4089 l4090; omega
    have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 k7 p3 p4 p5 p6 p7 p8 p0 g3 g5 g8 w4082 w4083 l4089 l4090; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w4082 w4083 l4089 l4090; omega
    have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 k7 p3 p4 p5 p6 p7 p8 p0 g3 g5 g8 w4082 w4083 l4089 l4090; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w4082 w4083 l4089 l4090; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w4082 w4083 l4089 l4090; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 k7 p3 p4 p5 p6 p7 p8 p0 g3 g5 g8 w4082 w4083 l4089 l4090; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16
  ·
    have l4091 := L4 (0) (s 0 + q) (by clear * - hs4084; omega) (by clear * - m4 hs4084; omega)
    have l4092 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4084; omega) (by clear * - hs4084; omega)
    exact sub4093 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs4084
  ·
    have l4184 := L4 (0) (s 0 + q) (by clear * - hs4084; omega) (by clear * - hs4084; omega)
    have l4185 := L4 (0) (s 0 + q - 1) (by clear * - hs4084; omega) (by clear * - hs4084; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w4082 w4083 l4184 l4185; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w4082 w4083 l4184 l4185; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k4 p1 p2 p3 p4 g2 g3 w4082 w4083 l4184 l4185; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k4 p1 p2 p3 p4 g2 g3 w4082 w4083 l4184 l4185; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w4082 w4083 l4184 l4185; omega
    have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w4082 w4083 l4184 l4185; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w4082 w4083 l4184 l4185; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w4082 w4083 l4184 l4185; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w4082 w4083 l4184 l4185; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16
  ·
    have l4186 := L6 (0) (s 0 + q) (by clear * - hs4084; omega) (by clear * - m6 hs4084; omega)
    have l4187 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4084; omega) (by clear * - hs4084; omega)
    have A4188 := loc2u (s 0 - q)
    have w4189 := Wc (s 0 - q) (s 0) (by ring)
    have w4190 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs4191 : ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j7 p7 g0 g7 w4082 hs4084 l4186 w4190 A4188; rcases A4188 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4188
    rcases hs4191 with hs4191 | hs4191 | hs4191
    ·
      have l4192 := L6 (-1) (s 0 - q) (by clear * - hs4191; omega) (by clear * - hs4191; omega)
      have l4193 := L6 (-1) (s 0 - q - 1) (by clear * - hs4191; omega) (by clear * - hs4191; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w4082 l4186 w4190 l4193; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w4082 l4186 w4190 l4193; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k4 p1 p2 p3 p4 p5 g2 g3 g5 w4082 w4083 l4186 l4187 w4190 l4193; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k4 p1 p2 p3 p4 p5 g2 g3 g5 w4082 w4083 l4186 l4187 w4190 l4193; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w4082 l4186 w4190 l4193; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k4 p1 p2 p3 p4 p5 g2 g3 g5 w4082 w4083 l4186 l4187 w4190 l4193; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w4082 l4186 w4190 l4193; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w4082 l4186 w4190 l4193; omega
      have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w4082 l4186 w4190 l4193; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16
    ·
      have l4194 := L7 (-1) (s 0 - q) (by clear * - hs4191; omega) (by clear * - m7 hs4191; omega)
      have l4195 := L6 (-1) (s 0 - q - 1) (by clear * - hq1 hs4084; omega) (by clear * - hs4191; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w4082 l4186 w4190 l4195; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w4082 l4186 w4190 l4195; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k4 p1 p2 p3 p4 p5 g2 g3 g5 w4082 w4083 l4186 l4187 w4190 l4195; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k4 p1 p2 p3 p4 p5 g2 g3 g5 w4082 w4083 l4186 l4187 w4190 l4195; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w4082 l4186 w4190 l4195; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k4 p1 p2 p3 p4 p5 g2 g3 g5 w4082 w4083 l4186 l4187 w4190 l4195; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w4082 l4186 w4190 l4195; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w4082 l4186 w4190 l4195; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 p0 g8 w4082 l4186 w4189 w4190 l4194 l4195; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16
    ·
      have l4196 := L8 (-1) (s 0 - q) (by clear * - hs4191; omega) (by clear * - hs4191; omega)
      have l4197 := L8 (-1) (s 0 - q - 1) (by clear * - hs4191; omega) (by clear * - hs4191; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w4189 l4196; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w4189 l4196; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k4 p1 p2 p3 p4 p5 p0 g2 g3 g5 w4083 l4187 w4189 l4196; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k4 p1 p2 p3 p4 p5 p0 g2 g3 g5 w4083 l4187 w4189 l4196; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w4189 l4196; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k1 k4 p1 p2 p3 p4 p5 p0 g2 g3 g5 w4083 l4187 w4189 l4196; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w4189 l4196; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w4189 l4196; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4189 l4196; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16
  ·
    have l4198 := L6 (0) (s 0 + q) (by clear * - hs4084; omega) (by clear * - hs4084; omega)
    have l4199 := L6 (0) (s 0 + q - 1) (by clear * - hs4084; omega) (by clear * - hs4084; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w4082 w4083 l4198 l4199; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w4082 w4083 l4198 l4199; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k6 p1 p2 p3 p4 p5 p6 g2 g3 g5 w4082 w4083 l4198 l4199; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k6 p1 p2 p3 p4 p5 p6 g2 g3 g5 w4082 w4083 l4198 l4199; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w4082 w4083 l4198 l4199; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k4 k6 p1 p2 p3 p4 p5 p6 g2 g3 g5 w4082 w4083 l4198 l4199; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w4082 w4083 l4198 l4199; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w4082 w4083 l4198 l4199; omega
    have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w4082 w4083 l4198 l4199; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16
  ·
    have l4200 := L7 (0) (s 0 + q) (by clear * - hs4084; omega) (by clear * - m7 hs4084; omega)
    have l4201 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs4084; omega) (by clear * - hs4084; omega)
    have A4202 := loc2t (s 1 + q)
    have w4203 := Wc (s 1) (s 1 + q) (by ring)
    have w4204 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4205 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 p1 p0 g0 g1 hs4084 w4203 A4202; rcases A4202 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4202
    have l4206 := L7 (0) (s 1 + q) (by clear * - hs4205; omega) (by clear * - hs4205; omega)
    have l4207 := L7 (0) (s 1 + q - 1) (by clear * - hs4205; omega) (by clear * - hs4205; omega)
    have A4208 := loc2t (s 4 + q)
    have w4209 := Wc (s 4) (s 4 + q) (by ring)
    have w4210 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4211 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j2 j3 p2 p3 p4 g2 g3 hs4084 w4203 hs4205 l4206 w4210 A4208; rcases A4208 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4208
    have l4212 := L8 (0) (s 4 + q) (by clear * - hs4211; omega) (by clear * - hs4211; omega)
    have l4213 := L8 (0) (s 4 + q - 1) (by clear * - hs4211; omega) (by clear * - hs4211; omega)
    have A4214 := loc2t (s 5 + q)
    have w4215 := Wc (s 5) (s 5 + q) (by ring)
    have w4216 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4217 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m4 m5 m6 hs4084 hs4211; omega
    clear A4214
    have l4218 := L8 (0) (s 5 + q) (by clear * - hs4217; omega) (by clear * - hs4217; omega)
    have l4219 := L8 (0) (s 5 + q - 1) (by clear * - hs4217; omega) (by clear * - hs4217; omega)
    have A4220 := loc2t (s 6 + q)
    have w4221 := Wc (s 6) (s 6 + q) (by ring)
    have w4222 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs4223 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m4 m5 m6 hs4084 hs4211; omega
    clear A4220
    have l4224 := L8 (0) (s 6 + q) (by clear * - hs4223; omega) (by clear * - hs4223; omega)
    have l4225 := L8 (0) (s 6 + q - 1) (by clear * - hs4223; omega) (by clear * - hs4223; omega)
    have A4226 := loc2t (s 7 + q)
    have w4227 := Wc (s 7) (s 7 + q) (by ring)
    have w4228 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j1 p1 p0 g0 g1 hs4084 w4203 hs4205 l4206 hs4211 w4227 A4226; rcases A4226 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4229 := L8 (0) (s 0 + q) (by clear * - hs4084; omega) (by clear * - hs4084; omega)
    have l4230 := L8 (0) (s 0 + q - 1) (by clear * - hs4084; omega) (by clear * - hs4084; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w4082 l4229; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w4082 l4229; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4082 l4229; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4082 l4229; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w4082 l4229; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4082 l4229; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w4082 l4229; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w4082 l4229; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g8 w4082 l4229; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T16
theorem sub4231 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4232 := loc2t (s 2 + q)
  have w4233 := Wc (s 2) (s 2 + q) (by ring)
  have w4234 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4235 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j6 j8 p1 p2 p3 p6 p8 p0 g0 g1 g2 g3 g6 g8 w4233 w4234 A4232; rcases A4232 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4232
  rcases hs4235 with hs4235 | hs4235 | hs4235 | hs4235 | hs4235 | hs4235
  ·
    have l4236 := L4 (0) (s 2 + q) (by clear * - hs4235; omega) (by clear * - hs4235; omega)
    have l4237 := L4 (0) (s 2 + q - 1) (by clear * - hs4235; omega) (by clear * - hs4235; omega)
    have A4238 := loc2t (s 0 + q)
    have w4239 := Wc (s 0) (s 0 + q) (by ring)
    have w4240 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4241 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 g1 g2 g3 w4234 hs4235 l4237 w4239 w4240 A4238; rcases A4238 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4238
    have l4242 := L4 (0) (s 0 + q) (by clear * - hs4241; omega) (by clear * - m0 m1 hs4235; omega)
    have l4243 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4241; omega) (by clear * - hs4241; omega)
    have A4244 := loc2t (s 1 + q)
    have w4245 := Wc (s 1) (s 1 + q) (by ring)
    have w4246 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4247 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs4235 hs4241; omega
    clear A4244
    have l4248 := L4 (0) (s 1 + q) (by clear * - hs4247; omega) (by clear * - hs4247; omega)
    have l4249 := L4 (0) (s 1 + q - 1) (by clear * - hs4247; omega) (by clear * - hs4247; omega)
    have A4250 := loc2t (s 4 + q)
    have w4251 := Wc (s 4) (s 4 + q) (by ring)
    have w4252 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4253 : s 4 + q = (s 6 + 0 * K) := by clear * - hq1 hA m5 m6 m7 m8 hlast j0 j2 j3 j4 j8 k4 p2 p3 p4 p8 p0 g2 g3 g8 w4234 l4237 w4239 hs4241 l4242 hs4247 w4251 w4252 A4250; rcases A4250 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4250
    have l4254 := L6 (0) (s 4 + q) (by clear * - hs4253; omega) (by clear * - m6 hs4253; omega)
    have l4255 := L5 (0) (s 4 + q - 1) (by clear * - m5 hs4253; omega) (by clear * - hs4253; omega)
    have A4256 := loc2t (s 7 + q)
    have w4257 := Wc (s 7) (s 7 + q) (by ring)
    have w4258 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j8 k4 p1 p2 p3 p4 p7 p8 p0 g1 g2 g3 g8 w4234 l4237 hs4241 hs4247 w4251 l4254 w4257 w4258 A4256; rcases A4256 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4259 := L5 (0) (s 2 + q) (by clear * - hs4235; omega) (by clear * - m5 hs4235; omega)
    have l4260 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs4235; omega) (by clear * - hs4235; omega)
    have A4261 := loc2t (s 0 + q)
    have w4262 := Wc (s 0) (s 0 + q) (by ring)
    have w4263 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4264 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 g1 g2 g3 w4234 hs4235 l4260 w4262 w4263 A4261; rcases A4261 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4261
    have l4265 := L4 (0) (s 0 + q) (by clear * - hs4264; omega) (by clear * - m0 m1 hs4235; omega)
    have l4266 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4264; omega) (by clear * - hs4264; omega)
    have A4267 := loc2t (s 1 + q)
    have w4268 := Wc (s 1) (s 1 + q) (by ring)
    have w4269 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4270 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs4235 hs4264; omega
    clear A4267
    have l4271 := L4 (0) (s 1 + q) (by clear * - hs4270; omega) (by clear * - hs4270; omega)
    have l4272 := L4 (0) (s 1 + q - 1) (by clear * - hs4270; omega) (by clear * - hs4270; omega)
    have A4273 := loc2t (s 3 + q)
    have w4274 := Wc (s 3) (s 3 + q) (by ring)
    have w4275 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4276 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - hq1 m2 m3 m5 m6 m7 j0 j1 j3 j4 j6 j8 k4 p1 p2 p3 p4 p6 p8 p0 g1 g3 g6 g8 w4233 w4234 hs4235 l4259 l4260 hs4264 hs4270 w4274 w4275 A4273; rcases A4273 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4273
    have l4277 := L5 (0) (s 3 + q) (by clear * - hs4276; omega) (by clear * - hs4276; omega)
    have l4278 := L5 (0) (s 3 + q - 1) (by clear * - hs4276; omega) (by clear * - hs4276; omega)
    have A4279 := loc2t (s 4 + q)
    have w4280 := Wc (s 4) (s 4 + q) (by ring)
    have w4281 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4282 : s 4 + q = (s 6 + 0 * K) := by clear * - hq1 hA m6 m7 m8 hlast j0 j2 j3 j4 j8 k4 p2 p3 p4 p8 p0 g2 g3 g8 w4234 l4260 w4262 hs4264 l4265 hs4270 hs4276 w4280 w4281 A4279; rcases A4279 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4279
    have l4283 := L6 (0) (s 4 + q) (by clear * - hs4282; omega) (by clear * - m6 hs4282; omega)
    have l4284 := L5 (0) (s 4 + q - 1) (by clear * - m3 hs4276; omega) (by clear * - hs4282; omega)
    have A4285 := loc2t (s 7 + q)
    have w4286 := Wc (s 7) (s 7 + q) (by ring)
    have w4287 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m6 m7 m8 hlast j0 j1 j2 j3 j4 j8 k4 p1 p2 p3 p4 p8 p0 g1 g2 g3 g8 w4234 l4260 hs4264 w4274 hs4276 l4277 hs4282 w4286 A4285; rcases A4285 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4288 := L5 (0) (s 2 + q) (by clear * - hs4235; omega) (by clear * - hs4235; omega)
    have l4289 := L5 (0) (s 2 + q - 1) (by clear * - hs4235; omega) (by clear * - hs4235; omega)
    have A4290 := loc2t (s 0 + q)
    have w4291 := Wc (s 0) (s 0 + q) (by ring)
    have w4292 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 k4 p1 p2 p3 p4 p5 g1 g2 g3 g5 w4234 hs4235 l4289 w4292 A4290; rcases A4290 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4293 := L6 (0) (s 2 + q) (by clear * - hs4235; omega) (by clear * - hs4235; omega)
    have l4294 := L6 (0) (s 2 + q - 1) (by clear * - hs4235; omega) (by clear * - hs4235; omega)
    have A4295 := loc2t (s 7 + q)
    have w4296 := Wc (s 7) (s 7 + q) (by ring)
    have w4297 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs4298 : s 7 + q = (s 3 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j3 j4 j5 j6 j8 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w4233 w4234 hs4235 l4293 l4294 w4296 w4297 A4295; rcases A4295 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4295
    have l4299 := L3 (1) (s 7 + q) (by clear * - hs4298; omega) (by clear * - m3 hs4298; omega)
    have l4300 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs4298; omega) (by clear * - hs4298; omega)
    have A4301 := loc2t (s 1 + q)
    have w4302 := Wc (s 1) (s 1 + q) (by ring)
    have w4303 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4304 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m7 m8 hlast j0 j1 j4 j5 j6 j8 k4 k6 p1 p2 p4 p5 p6 p8 p0 g1 g5 g8 w4234 hs4235 l4294 w4296 hs4298 l4299 w4302 w4303 A4301; rcases A4301 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4301
    have l4305 := L6 (0) (s 1 + q) (by clear * - hs4304; omega) (by clear * - hs4304; omega)
    have l4306 := L6 (0) (s 1 + q - 1) (by clear * - hs4304; omega) (by clear * - hs4304; omega)
    have A4307 := loc2t (s 3 + q)
    have w4308 := Wc (s 3) (s 3 + q) (by ring)
    have w4309 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m4 m5 m7 m8 hlast j0 j1 j4 j5 j6 j8 k4 k6 p1 p4 p5 p6 p8 p0 g1 g5 g8 w4296 hs4298 l4299 w4302 hs4304 l4305 w4308 A4307; rcases A4307 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4310 := L7 (0) (s 2 + q) (by clear * - hs4235; omega) (by clear * - m7 hs4235; omega)
    have l4311 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs4235; omega) (by clear * - hs4235; omega)
    have A4312 := loc2t (s 0 + q)
    have w4313 := Wc (s 0) (s 0 + q) (by ring)
    have w4314 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4315 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 j0 j1 j3 j4 j5 j6 j8 k4 k6 p1 p2 p3 p4 p5 p6 p8 p0 g1 g3 g5 g8 w4233 w4234 l4310 l4311 w4313 w4314 A4312; rcases A4312 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4312
    have l4316 := L6 (0) (s 0 + q) (by clear * - hs4315; omega) (by clear * - m0 m1 hs4235; omega)
    have l4317 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4315; omega) (by clear * - hs4315; omega)
    have A4318 := loc2t (s 1 + q)
    have w4319 := Wc (s 1) (s 1 + q) (by ring)
    have w4320 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4321 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 hs4235 hs4315; omega
    clear A4318
    have l4322 := L6 (0) (s 1 + q) (by clear * - hs4321; omega) (by clear * - hs4321; omega)
    have l4323 := L6 (0) (s 1 + q - 1) (by clear * - hs4321; omega) (by clear * - hs4321; omega)
    have A4324 := loc2t (s 3 + q)
    have w4325 := Wc (s 3) (s 3 + q) (by ring)
    have w4326 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4327 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 j0 j1 j3 j4 j5 j6 j8 k4 k6 p1 p2 p3 p4 p5 p6 p8 p0 g1 g3 g5 g8 w4233 w4234 l4310 l4311 hs4315 hs4321 w4325 w4326 A4324; rcases A4324 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4324
    have l4328 := L7 (0) (s 3 + q) (by clear * - hs4327; omega) (by clear * - hs4327; omega)
    have l4329 := L7 (0) (s 3 + q - 1) (by clear * - hs4327; omega) (by clear * - hs4327; omega)
    have A4330 := loc2t (s 4 + q)
    have w4331 := Wc (s 4) (s 4 + q) (by ring)
    have w4332 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j0 j1 j5 j6 j8 k6 p1 p2 p5 p6 p8 p0 g1 g5 g8 w4234 l4311 hs4315 hs4321 hs4327 w4331 A4330; rcases A4330 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4333 := L0 (1) (s 2 + q) (by clear * - hs4235; omega) (by clear * - hs4235; omega)
    have l4334 := L0 (1) (s 2 + q - 1) (by clear * - hs4235; omega) (by clear * - hs4235; omega)
    have A4335 := loc2t (s 3 + q)
    have w4336 := Wc (s 3) (s 3 + q) (by ring)
    have w4337 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 w4234 hs4235 l4334 w4336 A4335; rcases A4335 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4338 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4339 := loc2t (s 0 + q)
  have w4340 := Wc (s 0) (s 0 + q) (by ring)
  have w4341 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4342 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g7 g8 w4340 w4341 A4339; rcases A4339 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4339
  rcases hs4342 with hs4342 | hs4342
  ·
    have l4343 := L4 (0) (s 0 + q) (by clear * - hs4342; omega) (by clear * - m4 hs4342; omega)
    have l4344 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4342; omega) (by clear * - hs4342; omega)
    have A4345 := loc2u (s 0 - q)
    have w4346 := Wc (s 0 - q) (s 0) (by ring)
    have w4347 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs4348 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j5 j6 j7 j8 k6 p5 p6 p7 p8 p0 g5 g7 g8 w4340 hs4342 l4343 w4346 w4347 A4345; rcases A4345 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4345
    have l4349 := L6 (-1) (s 0 - q) (by clear * - hs4348; omega) (by clear * - m6 hs4348; omega)
    have l4350 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs4348; omega) (by clear * - hs4348; omega)
    have A4351 := loc2t (s 4 + q)
    have w4352 := Wc (s 4) (s 4 + q) (by ring)
    have w4353 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4354 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j7 j8 p4 p7 p8 p0 g7 g8 w4340 w4341 hs4342 l4343 l4344 w4346 hs4348 l4349 w4352 w4353 A4351; rcases A4351 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4351
    have l4355 := L7 (0) (s 4 + q) (by clear * - hs4354; omega) (by clear * - hs4354; omega)
    have l4356 := L7 (0) (s 4 + q - 1) (by clear * - hs4354; omega) (by clear * - hs4354; omega)
    have A4357 := loc2t (s 1 + q)
    have w4358 := Wc (s 1) (s 1 + q) (by ring)
    have w4359 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4360 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j1 j5 j7 p1 p5 p7 g1 g5 g7 hs4342 w4346 l4349 w4352 hs4354 l4355 w4358 w4359 A4357; rcases A4357 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4357
    have l4361 := L6 (0) (s 1 + q) (by clear * - hs4360; omega) (by clear * - hs4360; omega)
    have l4362 := L6 (0) (s 1 + q - 1) (by clear * - hs4360; omega) (by clear * - hs4360; omega)
    have A4363 := loc2t (s 6 + q)
    have w4364 := Wc (s 6) (s 6 + q) (by ring)
    have w4365 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs4366 : s 6 + q = (s 0 + 1 * K) := by clear * - hs4348; omega
    clear A4363
    have l4367 := L0 (1) (s 6 + q) (by clear * - hs4366; omega) (by clear * - hq1 hs4360; omega)
    have l4368 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs4348; omega) (by clear * - hs4348; omega)
    have A4369 := loc2u (s 1 - q)
    have w4370 := Wc (s 1 - q) (s 1) (by ring)
    have w4371 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs4372 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m1 m2 m3 m4 m5 m8 hlast j2 j3 p2 p3 p4 p0 g2 g3 w4341 hs4342 l4344 w4353 hs4354 l4356 hs4360 w4370 A4369; rcases A4369 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4369
    have l4373 := L6 (-1) (s 1 - q) (by clear * - hs4372; omega) (by clear * - hs4372; omega)
    have l4374 := L6 (-1) (s 1 - q - 1) (by clear * - hs4372; omega) (by clear * - hs4372; omega)
    have A4375 := loc2u (s 4 - q)
    have w4376 := Wc (s 4 - q) (s 4) (by ring)
    have w4377 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs4378 : s 4 - q = (s 0 + 0 * K) := by clear * - hs4342; omega
    clear A4375
    have l4379 := L0 (0) (s 4 - q) (by clear * - hs4342; omega) (by clear * - m4 m5 hs4360; omega)
    have l4380 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs4342; omega) (by clear * - hs4342; omega)
    have A4381 := loc2u (s 5 - q)
    have w4382 := Wc (s 5 - q) (s 5) (by ring)
    have w4383 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m8 hlast j0 j1 j2 j3 j5 k1 p1 p2 p3 p4 p5 g2 g3 g5 hs4342 w4347 l4350 w4352 w4353 hs4354 l4355 l4356 hs4360 w4382 A4381; rcases A4381 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4384 := L6 (0) (s 0 + q) (by clear * - hs4342; omega) (by clear * - m6 hs4342; omega)
    have l4385 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4342; omega) (by clear * - hs4342; omega)
    have A4386 := loc2t (s 1 + q)
    have w4387 := Wc (s 1) (s 1 + q) (by ring)
    have w4388 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4389 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j7 j8 p1 p7 p8 g1 g7 g8 w4340 hs4342 l4384 w4387 A4386; rcases A4386 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4386
    have l4390 := L6 (0) (s 1 + q) (by clear * - hs4389; omega) (by clear * - hs4389; omega)
    have l4391 := L6 (0) (s 1 + q - 1) (by clear * - hs4389; omega) (by clear * - hs4389; omega)
    have A4392 := loc2t (s 4 + q)
    have w4393 := Wc (s 4) (s 4 + q) (by ring)
    have w4394 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4395 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m7 j0 j1 j2 j3 j5 j6 k6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g3 g5 hs4342 w4387 hs4389 l4390 w4393 w4394 A4392; rcases A4392 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4392
    have l4396 := L7 (0) (s 4 + q) (by clear * - hs4395; omega) (by clear * - hs4395; omega)
    have l4397 := L7 (0) (s 4 + q - 1) (by clear * - hs4395; omega) (by clear * - hs4395; omega)
    have A4398 := loc2t (s 6 + q)
    have w4399 := Wc (s 6) (s 6 + q) (by ring)
    have w4400 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m4 m5 j0 j1 j2 j3 j5 j6 k6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g3 g5 hs4342 w4387 hs4389 l4390 w4393 w4394 hs4395 l4396 l4397 w4399 w4400 A4398; rcases A4398 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4401 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4402 := loc2t (s 2 + q)
  have w4403 := Wc (s 2) (s 2 + q) (by ring)
  have w4404 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4405 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 k4 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g3 g5 g7 g8 w4403 w4404 A4402; rcases A4402 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4402
  rcases hs4405 with hs4405 | hs4405 | hs4405 | hs4405
  ·
    have l4406 := L4 (0) (s 2 + q) (by clear * - hs4405; omega) (by clear * - hs4405; omega)
    have l4407 := L4 (0) (s 2 + q - 1) (by clear * - hs4405; omega) (by clear * - hs4405; omega)
    have A4408 := loc2t (s 0 + q)
    have w4409 := Wc (s 0) (s 0 + q) (by ring)
    have w4410 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4411 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 g1 g2 g3 w4404 hs4405 l4407 w4409 w4410 A4408; rcases A4408 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4408
    have l4412 := L4 (0) (s 0 + q) (by clear * - hs4411; omega) (by clear * - m0 m1 hs4405; omega)
    have l4413 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4411; omega) (by clear * - hs4411; omega)
    have A4414 := loc2t (s 1 + q)
    have w4415 := Wc (s 1) (s 1 + q) (by ring)
    have w4416 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4417 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs4405 hs4411; omega
    clear A4414
    have l4418 := L4 (0) (s 1 + q) (by clear * - hs4417; omega) (by clear * - hs4417; omega)
    have l4419 := L4 (0) (s 1 + q - 1) (by clear * - hs4417; omega) (by clear * - hs4417; omega)
    have A4420 := loc2t (s 4 + q)
    have w4421 := Wc (s 4) (s 4 + q) (by ring)
    have w4422 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j7 j8 k4 p1 p2 p3 p4 p7 p8 p0 g1 g2 g3 g7 g8 w4404 l4407 hs4411 hs4417 w4421 w4422 A4420; rcases A4420 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4423 := L5 (0) (s 2 + q) (by clear * - hs4405; omega) (by clear * - m5 hs4405; omega)
    have l4424 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs4405; omega) (by clear * - hs4405; omega)
    have A4425 := loc2t (s 0 + q)
    have w4426 := Wc (s 0) (s 0 + q) (by ring)
    have w4427 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4428 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k4 p1 p2 p3 p4 g1 g2 g3 w4404 hs4405 l4424 w4426 w4427 A4425; rcases A4425 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4425
    have l4429 := L4 (0) (s 0 + q) (by clear * - hs4428; omega) (by clear * - m0 m1 hs4405; omega)
    have l4430 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4428; omega) (by clear * - hs4428; omega)
    have A4431 := loc2t (s 1 + q)
    have w4432 := Wc (s 1) (s 1 + q) (by ring)
    have w4433 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4434 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs4405 hs4428; omega
    clear A4431
    have l4435 := L4 (0) (s 1 + q) (by clear * - hs4434; omega) (by clear * - hs4434; omega)
    have l4436 := L4 (0) (s 1 + q - 1) (by clear * - hs4434; omega) (by clear * - hs4434; omega)
    have A4437 := loc2t (s 3 + q)
    have w4438 := Wc (s 3) (s 3 + q) (by ring)
    have w4439 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4440 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - hq1 m2 m3 m5 m6 m7 j0 j1 j3 j4 j7 j8 k4 p1 p2 p4 p7 p8 p0 g1 g3 g7 g8 w4404 hs4405 l4424 hs4428 hs4434 w4438 w4439 A4437; rcases A4437 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4437
    have l4441 := L5 (0) (s 3 + q) (by clear * - hs4440; omega) (by clear * - hs4440; omega)
    have l4442 := L5 (0) (s 3 + q - 1) (by clear * - hs4440; omega) (by clear * - hs4440; omega)
    have A4443 := loc2t (s 4 + q)
    have w4444 := Wc (s 4) (s 4 + q) (by ring)
    have w4445 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m6 m7 m8 hlast j0 j1 j2 j3 j4 j7 j8 k4 p1 p2 p3 p4 p7 p8 p0 g1 g2 g3 g7 g8 w4404 l4424 hs4428 hs4434 hs4440 w4444 w4445 A4443; rcases A4443 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4446 := L5 (0) (s 2 + q) (by clear * - hs4405; omega) (by clear * - hs4405; omega)
    have l4447 := L5 (0) (s 2 + q - 1) (by clear * - hs4405; omega) (by clear * - hs4405; omega)
    have A4448 := loc2t (s 0 + q)
    have w4449 := Wc (s 0) (s 0 + q) (by ring)
    have w4450 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 k4 p1 p2 p3 p4 p5 g1 g2 g3 g5 w4404 hs4405 l4447 w4450 A4448; rcases A4448 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4451 := L0 (1) (s 2 + q) (by clear * - hs4405; omega) (by clear * - hs4405; omega)
    have l4452 := L0 (1) (s 2 + q - 1) (by clear * - hs4405; omega) (by clear * - hs4405; omega)
    have A4453 := loc2t (s 3 + q)
    have w4454 := Wc (s 3) (s 3 + q) (by ring)
    have w4455 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 w4404 hs4405 l4452 w4454 A4453; rcases A4453 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4456 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4457 := loc2t (s 0 + q)
  have w4458 := Wc (s 0) (s 0 + q) (by ring)
  have w4459 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4460 : s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g6 g8 w4458 w4459 A4457; rcases A4457 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4457
  rcases hs4460 with hs4460 | hs4460
  ·
    have l4461 := L4 (0) (s 0 + q) (by clear * - hs4460; omega) (by clear * - m4 hs4460; omega)
    have l4462 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4460; omega) (by clear * - hs4460; omega)
    have A4463 := loc2u (s 0 - q)
    have w4464 := Wc (s 0 - q) (s 0) (by ring)
    have w4465 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs4466 : s 0 - q = (s 7 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 p0 g5 g6 g8 w4458 hs4460 l4461 w4464 w4465 A4463; rcases A4463 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4463
    have l4467 := L7 (-1) (s 0 - q) (by clear * - hs4466; omega) (by clear * - m7 hs4466; omega)
    have l4468 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs4466; omega) (by clear * - hs4466; omega)
    have A4469 := loc2t (s 4 + q)
    have w4470 := Wc (s 4) (s 4 + q) (by ring)
    have w4471 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4472 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j5 j6 p5 p6 p0 g5 g6 hs4460 w4465 hs4466 l4468 w4470 A4469; rcases A4469 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4469
    have l4473 := L7 (0) (s 4 + q) (by clear * - hs4472; omega) (by clear * - hs4472; omega)
    have l4474 := L7 (0) (s 4 + q - 1) (by clear * - hs4472; omega) (by clear * - hs4472; omega)
    have A4475 := loc2t (s 1 + q)
    have w4476 := Wc (s 1) (s 1 + q) (by ring)
    have w4477 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 j2 j3 j5 j6 p2 p3 p4 p5 p6 p0 g2 g3 g5 g6 hs4460 w4465 hs4466 l4468 w4470 w4471 l4473 l4474 w4476 A4475; rcases A4475 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4478 := L7 (0) (s 0 + q) (by clear * - hs4460; omega) (by clear * - m7 hs4460; omega)
    have l4479 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs4460; omega) (by clear * - hs4460; omega)
    have A4480 := loc2t (s 1 + q)
    have w4481 := Wc (s 1) (s 1 + q) (by ring)
    have w4482 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4483 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j7 j8 k7 p1 p7 p8 g1 g8 w4459 hs4460 l4479 w4481 A4480; rcases A4480 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4480
    have l4484 := L7 (0) (s 1 + q) (by clear * - hs4483; omega) (by clear * - hs4483; omega)
    have l4485 := L7 (0) (s 1 + q - 1) (by clear * - hs4483; omega) (by clear * - hs4483; omega)
    have A4486 := loc2t (s 4 + q)
    have w4487 := Wc (s 4) (s 4 + q) (by ring)
    have w4488 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j2 j3 j5 j6 j7 k7 p2 p3 p4 p5 p6 p7 p0 g2 g3 g5 g6 w4458 hs4460 l4478 w4481 hs4483 l4484 w4487 w4488 A4486; rcases A4486 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4489 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4490 := loc2t (s 0 + q)
  have w4491 := Wc (s 0) (s 0 + q) (by ring)
  have w4492 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4493 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g6 g7 w4491 w4492 A4490; rcases A4490 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4490
  have l4494 := L4 (0) (s 0 + q) (by clear * - hs4493; omega) (by clear * - m4 hs4493; omega)
  have l4495 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4493; omega) (by clear * - hs4493; omega)
  have A4496 := loc2t (s 1 + q)
  have w4497 := Wc (s 1) (s 1 + q) (by ring)
  have w4498 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4499 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j5 j6 j7 k1 p1 p5 p6 p7 p0 g1 g5 g6 g7 w4491 hs4493 l4494 w4497 A4496; rcases A4496 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4496
  have l4500 := L4 (0) (s 1 + q) (by clear * - hs4499; omega) (by clear * - hs4499; omega)
  have l4501 := L4 (0) (s 1 + q - 1) (by clear * - hs4499; omega) (by clear * - hs4499; omega)
  have A4502 := loc2t (s 4 + q)
  have w4503 := Wc (s 4) (s 4 + q) (by ring)
  have w4504 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m3 j0 j1 j2 j3 j4 j6 j7 k4 p1 p2 p3 p4 p6 p7 p0 g1 g2 g3 g6 g7 hs4493 w4497 l4500 w4503 w4504 A4502; rcases A4502 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4505 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4506 := loc2t (s 0 + q)
  have w4507 := Wc (s 0) (s 0 + q) (by ring)
  have w4508 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4509 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g5 g6 g7 g8 w4507 w4508 A4506; rcases A4506 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4506
  have l4510 := L4 (0) (s 0 + q) (by clear * - hs4509; omega) (by clear * - m4 hs4509; omega)
  have l4511 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4509; omega) (by clear * - hs4509; omega)
  have A4512 := loc2t (s 1 + q)
  have w4513 := Wc (s 1) (s 1 + q) (by ring)
  have w4514 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4515 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j1 j5 j6 j7 j8 p1 p5 p6 p7 p8 g1 g5 g6 g7 g8 w4507 hs4509 l4510 w4513 A4512; rcases A4512 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4512
  have l4516 := L4 (0) (s 1 + q) (by clear * - hs4515; omega) (by clear * - hs4515; omega)
  have l4517 := L4 (0) (s 1 + q - 1) (by clear * - hs4515; omega) (by clear * - hs4515; omega)
  have A4518 := loc2t (s 4 + q)
  have w4519 := Wc (s 4) (s 4 + q) (by ring)
  have w4520 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m3 j5 j6 j7 j8 p4 p5 p6 p7 p8 p0 g5 g6 g7 g8 w4508 hs4509 l4511 w4519 w4520 A4518; rcases A4518 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4521 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4522 := loc2t (s 2 + q)
  have w4523 := Wc (s 2) (s 2 + q) (by ring)
  have w4524 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4525 : ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j6 j7 j8 p1 p2 p3 p5 p6 p7 p8 p0 g0 g1 g2 g3 g5 g6 g7 g8 w4523 w4524 A4522; rcases A4522 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4522
  have l4526 := L0 (1) (s 2 + q) (by clear * - hs4525; omega) (by clear * - hs4525; omega)
  have l4527 := L0 (1) (s 2 + q - 1) (by clear * - hs4525; omega) (by clear * - hs4525; omega)
  have A4528 := loc2t (s 3 + q)
  have w4529 := Wc (s 3) (s 3 + q) (by ring)
  have w4530 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 p2 p3 g2 g3 w4524 hs4525 l4527 w4529 A4528; rcases A4528 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4531 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A4532 := loc2t (s 4 + q)
  have w4533 := Wc (s 4) (s 4 + q) (by ring)
  have w4534 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs4535 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 k1 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g5 g6 g7 w4533 w4534 A4532; rcases A4532 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4532
  rcases hs4535 with hs4535 | hs4535 | hs4535 | hs4535
  ·
    have l4536 := L5 (0) (s 4 + q) (by clear * - hs4535; omega) (by clear * - hs4535; omega)
    have l4537 := L5 (0) (s 4 + q - 1) (by clear * - hs4535; omega) (by clear * - hs4535; omega)
    have A4538 := loc2t (s 1 + q)
    have w4539 := Wc (s 1) (s 1 + q) (by ring)
    have w4540 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4541 : ((s 1 + 0 * K) < s 1 + q ∧ s 1 + q < (s 2 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m6 m7 m8 hlast j2 j3 j4 p2 p3 p4 g2 g3 g4 w4533 hs4535 l4536 w4539 A4538; rcases A4538 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4538
    have l4542 := L1 (0) (s 1 + q) (by clear * - hs4541; omega) (by clear * - hs4541; omega)
    have l4543 := L1 (0) (s 1 + q - 1) (by clear * - hs4541; omega) (by clear * - hs4541; omega)
    have A4544 := loc2t (s 0 + q)
    have w4545 := Wc (s 0) (s 0 + q) (by ring)
    have w4546 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m2 m3 m4 m6 m7 m8 hlast j0 j1 p1 g0 g1 hs4535 hs4541 w4546 A4544; rcases A4544 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4547 := L8 (0) (s 4 + q) (by clear * - hs4535; omega) (by clear * - m8 hlast hs4535; omega)
    have l4548 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs4535; omega) (by clear * - hs4535; omega)
    have A4549 := loc2t (s 1 + q)
    have w4550 := Wc (s 1) (s 1 + q) (by ring)
    have w4551 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4552 : ((s 1 + 0 * K) < s 1 + q ∧ s 1 + q < (s 2 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m8 hlast j2 j3 j5 j6 j7 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 g7 w4534 hs4535 l4548 w4550 A4549; rcases A4549 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4549
    have l4553 := L1 (0) (s 1 + q) (by clear * - hs4552; omega) (by clear * - hs4552; omega)
    have l4554 := L1 (0) (s 1 + q - 1) (by clear * - hs4552; omega) (by clear * - hs4552; omega)
    have A4555 := loc2t (s 0 + q)
    have w4556 := Wc (s 0) (s 0 + q) (by ring)
    have w4557 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m2 m3 m8 hlast j2 j3 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g5 g6 g7 w4533 w4534 hs4535 l4547 l4548 w4551 hs4552 l4554 w4556 w4557 A4555; rcases A4555 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4558 := L8 (0) (s 4 + q) (by clear * - hs4535; omega) (by clear * - hs4535; omega)
    have l4559 := L8 (0) (s 4 + q - 1) (by clear * - hs4535; omega) (by clear * - hs4535; omega)
    have A4560 := loc2t (s 8 + q)
    have w4561 := Wc (s 8) (s 8 + q) (by ring)
    have w4562 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs4563 : s 8 + q = (s 3 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 p8 g2 g3 g4 g5 g6 g7 w4533 w4534 hs4535 l4558 l4559 w4561 w4562 A4560; rcases A4560 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4560
    have l4564 := L3 (1) (s 8 + q) (by clear * - hs4563; omega) (by clear * - hq1 hs4535; omega)
    have l4565 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs4563; omega) (by clear * - hs4563; omega)
    have A4566 := loc2t (s 2 + q)
    have w4567 := Wc (s 2) (s 2 + q) (by ring)
    have w4568 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4569 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m4 m5 j2 j3 j4 j6 j7 p3 p4 p6 p7 p8 g2 g3 g4 g6 g7 hs4535 w4562 hs4563 l4565 w4568 A4566; rcases A4566 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4566
    have l4570 := L7 (0) (s 2 + q) (by clear * - hs4569; omega) (by clear * - hs4569; omega)
    have l4571 := L7 (0) (s 2 + q - 1) (by clear * - hs4569; omega) (by clear * - hs4569; omega)
    have A4572 := loc2t (s 3 + q)
    have w4573 := Wc (s 3) (s 3 + q) (by ring)
    have w4574 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m4 m5 m6 j2 j3 p3 g2 g3 hs4535 hs4563 w4568 hs4569 l4571 w4573 A4572; rcases A4572 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4575 := L0 (1) (s 4 + q) (by clear * - hs4535; omega) (by clear * - hs4535; omega)
    have l4576 := L0 (1) (s 4 + q - 1) (by clear * - hs4535; omega) (by clear * - hs4535; omega)
    have A4577 := loc2t (s 0 + q)
    have w4578 := Wc (s 0) (s 0 + q) (by ring)
    have w4579 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 k1 p1 p2 p3 p4 g2 g3 g4 w4533 hs4535 l4575 w4579 A4577; rcases A4577 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
